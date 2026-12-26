#include "mempool.h"

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int failures;
#define CHECK(c)                                                              \
    do {                                                                      \
        if (!(c)) {                                                           \
            printf("FAIL %s:%d: %s\n", __FILE__, __LINE__, #c);               \
            failures++;                                                       \
        }                                                                     \
    } while (0)

/* 20-byte payload: exercises the zero-padded last word. */
typedef struct { uint32_t x[5]; } payload_t;

static payload_t make(uint64_t v)
{
    payload_t p;
    for (uint32_t i = 0; i < 5; i++) {
        p.x[i] = (uint32_t)v + i;
    }
    return p;
}
static int ok_payload(const payload_t *p, uint64_t v)
{
    for (uint32_t i = 0; i < 5; i++) {
        if (p->x[i] != (uint32_t)v + i) {
            return 0;
        }
    }
    return 1;
}

/* ---- validity -------------------------------------------------------- */
static void test_validity(void)
{
    mp_header_t h = { 0, 100, MP_VALID };
    CHECK(mp_effective_validity(&h, 150, 50) == MP_VALID);   /* exactly maxAge */
    CHECK(mp_effective_validity(&h, 151, 50) == MP_STALE);
    CHECK(mp_effective_validity(&h, 50, 10) == MP_VALID);    /* clock behind   */
    h.validity = MP_STALE;
    CHECK(mp_effective_validity(&h, 100, 50) == MP_STALE);
    h.validity = MP_INVALID;
    CHECK(mp_effective_validity(&h, 100, 50) == MP_INVALID);
}

/* ---- state pool ------------------------------------------------------ */
static void test_state(size_t slots)
{
    MP_STATE_STORAGE(st, payload_t, 2);                      /* room for 2 slots */
    mp_state_pool_t p;
    CHECK(mp_state_init(&p, st, sizeof st / sizeof st[0], sizeof(payload_t), slots) == MP_OK);

    mp_header_t h;
    payload_t out;
    mp_state_sub_t a = {0}, b = {0};
    CHECK(mp_state_read(&p, &h, &out) == MP_EMPTY);
    CHECK(mp_state_poll(&p, &a, &h, &out) == MP_EMPTY);

    payload_t v0 = make(10);
    CHECK(mp_state_publish(&p, &v0, 1000, MP_VALID) == MP_OK);
    CHECK(mp_state_poll(&p, &a, &h, &out) == MP_OK);
    CHECK(h.seq == 0 && h.timestamp == 1000 && h.validity == MP_VALID);
    CHECK(ok_payload(&out, 10));
    CHECK(mp_state_poll(&p, &a, &h, &out) == MP_NO_NEW);     /* seen already  */
    CHECK(mp_state_poll(&p, &b, &h, &out) == MP_OK);         /* independent   */
    CHECK(mp_state_read(&p, &h, &out) == MP_OK);             /* peek always   */

    payload_t v1 = make(20), v2 = make(30);
    mp_state_publish(&p, &v1, 2000, MP_STALE);
    mp_state_publish(&p, &v2, 3000, MP_INVALID);             /* v1 overwritten */
    CHECK(mp_state_poll(&p, &a, &h, &out) == MP_OK);
    CHECK(h.seq == 2 && h.validity == MP_INVALID && ok_payload(&out, 30));

    CHECK(mp_state_publish(&p, NULL, 0, MP_VALID) == MP_EINVAL);
    CHECK(mp_state_init(&p, st, 1, sizeof(payload_t), slots) == MP_EINVAL);   /* too small */
    CHECK(mp_state_init(&p, st, sizeof st / sizeof st[0], sizeof(payload_t), 0) == MP_EINVAL);
    CHECK(mp_state_init(&p, st, sizeof st / sizeof st[0], sizeof(payload_t), 3) == MP_EINVAL);
}

/* ---- stream pool ----------------------------------------------------- */
static void test_stream(void)
{
    MP_STREAM_STORAGE(st, payload_t, 4);
    mp_stream_pool_t p;
    CHECK(mp_stream_init(&p, st, sizeof st / sizeof st[0], sizeof(payload_t), 4) == MP_OK);

    mp_header_t h;
    payload_t out;
    mp_stream_sub_t fast = {0}, slow = {0};
    CHECK(mp_stream_read(&p, &fast, &h, &out) == MP_EMPTY);

    /* No overrun: items arrive in order, once. */
    for (uint64_t i = 0; i < 3; i++) {
        payload_t v = make(i);
        mp_stream_publish(&p, &v, 100 + i, MP_VALID);
    }
    for (uint64_t i = 0; i < 3; i++) {
        CHECK(mp_stream_read(&p, &fast, &h, &out) == MP_OK);
        CHECK(h.seq == i && h.timestamp == 100 + i && ok_payload(&out, i));
    }
    CHECK(mp_stream_read(&p, &fast, &h, &out) == MP_EMPTY);
    CHECK(fast.overruns == 0);

    /* Overrun: publish 10 more (total 13); capacity 4 -> slow keeps seq 9..12. */
    for (uint64_t i = 3; i < 13; i++) {
        payload_t v = make(i);
        mp_stream_publish(&p, &v, 100 + i, MP_VALID);
    }
    CHECK(mp_stream_read(&p, &slow, &h, &out) == MP_OK);
    CHECK(h.seq == 9 && ok_payload(&out, 9));
    CHECK(slow.overruns == 9);                               /* seq 0..8 lost */
    for (uint64_t i = 10; i < 13; i++) {
        CHECK(mp_stream_read(&p, &slow, &h, &out) == MP_OK && h.seq == i);
    }
    CHECK(mp_stream_read(&p, &slow, &h, &out) == MP_EMPTY);

    /* Subscribers are independent: fast has its own accounting. */
    CHECK(mp_stream_read(&p, &fast, &h, &out) == MP_OK);
    CHECK(h.seq == 9 && fast.overruns == 6);                 /* 3..8 lost     */
    /* delivered + lost == published */
    CHECK(slow.cursor == 13 && slow.overruns + 4 == 13);

    /* Exactly full (head - cursor == capacity) is not an overrun. */
    mp_stream_sub_t edge = { .cursor = 9, .overruns = 0 };
    CHECK(mp_stream_read(&p, &edge, &h, &out) == MP_OK && h.seq == 9 && edge.overruns == 0);
}

/* ---- priority stream ------------------------------------------------- */
static void test_prio(void)
{
    MP_STREAM_STORAGE(s0, payload_t, 2);
    MP_STREAM_STORAGE(s1, payload_t, 2);
    MP_STREAM_STORAGE(s2, payload_t, 2);
    MP_STREAM_STORAGE(s3, payload_t, 2);
    mp_word_t *const stor[MP_PRIO_COUNT] = { s0, s1, s2, s3 };
    const size_t words[MP_PRIO_COUNT] = { sizeof s0 / sizeof s0[0], sizeof s1 / sizeof s1[0],
                                          sizeof s2 / sizeof s2[0], sizeof s3 / sizeof s3[0] };
    const size_t cap[MP_PRIO_COUNT] = { 2, 2, 2, 2 };
    mp_prio_pool_t p;
    CHECK(mp_prio_init(&p, stor, words, cap, sizeof(payload_t)) == MP_OK);

    mp_prio_sub_t sub;
    memset(&sub, 0, sizeof sub);
    mp_header_t h;
    payload_t out, v;
    mp_priority_t pr;
    CHECK(mp_prio_read(&p, &sub, &pr, &h, &out) == MP_EMPTY);

    /* Arrival order: low, normal, low, critical, high. */
    v = make(1); mp_prio_publish(&p, MP_PRIO_LOW, &v, 1, MP_VALID);
    v = make(2); mp_prio_publish(&p, MP_PRIO_NORMAL, &v, 2, MP_VALID);
    v = make(3); mp_prio_publish(&p, MP_PRIO_LOW, &v, 3, MP_VALID);
    v = make(4); mp_prio_publish(&p, MP_PRIO_CRITICAL, &v, 4, MP_VALID);
    v = make(5); mp_prio_publish(&p, MP_PRIO_HIGH, &v, 5, MP_VALID);

    const struct { mp_priority_t pr; uint64_t val; } expect[] = {
        { MP_PRIO_CRITICAL, 4 }, { MP_PRIO_HIGH, 5 }, { MP_PRIO_NORMAL, 2 },
        { MP_PRIO_LOW, 1 },      { MP_PRIO_LOW, 3 },
    };
    for (size_t i = 0; i < sizeof expect / sizeof expect[0]; i++) {
        CHECK(mp_prio_read(&p, &sub, &pr, &h, &out) == MP_OK);
        CHECK(pr == expect[i].pr && ok_payload(&out, expect[i].val));
    }
    CHECK(mp_prio_read(&p, &sub, &pr, &h, &out) == MP_EMPTY);

    /* Isolation: flooding LOW does not disturb a pending CRITICAL command. */
    v = make(100); mp_prio_publish(&p, MP_PRIO_CRITICAL, &v, 10, MP_VALID);
    for (uint64_t i = 0; i < 50; i++) {
        v = make(200 + i); mp_prio_publish(&p, MP_PRIO_LOW, &v, 11 + i, MP_VALID);
    }
    CHECK(mp_prio_read(&p, &sub, &pr, &h, &out) == MP_OK);
    CHECK(pr == MP_PRIO_CRITICAL && ok_payload(&out, 100));
    CHECK(mp_prio_read(&p, &sub, &pr, &h, &out) == MP_OK && pr == MP_PRIO_LOW);
    CHECK(sub.level[MP_PRIO_LOW].overruns > 0);              /* low lost items */
    CHECK(sub.level[MP_PRIO_CRITICAL].overruns == 0);

    CHECK(mp_prio_publish(&p, MP_PRIO_COUNT, &v, 0, MP_VALID) == MP_EINVAL);
}

/* ---- concurrency stress: 1 writer, 3 readers -------------------------- */
#define STRESS_ITEMS 2000000u
#define READERS 3

static mp_state_pool_t g_state;
static mp_stream_pool_t g_stream;
static atomic_int g_done;
static atomic_int g_bad;
static atomic_uint_least64_t g_state_reads[READERS];
static atomic_uint_least64_t g_state_busy[READERS];
static atomic_uint_least64_t g_stream_accounted[READERS];

static void *writer(void *arg)
{
    (void)arg;
    for (uint64_t i = 0; i < STRESS_ITEMS; i++) {
        payload_t v = make(i);
        mp_state_publish(&g_state, &v, i, MP_VALID);
        mp_stream_publish(&g_stream, &v, i, MP_VALID);
    }
    atomic_store(&g_done, 1);
    return NULL;
}

static void *reader(void *arg)
{
    int id = (int)(intptr_t)arg;
    mp_state_sub_t ss = {0};
    mp_stream_sub_t ts = {0};
    mp_header_t h;
    payload_t out;
    uint64_t last_state = 0, last_stream = 0;
    int have_state = 0, have_stream = 0;
    uint64_t state_reads = 0, state_busy = 0;

    for (;;) {
        int finished = atomic_load(&g_done);
        mp_status_t st = mp_state_poll(&g_state, &ss, &h, &out);
        if (st == MP_BUSY) {
            state_busy++;
        }
        if (st == MP_OK) {
            state_reads++;
            if (!ok_payload(&out, h.seq) || h.timestamp != h.seq ||
                (have_state && h.seq <= last_state)) {
                atomic_fetch_add(&g_bad, 1);
            }
            last_state = h.seq; have_state = 1;
        }
        while ((st = mp_stream_read(&g_stream, &ts, &h, &out)) == MP_OK) {
            if (!ok_payload(&out, h.seq) || h.timestamp != h.seq ||
                (have_stream && h.seq <= last_stream)) {
                atomic_fetch_add(&g_bad, 1);
            }
            last_stream = h.seq; have_stream = 1;
        }
        if (finished && st == MP_EMPTY) {
            break;
        }
    }
    atomic_store(&g_state_reads[id], state_reads);
    atomic_store(&g_state_busy[id], state_busy);
    /* delivered + lost must equal everything published */
    atomic_store(&g_stream_accounted[id], ts.cursor);
    if (ts.cursor != STRESS_ITEMS) {
        atomic_fetch_add(&g_bad, 1);
    }
    return NULL;
}

static void test_stress(size_t slots)
{
    MP_STATE_STORAGE(sst, payload_t, 2);
    MP_STREAM_STORAGE(tst, payload_t, 64);
    atomic_store(&g_done, 0);
    mp_state_init(&g_state, sst, sizeof sst / sizeof sst[0], sizeof(payload_t), slots);
    mp_stream_init(&g_stream, tst, sizeof tst / sizeof tst[0], sizeof(payload_t), 64);

    pthread_t w, r[READERS];
    for (intptr_t i = 0; i < READERS; i++) {
        pthread_create(&r[i], NULL, reader, (void *)i);
    }
    pthread_create(&w, NULL, writer, NULL);
    pthread_join(w, NULL);
    for (int i = 0; i < READERS; i++) {
        pthread_join(r[i], NULL);
    }
    CHECK(atomic_load(&g_bad) == 0);
    printf("stress (%zu-slot state pool): bad=%d, state reads / BUSY per reader =",
           slots, atomic_load(&g_bad));
    for (int i = 0; i < READERS; i++) {
        printf(" %llu/%llu", (unsigned long long)atomic_load(&g_state_reads[i]),
               (unsigned long long)atomic_load(&g_state_busy[i]));
    }
    printf("\n");
}

int main(void)
{
    test_validity();
    test_state(MP_STATE_SINGLE_SLOT);
    test_state(MP_STATE_DOUBLE_SLOT);
    test_stream();
    test_prio();
    test_stress(MP_STATE_SINGLE_SLOT);
    test_stress(MP_STATE_DOUBLE_SLOT);
    if (failures == 0) {
        printf("ALL TESTS PASSED\n");
        return 0;
    }
    printf("%d FAILURE(S)\n", failures);
    return 1;
}
