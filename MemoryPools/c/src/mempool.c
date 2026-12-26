#include "mempool.h"

#include <string.h>

/* Slot layout (array of mp_word_t):
 *   [0] lock      seqlock counter: odd while the writer is inside the slot,
 *                 0 = never written
 *   [1] seq       sequence number of the item
 *   [2] ts        acquisition timestamp
 *   [3] validity
 *   [4..] payload, zero padded to 8-byte words
 * Every cell is accessed atomically so concurrent read/write is well defined.
 */
enum { W_LOCK = 0, W_SEQ = 1, W_TS = 2, W_VALID = 3 };

#define RLX memory_order_relaxed

static void slot_write(mp_word_t *s, size_t payload_size, const void *payload,
                       mp_seq_t seq, mp_time_t ts, mp_validity_t v)
{
    uint64_t lock = atomic_load_explicit(&s[W_LOCK], RLX);   /* single writer */
    atomic_store_explicit(&s[W_LOCK], lock + 1u, RLX);       /* odd: writing  */
    atomic_thread_fence(memory_order_release);

    atomic_store_explicit(&s[W_SEQ], seq, RLX);
    atomic_store_explicit(&s[W_TS], ts, RLX);
    atomic_store_explicit(&s[W_VALID], (uint64_t)v, RLX);

    const uint8_t *src = (const uint8_t *)payload;
    size_t words = MP_PAYLOAD_WORDS(payload_size);
    for (size_t i = 0; i < words; i++) {
        uint64_t w = 0;
        size_t n = payload_size - i * 8u;
        memcpy(&w, src + i * 8u, n < 8u ? n : 8u);
        atomic_store_explicit(&s[MP_SLOT_HDR_WORDS + i], w, RLX);
    }

    atomic_store_explicit(&s[W_LOCK], lock + 2u, memory_order_release); /* even */
}

/* MP_OK, MP_EMPTY (never written) or MP_BUSY (writer active / torn read). */
static mp_status_t slot_read(const mp_word_t *s, size_t payload_size,
                             mp_header_t *hdr, void *out)
{
    mp_word_t *cs = (mp_word_t *)s;   /* atomic loads do not modify */
    uint64_t l1 = atomic_load_explicit(&cs[W_LOCK], memory_order_acquire);
    if (l1 == 0u) {
        return MP_EMPTY;
    }
    if (l1 & 1u) {
        return MP_BUSY;
    }

    mp_header_t h;
    h.seq       = atomic_load_explicit(&cs[W_SEQ], RLX);
    h.timestamp = atomic_load_explicit(&cs[W_TS], RLX);
    h.validity  = (mp_validity_t)atomic_load_explicit(&cs[W_VALID], RLX);

    uint8_t *dst = (uint8_t *)out;
    size_t words = MP_PAYLOAD_WORDS(payload_size);
    for (size_t i = 0; i < words; i++) {
        uint64_t w = atomic_load_explicit(&cs[MP_SLOT_HDR_WORDS + i], RLX);
        size_t n = payload_size - i * 8u;
        memcpy(dst + i * 8u, &w, n < 8u ? n : 8u);
    }

    atomic_thread_fence(memory_order_acquire);
    uint64_t l2 = atomic_load_explicit(&cs[W_LOCK], RLX);
    if (l1 != l2) {
        return MP_BUSY;
    }
    *hdr = h;
    return MP_OK;
}

/* ---- Validity --------------------------------------------------------- */

mp_validity_t mp_effective_validity(const mp_header_t *hdr, mp_time_t now,
                                    mp_time_t max_age)
{
    if (hdr->validity == MP_INVALID) {
        return MP_INVALID;
    }
    /* ts + max_age < now, written without overflow */
    if (now > hdr->timestamp && now - hdr->timestamp > max_age) {
        return MP_STALE;
    }
    return hdr->validity;
}

/* ---- State pool ------------------------------------------------------- */

static mp_word_t *state_slot(const mp_state_pool_t *p, mp_seq_t k)
{
    return p->words + (size_t)(k % p->slots) * MP_SLOT_WORDS(p->payload_size);
}

mp_status_t mp_state_init(mp_state_pool_t *p, mp_word_t *storage,
                          size_t storage_words, size_t payload_size,
                          size_t slots)
{
    if (p == NULL || storage == NULL || payload_size == 0u ||
        (slots != MP_STATE_SINGLE_SLOT && slots != MP_STATE_DOUBLE_SLOT) ||
        storage_words < slots * MP_SLOT_WORDS(payload_size)) {
        return MP_EINVAL;
    }
    for (size_t i = 0; i < slots * MP_SLOT_WORDS(payload_size); i++) {
        atomic_init(&storage[i], 0u);
    }
    p->words        = storage;
    p->payload_size = payload_size;
    p->slots        = slots;
    atomic_init(&p->count, 0u);
    return MP_OK;
}

mp_status_t mp_state_publish(mp_state_pool_t *p, const void *payload,
                             mp_time_t timestamp, mp_validity_t validity)
{
    if (p == NULL || payload == NULL) {
        return MP_EINVAL;
    }
    mp_seq_t seq = atomic_load_explicit(&p->count, RLX);      /* single writer */
    slot_write(state_slot(p, seq), p->payload_size, payload, seq, timestamp, validity);
    atomic_store_explicit(&p->count, seq + 1u, memory_order_release);
    return MP_OK;
}

mp_status_t mp_state_read(const mp_state_pool_t *p, mp_header_t *hdr, void *out)
{
    if (p == NULL || hdr == NULL || out == NULL) {
        return MP_EINVAL;
    }
    mp_state_pool_t *cp = (mp_state_pool_t *)p;
    for (int i = 0; i < MP_MAX_RETRIES; i++) {
        mp_seq_t count = atomic_load_explicit(&cp->count, memory_order_acquire);
        if (count == 0u) {
            return MP_EMPTY;
        }
        mp_seq_t latest = count - 1u;
        mp_status_t st = slot_read(state_slot(p, latest), p->payload_size, hdr, out);
        if (st == MP_OK && hdr->seq == latest) {
            return MP_OK;
        }
        /* Writer active in this slot or slot recycled: reload and retry. */
    }
    return MP_BUSY;
}

mp_status_t mp_state_poll(const mp_state_pool_t *p, mp_state_sub_t *sub,
                          mp_header_t *hdr, void *out)
{
    if (sub == NULL) {
        return MP_EINVAL;
    }
    mp_status_t st = mp_state_read(p, hdr, out);
    if (st != MP_OK) {
        return st;
    }
    if (hdr->seq < sub->seen) {
        return MP_NO_NEW;
    }
    sub->seen = hdr->seq + 1u;
    return MP_OK;
}

/* ---- Stream pool ------------------------------------------------------ */

static mp_word_t *stream_slot(const mp_stream_pool_t *p, mp_seq_t k)
{
    return p->words + (size_t)(k % p->capacity) * MP_SLOT_WORDS(p->payload_size);
}

mp_status_t mp_stream_init(mp_stream_pool_t *p, mp_word_t *storage,
                           size_t storage_words, size_t payload_size,
                           size_t capacity)
{
    if (p == NULL || storage == NULL || payload_size == 0u || capacity == 0u ||
        storage_words < capacity * MP_SLOT_WORDS(payload_size)) {
        return MP_EINVAL;
    }
    for (size_t i = 0; i < capacity * MP_SLOT_WORDS(payload_size); i++) {
        atomic_init(&storage[i], 0u);
    }
    p->words        = storage;
    p->payload_size = payload_size;
    p->capacity     = capacity;
    atomic_init(&p->head, 0u);
    return MP_OK;
}

mp_status_t mp_stream_publish(mp_stream_pool_t *p, const void *payload,
                              mp_time_t timestamp, mp_validity_t validity)
{
    if (p == NULL || payload == NULL) {
        return MP_EINVAL;
    }
    mp_seq_t head = atomic_load_explicit(&p->head, RLX);      /* single writer */
    slot_write(stream_slot(p, head), p->payload_size, payload, head, timestamp, validity);
    atomic_store_explicit(&p->head, head + 1u, memory_order_release);
    return MP_OK;
}

int mp_stream_has_data(const mp_stream_pool_t *p, const mp_stream_sub_t *sub)
{
    mp_stream_pool_t *cp = (mp_stream_pool_t *)p;
    return sub->cursor < atomic_load_explicit(&cp->head, memory_order_acquire);
}

mp_status_t mp_stream_read(const mp_stream_pool_t *p, mp_stream_sub_t *sub,
                           mp_header_t *hdr, void *out)
{
    if (p == NULL || sub == NULL || hdr == NULL || out == NULL) {
        return MP_EINVAL;
    }
    mp_stream_pool_t *cp = (mp_stream_pool_t *)p;

    for (int i = 0; i < MP_MAX_RETRIES; i++) {
        mp_seq_t head = atomic_load_explicit(&cp->head, memory_order_acquire);
        if (sub->cursor >= head) {
            return MP_EMPTY;
        }
        /* Resume at the oldest retained item if the subscriber lagged. */
        mp_seq_t start = (head - sub->cursor > p->capacity)
                             ? head - p->capacity
                             : sub->cursor;

        mp_status_t st = slot_read(stream_slot(p, start), p->payload_size, hdr, out);
        if (st == MP_OK && hdr->seq == start) {
            sub->overruns += start - sub->cursor;
            sub->cursor = start + 1u;
            return MP_OK;
        }
        /* Collided with the writer or the slot was just recycled: reload head. */
    }
    return MP_BUSY;
}

/* ---- Priority stream -------------------------------------------------- */

mp_status_t mp_prio_init(mp_prio_pool_t *p,
                         mp_word_t *const storage[MP_PRIO_COUNT],
                         const size_t storage_words[MP_PRIO_COUNT],
                         const size_t capacity[MP_PRIO_COUNT],
                         size_t payload_size)
{
    if (p == NULL) {
        return MP_EINVAL;
    }
    for (int q = 0; q < MP_PRIO_COUNT; q++) {
        mp_status_t st = mp_stream_init(&p->level[q], storage[q], storage_words[q],
                                        payload_size, capacity[q]);
        if (st != MP_OK) {
            return st;
        }
    }
    return MP_OK;
}

mp_status_t mp_prio_publish(mp_prio_pool_t *p, mp_priority_t prio,
                            const void *payload, mp_time_t timestamp,
                            mp_validity_t validity)
{
    if (p == NULL || (unsigned)prio >= (unsigned)MP_PRIO_COUNT) {
        return MP_EINVAL;
    }
    return mp_stream_publish(&p->level[prio], payload, timestamp, validity);
}

mp_status_t mp_prio_read(const mp_prio_pool_t *p, mp_prio_sub_t *sub,
                         mp_priority_t *prio, mp_header_t *hdr, void *out)
{
    if (p == NULL || sub == NULL || prio == NULL) {
        return MP_EINVAL;
    }
    for (int q = 0; q < MP_PRIO_COUNT; q++) {
        if (!mp_stream_has_data(&p->level[q], &sub->level[q])) {
            continue;
        }
        mp_status_t st = mp_stream_read(&p->level[q], &sub->level[q], hdr, out);
        if (st == MP_OK) {
            *prio = (mp_priority_t)q;
            return MP_OK;
        }
        if (st != MP_EMPTY) {
            return st;   /* BUSY/EINVAL: do not skip to a lower priority */
        }
    }
    return MP_EMPTY;
}
