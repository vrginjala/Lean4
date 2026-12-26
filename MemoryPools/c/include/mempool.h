/*
 * mempool.h - publish/subscribe memory pools for a satellite OBC.
 *
 * Two pool kinds (mirroring ARINC 653 sampling / queuing ports):
 *
 *   mp_state_pool_t  latest value only   (sensors, actuator set-points, HK TM)
 *   mp_stream_pool_t bounded ring buffer (event TM, stored TM)
 *   mp_prio_pool_t   one ring per priority level (telecommands)
 *
 * Rules
 *   - Exactly ONE publisher per pool. Any number of subscribers.
 *   - No heap: the caller provides static storage (see MP_*_STORAGE).
 *   - Subscribers never block the publisher. A slow stream subscriber loses
 *     the oldest items; the loss is counted exactly in `overruns`.
 *   - Every item carries a pool-assigned sequence number, an acquisition
 *     timestamp and a publisher-declared validity.
 *   - All calls have bounded execution time (no unbounded loops).
 *
 * The behaviour of the sequential model is specified and proved in the Lean
 * development under ../MemoryPools/.
 *
 * Portability: 64-bit atomics must be lock-free (checked at compile time).
 */
#ifndef MEMPOOL_H
#define MEMPOOL_H

#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#ifndef MP_NO_LOCKFREE_CHECK
_Static_assert(ATOMIC_LLONG_LOCK_FREE == 2,
               "mempool needs lock-free 64-bit atomics (define MP_NO_LOCKFREE_CHECK to override)");
#endif

/* ---- Basic types ------------------------------------------------------ */

typedef uint64_t mp_seq_t;   /* pool-assigned, strictly increasing from 0   */
typedef uint64_t mp_time_t;  /* on-board time in ticks (e.g. microseconds)  */

typedef enum {
    MP_VALID   = 0,
    MP_STALE   = 1,
    MP_INVALID = 2
} mp_validity_t;

typedef enum {
    MP_OK     = 0,  /* item delivered                                        */
    MP_EMPTY  = 1,  /* nothing published / nothing unread                    */
    MP_NO_NEW = 2,  /* state pool: latest value already consumed             */
    MP_BUSY   = 3,  /* contention with the writer; retry later               */
    MP_EINVAL = 4   /* bad argument or too little storage                    */
} mp_status_t;

typedef struct {
    mp_seq_t      seq;
    mp_time_t     timestamp;
    mp_validity_t validity;
} mp_header_t;

/* Storage cell. Slots are arrays of these so the seqlock can use atomics. */
typedef atomic_uint_least64_t mp_word_t;

#define MP_SLOT_HDR_WORDS   4u
#define MP_PAYLOAD_WORDS(sz) (((size_t)(sz) + 7u) / 8u)
#define MP_SLOT_WORDS(sz)    (MP_SLOT_HDR_WORDS + MP_PAYLOAD_WORDS(sz))

/* Declare static storage, e.g.  MP_STREAM_STORAGE(ev_store, event_t, 32); */
#define MP_STATE_STORAGE(name, payload_type, slots) \
    static mp_word_t name[(size_t)(slots) * MP_SLOT_WORDS(sizeof(payload_type))]
#define MP_STREAM_STORAGE(name, payload_type, capacity) \
    static mp_word_t name[(size_t)(capacity) * MP_SLOT_WORDS(sizeof(payload_type))]

/* Maximum attempts a reader makes when it collides with the writer. */
#ifndef MP_MAX_RETRIES
#define MP_MAX_RETRIES 8
#endif

/* ---- Validity helper -------------------------------------------------- */

/* Validity as seen at time `now`: older than `max_age` => at most STALE;
 * INVALID is never upgraded. */
mp_validity_t mp_effective_validity(const mp_header_t *hdr, mp_time_t now,
                                    mp_time_t max_age);

/* ---- State pool (latest value) ---------------------------------------- */

/* Number of slots, chosen per pool at init time:
 *   MP_STATE_SINGLE_SLOT  1 slot, half the memory. A reader collides with the
 *                         writer whenever it overlaps a publish (retry/BUSY).
 *   MP_STATE_DOUBLE_SLOT  2 slots. Item k goes to slot k%2, so the slot holding
 *                         the latest value is never being written; a reader
 *                         collides only if the writer publishes twice during
 *                         one copy. Prefer for hard bounded read latency.
 * Semantics (latest value, sequence, validity) are identical in both modes. */
#define MP_STATE_SINGLE_SLOT 1u
#define MP_STATE_DOUBLE_SLOT 2u

typedef struct {
    mp_word_t            *words;
    size_t                payload_size;
    size_t                slots;   /* 1 or 2 */
    atomic_uint_least64_t count;   /* items published so far (writer stores) */
} mp_state_pool_t;

typedef struct {
    mp_seq_t seen;           /* next sequence number not yet consumed */
} mp_state_sub_t;

/* `slots` must be MP_STATE_SINGLE_SLOT or MP_STATE_DOUBLE_SLOT and
 * `storage_words` at least slots * MP_SLOT_WORDS(payload_size)
 * (use MP_STATE_STORAGE(name, type, slots)). */
mp_status_t mp_state_init(mp_state_pool_t *p, mp_word_t *storage,
                          size_t storage_words, size_t payload_size,
                          size_t slots);

/* Publisher only. */
mp_status_t mp_state_publish(mp_state_pool_t *p, const void *payload,
                             mp_time_t timestamp, mp_validity_t validity);

/* Latest value regardless of whether it was seen before.
 * `out` is only meaningful when MP_OK is returned. */
mp_status_t mp_state_read(const mp_state_pool_t *p, mp_header_t *hdr, void *out);

/* Latest value only if it is new for this subscriber (MP_NO_NEW otherwise). */
mp_status_t mp_state_poll(const mp_state_pool_t *p, mp_state_sub_t *sub,
                          mp_header_t *hdr, void *out);

/* ---- Stream pool (bounded FIFO per subscriber) ------------------------ */

typedef struct {
    mp_word_t           *words;
    size_t               payload_size;
    size_t               capacity;
    atomic_uint_least64_t head;   /* items published so far */
} mp_stream_pool_t;

typedef struct {
    mp_seq_t cursor;     /* next sequence number to read */
    uint64_t overruns;   /* items lost because the subscriber lagged */
} mp_stream_sub_t;

mp_status_t mp_stream_init(mp_stream_pool_t *p, mp_word_t *storage,
                           size_t storage_words, size_t payload_size,
                           size_t capacity);

/* Publisher only. Never blocks; overwrites the oldest item when full. */
mp_status_t mp_stream_publish(mp_stream_pool_t *p, const void *payload,
                              mp_time_t timestamp, mp_validity_t validity);

/* Next item for this subscriber. If the subscriber lagged by more than
 * `capacity` items it resumes at the oldest retained item and `overruns`
 * grows by the exact number of lost items. */
mp_status_t mp_stream_read(const mp_stream_pool_t *p, mp_stream_sub_t *sub,
                           mp_header_t *hdr, void *out);

/* True if the subscriber has unread items. */
int mp_stream_has_data(const mp_stream_pool_t *p, const mp_stream_sub_t *sub);

/* ---- Priority stream (telecommands) ----------------------------------- */

typedef enum {
    MP_PRIO_CRITICAL = 0,    /* highest */
    MP_PRIO_HIGH     = 1,
    MP_PRIO_NORMAL   = 2,
    MP_PRIO_LOW      = 3,
    MP_PRIO_COUNT    = 4
} mp_priority_t;

typedef struct {
    mp_stream_pool_t level[MP_PRIO_COUNT];
} mp_prio_pool_t;

typedef struct {
    mp_stream_sub_t level[MP_PRIO_COUNT];
} mp_prio_sub_t;

mp_status_t mp_prio_init(mp_prio_pool_t *p,
                         mp_word_t *const storage[MP_PRIO_COUNT],
                         const size_t storage_words[MP_PRIO_COUNT],
                         const size_t capacity[MP_PRIO_COUNT],
                         size_t payload_size);

/* Publisher only. A flood at one level cannot overwrite another level. */
mp_status_t mp_prio_publish(mp_prio_pool_t *p, mp_priority_t prio,
                            const void *payload, mp_time_t timestamp,
                            mp_validity_t validity);

/* Highest-priority unread item first; FIFO within a level. Strict priority
 * can starve low levels - the dispatcher owns any fairness policy. */
mp_status_t mp_prio_read(const mp_prio_pool_t *p, mp_prio_sub_t *sub,
                         mp_priority_t *prio, mp_header_t *hdr, void *out);

#ifdef __cplusplus
}
#endif

#endif /* MEMPOOL_H */
