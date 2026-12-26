# Memory Pools - Software Requirements Specification

| Item | Value |
|---|---|
| Document | MP-SRS-001 |
| Version | 0.1 (draft) |
| Date | 2026-12-26 |
| Component | Memory Pools (publish/subscribe data exchange) for satellite On-Board Computer (OBC) software |
| Implementation | C11 library in `c/` (`mempool.h`, `mempool.c`) |
| Formal model | Lean 4 library in `MemoryPools/` |

## 1. Introduction

### 1.1 Purpose

This document specifies the requirements for the Memory Pools component: a small publish/subscribe data-exchange layer for OBC flight software. It is the baseline for design, implementation, verification and review.

### 1.2 Scope

The component provides typed, statically allocated pools through which one publisher distributes data to many subscribers. It covers:

- sensor data pools (data acquired from different systems),
- actuator data pools (commands to different actuators),
- telemetry (TM) pools,
- telecommand (TC) pools with priority handling.

It does not cover packet encoding (CCSDS/PUS), the command dispatcher, scheduling, persistent storage, or inter-processor transport.

### 1.3 Source requirements

The needs below come from the original architecture statement (`MemoryPoolArchitectureRequirements.txt`) and the stakeholder clarifications that followed.

| ID | Stakeholder need |
|---|---|
| N-1 | Memory pools with the publish/subscribe pattern for satellite OBC software. |
| N-2 | Telemetry and telecommand data form separate pools. |
| N-3 | Data from different sensors and systems form separate pools. |
| N-4 | Actuator data for different actuators form separate pools. |
| N-5 | The data structure is elegant, not overly complicated, and mostly one publisher with many subscribers. |
| N-6 | Related literature is reviewed (ARINC 653 sampling/queuing ports, cFS software bus, ECSS PUS data pool, F Prime, uORB/zbus). |
| N-7 | Implementation in Lean and C. |
| N-8 | Priority handling for telecommands. |
| N-9 | Data validity and timestamps. |
| N-10 | Each state pool is configurable as a single-slot or two-slot pool. |

### 1.4 Definitions

| Term | Meaning |
|---|---|
| Pool | A fixed-size region of memory owned by one publisher and readable by many subscribers. |
| Publisher | The single writer of a pool. |
| Subscriber | Any reader of a pool. Holds its own read state. |
| Item | One published datum: header plus payload. |
| Header | Sequence number, timestamp, validity. |
| State pool | Pool that holds only the latest value (sampling semantics). |
| Stream pool | Pool that holds the last N items in a ring buffer (queuing semantics). |
| Priority pool | A set of stream pools, one per priority level. |
| Slot | One storage cell holding one item. |
| Overrun | A subscriber falls more than N items behind a stream pool and loses the oldest items. |
| Seqlock | Lock-free scheme in which a reader validates that the writer did not change a slot during the copy. |

### 1.5 Requirement conventions

- Requirement IDs have the form `MP-<AREA>-<nnn>`. Areas: ARC (architecture), DAT (data), STA (state pool), STR (stream pool), PRI (priority pool), RES (resources), TIM (timing), CON (concurrency), INT (interface), QUA (quality).
- "Shall" marks a mandatory requirement.
- Verification methods: **T** test, **P** formal proof in Lean, **A** analysis, **I** inspection.
- Status: **Met** means implemented and verified by the stated method. **Partial** means implemented but only partly verified. **Open** means not implemented.

## 2. System context

```mermaid
flowchart LR
    subgraph Publishers
        S[Sensor drivers]
        A[AOCS / control]
        H[Housekeeping]
        E[Event collector]
        D[TC decoder]
    end
    subgraph Pools
        SP[State pools: sensors, actuator commands, HK TM]
        EP[Stream pool: event TM]
        TP[Priority pool: TC]
    end
    subgraph Subscribers
        AO[AOCS / FDIR]
        AD[Actuator drivers]
        TM[TM encoder]
        CD[Command dispatcher]
    end
    S --> SP
    A --> SP
    H --> SP
    E --> EP
    D --> TP
    SP --> AO
    SP --> AD
    SP --> TM
    EP --> TM
    TP --> CD
```

Typical mapping:

| Domain | Pool kind | Publisher | Subscribers |
|---|---|---|---|
| Sensor data (per sensor or system) | State | Sensor driver | Control, FDIR, TM |
| Actuator commands (per actuator) | State | Control | Actuator driver |
| Housekeeping TM | State | Housekeeping | TM encoder |
| Event TM | Stream | Event collector | TM encoder |
| Telecommands | Priority | TC decoder | Command dispatcher |

## 3. Requirements

### 3.1 Architecture

| ID | Requirement | Verif. |
|---|---|---|
| MP-ARC-001 | The component shall provide three pool kinds: state pool, stream pool and priority pool. | I |
| MP-ARC-002 | Each pool shall have exactly one publisher and shall support any number of subscribers. | I |
| MP-ARC-003 | Each sensor, actuator, TM stream and TC stream shall be representable as its own independent pool instance. | I, T |
| MP-ARC-004 | Pools shall not share storage. Publishing to one pool shall not modify any other pool. | I |
| MP-ARC-005 | Subscribers shall not be able to modify a pool. Reading shall not change pool state. | P, I |

Note: the single-publisher rule (MP-ARC-002) is a usage contract. The library does not detect a second writer. Where several tasks must write one logical stream, one collector task shall be the sole publisher.

### 3.2 Data items, validity and timestamps

| ID | Requirement | Verif. |
|---|---|---|
| MP-DAT-001 | Every item shall carry a header with a sequence number, a timestamp and a validity value, plus the payload. | T |
| MP-DAT-002 | The pool, not the caller, shall assign the sequence number. The first item of a pool shall have sequence 0 and each following item shall be exactly one greater. | P, T |
| MP-DAT-003 | The publisher shall supply the acquisition timestamp (on-board time, 64-bit ticks) and the declared validity (`valid`, `stale`, `invalid`). The pool shall store them unchanged. | T |
| MP-DAT-004 | The component shall provide an effective-validity function that, given the current time and a maximum age, returns `stale` for a declared-`valid` item whose age is greater than the maximum age, and otherwise the declared validity. | P, T |
| MP-DAT-005 | The effective validity shall never be better than the declared validity (order: valid, stale, invalid). `invalid` shall never be upgraded. | P, T |
| MP-DAT-006 | An item whose age equals the maximum age shall still be treated as fresh. If the current time is earlier than the item timestamp, the item shall not be treated as stale. | P, T |
| MP-DAT-007 | A payload shall be delivered consistently: a subscriber shall never receive a payload mixed from two publications. | T, A |
| MP-DAT-008 | Payload size shall be fixed per pool at initialisation and may be any size greater than zero. | T |

### 3.3 State pool (latest value)

| ID | Requirement | Verif. |
|---|---|---|
| MP-STA-001 | A state pool shall provide the most recently published item to any subscriber. | P, T |
| MP-STA-002 | Reading a state pool before the first publication shall return `MP_EMPTY`. | T |
| MP-STA-003 | A subscriber poll shall return the latest item only if the subscriber has not already received it, and `MP_NO_NEW` otherwise. | P, T |
| MP-STA-004 | An up-to-date subscriber shall receive every new publication that is still the latest at the time of its poll. A second poll with no new publication shall return nothing. | P, T |
| MP-STA-005 | Subscriber state shall be independent: one subscriber polling shall not affect what another receives. | T |
| MP-STA-006 | A plain read (peek) shall return the latest item regardless of whether it was received before. | T |
| MP-STA-007 | When several publications occur between two polls, the subscriber shall receive only the latest one (intermediate values are intentionally discarded). | T |
| MP-STA-008 | Each state pool shall be configurable at initialisation as single-slot or two-slot. Any other slot count shall be rejected with `MP_EINVAL`. | T |
| MP-STA-009 | Observable behaviour (latest value, sequence, validity, poll) shall be identical in single-slot and two-slot configurations. | P, T |
| MP-STA-010 | In the two-slot configuration, item `k` shall be stored in slot `k mod 2`, so that a publication never writes the slot that holds the latest item. | P |
| MP-STA-011 | In the single-slot configuration, a reader that overlaps a publication shall retry and, after the retry limit, return `MP_BUSY`. In the two-slot configuration this shall occur only if the publisher publishes twice during one read. | A, T |

Guidance: use two slots where read latency must be bounded and the extra memory is acceptable. Use one slot to minimise memory.

### 3.4 Stream pool (bounded FIFO)

| ID | Requirement | Verif. |
|---|---|---|
| MP-STR-001 | A stream pool shall retain the last N published items, where N (capacity, N >= 1) is set at initialisation. | P, T |
| MP-STR-002 | Each subscriber shall have its own read cursor and overrun counter. | P, T |
| MP-STR-003 | Subscribers shall receive items in publication order, with no duplicates. | P, T |
| MP-STR-004 | A subscriber that is at most N items behind shall lose no items. | P, T |
| MP-STR-005 | A subscriber that is more than N items behind shall resume at the oldest retained item (`head - N`) and its overrun counter shall increase by exactly the number of items lost. | P, T |
| MP-STR-006 | For every subscriber, items delivered plus items lost shall equal items published. | P, T |
| MP-STR-007 | Reading with no unread items shall return `MP_EMPTY` and leave the subscriber unchanged. | P, T |
| MP-STR-008 | Publishing shall never block and shall overwrite the oldest item when the ring is full. | A, T |
| MP-STR-009 | A slow subscriber shall not delay or affect the publisher or other subscribers. | P, T |

### 3.5 Priority pool (telecommands)

| ID | Requirement | Verif. |
|---|---|---|
| MP-PRI-001 | A priority pool shall provide four priority levels: critical, high, normal, low (critical highest). | I |
| MP-PRI-002 | The publisher shall select the level of each item at publication. | T |
| MP-PRI-003 | A subscriber read shall return an item from the highest-priority level that has unread items for that subscriber. | P, T |
| MP-PRI-004 | Within one level, items shall be delivered first-in first-out. | P, T |
| MP-PRI-005 | Publishing to one level shall not modify any other level. In particular, a burst of low-priority items shall not overwrite higher-priority items. | P, T |
| MP-PRI-006 | Each level shall have its own capacity, set at initialisation. Per-level overrun accounting shall follow MP-STR-005. | T |
| MP-PRI-007 | If a read of a level fails with `MP_BUSY`, the read shall return `MP_BUSY` and shall not fall through to a lower priority level. | I |
| MP-PRI-008 | An invalid priority value at publication shall be rejected with `MP_EINVAL`. | T |

Constraint: strict priority can starve lower levels. Anti-starvation policy, command execution time windows and expiry belong to the command dispatcher and are out of scope (see section 6).

### 3.6 Resources

| ID | Requirement | Verif. |
|---|---|---|
| MP-RES-001 | The component shall not use dynamic memory allocation. | I |
| MP-RES-002 | All pool storage shall be provided by the caller at initialisation. The component shall provide macros that size storage for a given payload type, slot count or capacity. | I, T |
| MP-RES-003 | Initialisation shall reject null arguments, zero payload size, zero capacity and storage that is too small with `MP_EINVAL`. | T |
| MP-RES-004 | Storage per slot shall be `4 + ceil(payload_bytes / 8)` words of 8 bytes. | I |

### 3.7 Timing

| ID | Requirement | Verif. |
|---|---|---|
| MP-TIM-001 | Every operation shall have a bounded execution time with no unbounded loops. | A, I |
| MP-TIM-002 | A publication shall complete in time proportional to the payload size only, independent of the number and behaviour of subscribers. | A |
| MP-TIM-003 | A read shall make at most `MP_MAX_RETRIES` attempts (default 8) before returning `MP_BUSY`. | I, T |

### 3.8 Concurrency

| ID | Requirement | Verif. |
|---|---|---|
| MP-CON-001 | The component shall use no locks, mutexes or interrupt masking. | I |
| MP-CON-002 | All shared accesses shall be C11 atomic operations so that concurrent publication and reading is free of data races. | I, T (ThreadSanitizer) |
| MP-CON-003 | A reader shall never return a torn item. A read that overlaps a write shall be detected and retried. | T, A |
| MP-CON-004 | The component shall require lock-free 64-bit atomics and shall fail to compile otherwise, unless explicitly overridden. | I |
| MP-CON-005 | The publisher shall publish with release/acquire ordering so that a subscriber that observes a new count or head also observes the item data. | A |

### 3.9 Interface

| ID | Requirement | Verif. |
|---|---|---|
| MP-INT-001 | The interface shall be a C11 header (`mempool.h`) with no platform dependencies other than `<stdatomic.h>`, `<stddef.h>`, `<stdint.h>`. | I |
| MP-INT-002 | Operations shall return a status: `MP_OK`, `MP_EMPTY`, `MP_NO_NEW`, `MP_BUSY` or `MP_EINVAL`. | T |
| MP-INT-003 | Null or invalid arguments shall return `MP_EINVAL` and shall not modify pool state. | T |
| MP-INT-004 | The output buffer shall be meaningful only when `MP_OK` is returned. | I |
| MP-INT-005 | Sequence numbers and timestamps shall be 64-bit. At 1 kHz, sequence wraparound would take more than 500 million years, so no wraparound handling is required. | A |

### 3.10 Quality

| ID | Requirement | Verif. |
|---|---|---|
| MP-QUA-001 | The C source shall compile without warnings with `-std=c11 -Wall -Wextra -Wpedantic -Wconversion`. | T |
| MP-QUA-002 | The sequential behaviour of the pools shall be specified as a Lean 4 model, with theorems for the properties marked P above. | P |
| MP-QUA-003 | The C implementation shall be validated by unit tests and a multi-threaded stress test (one publisher, several subscribers) including a ThreadSanitizer run. | T |
| MP-QUA-004 | MISRA C compliance is not claimed. Any compliance claim requires a separate static-analysis activity. | I |

## 4. Verification

### 4.1 Approach

| Method | Evidence |
|---|---|
| P (proof) | Theorems in `MemoryPools/*.lean`. Apply to the Lean model only, not directly to the C code. |
| T (test) | `c/tests/test_mempool.c`: `test_validity`, `test_state` (single and two slot), `test_stream`, `test_prio`, `test_stress` (single and two slot). Run with `make -C c test` and `make -C c tsan`. |
| A, I | Design analysis and code inspection. |

### 4.2 Traceability

| Requirement | Lean theorem(s) | C test(s) |
|---|---|---|
| MP-DAT-002 | `StreamPool.publish_inv`, `StatePool.publish_count` | `test_state`, `test_stream` |
| MP-DAT-004, 005, 006 | `Item.effectiveValidity_rank_le`, `_invalid`, `_fresh`, `_old` | `test_validity` |
| MP-STA-001, 003, 004 | `StatePool.peek_publish`, `poll_after_publish`, `poll_twice` | `test_state` |
| MP-STA-009 | `StreamPool.toState_publish`, `latest_publish`, `latest_seq` | `test_state`, `test_stress` |
| MP-STA-010 | `TwoSlotState.write_spares_latest`, `slot_reused_after_two` | `test_stress` (BUSY count) |
| MP-STR-001, 003, 004 | `StreamPool.publish_inv`, `read_some`, `read_no_overrun` | `test_stream` |
| MP-STR-005, 006 | `StreamPool.read_overrun`, `read_some` | `test_stream`, `test_stress` |
| MP-STR-007 | `StreamPool.read_empty` | `test_stream` |
| MP-PRI-003 | `PriorityStream.read_priority`, `readFrom_prefix` | `test_prio` |
| MP-PRI-005 | `PriorityStream.publish_other` | `test_prio` |
| MP-CON-002, 003 | (not modelled) | `test_stress`, `make tsan` |

## 5. Status summary

| Area | Status |
|---|---|
| ARC, DAT, STA, STR, PRI | Met by implementation, Lean proofs and tests. MP-ARC-002 is a usage contract that is not enforced. |
| RES, INT, QUA-001..003 | Met. |
| CON | Partial. Verified by tests and ThreadSanitizer only. The seqlock is not formally verified. |
| TIM | Partial. Bounded by inspection. No worst-case execution time measured on target hardware. |
| QUA-004 | Open. No MISRA analysis done. |

## 6. Assumptions, limitations and open items

1. **Single publisher.** Enforced by convention only. A second writer would corrupt the sequence.
2. **Time source.** The publisher supplies timestamps. The component does not read a clock and does not check that timestamps increase. The sequence number is the ordering authority.
3. **No formal link from Lean to C.** The Lean model and C code were written separately and are kept consistent by design and tests. Differential testing or deductive verification of the C code (for example Frama-C) would close the gap.
4. **Concurrency model not proved.** The Lean model is sequential. A seqlock interleaving model is a possible extension.
5. **Strict priority.** Starvation of low levels is not mitigated. Rate limiting or aging is a dispatcher decision.
6. **Telecommand expiry and execution windows** are not part of the pool.
7. **Target platform.** Requires lock-free 64-bit atomics. 32-bit targets without them need `MP_NO_LOCKFREE_CHECK` or a different sequence type, and a re-assessment of MP-CON-002 and MP-TIM-003.
8. **Multi-core and memory protection.** Cache coherence, memory-protection units and shared memory between cores or processors are not addressed.
9. **Pool registry.** A central registry mapping pool identifiers to pool instances (for example for PUS-style housekeeping) is not provided. Each pool is a separate object.
10. **Statistics.** Per-subscriber overrun counts exist. Per-pool publication counters beyond the sequence number are not provided.
