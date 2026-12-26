# Memory Pools - Software Requirements Specification

| Item | Value |
|---|---|
| Document | MP-SRS-001 |
| Version | 0.2 (draft) |
| Date | 2026-12-26 |
| Component | On-board memory pools (publish/subscribe data exchange) for satellite On-Board Computer (OBC) software |

## 1. Introduction

### 1.1 Purpose

This document specifies what the memory pools of the OBC software shall do. It is independent of any programming language, design or existing implementation.

### 1.2 Scope

The memory pools hold and distribute:

- sensor and system data,
- actuator data,
- on-board parameters for housekeeping and monitoring,
- event reports,
- stored telemetry packets,
- telecommands awaiting execution.

The pools support the services of ECSS-E-ST-70-41C (PUS). They do not implement PUS message encoding, or the logic of the PUS services (for example time-based scheduling, parameter monitoring or report generation).

Neither reference standard specifies a "memory pool". PUS defines on-board objects and services; ARINC 653 defines communication mechanisms. This document maps pools onto those concepts.

### 1.3 References

| Ref | Document | How it was checked |
|---|---|---|
| [PUS] | ECSS-E-ST-70-41C, Telemetry and telecommand packet utilization, 15 April 2016 | Official text from ecss.nl. Clause numbers are cited. |
| [A653] | ARINC Specification 653, Part 1, Required Services | **Official text not available.** Checked against public secondary sources only (R1 to R3). |
| R1 | POK open-source ARINC 653 kernel (APEX headers and port code), github.com/pok-kernel/pok | |
| R2 | Zhao et al., Event-based formalization of ARINC 653, arXiv:1508.06479 | |
| R3 | Wikipedia, "ARINC 653" | |

### 1.4 Source tags

Each requirement carries its origin.

| Tag | Meaning |
|---|---|
| P x.y | PUS clause x.y. |
| A | ARINC 653 behaviour confirmed in R1, R2 or R3. |
| A? | ARINC 653 behaviour from general knowledge, **not confirmed** by any source retrieved. Check against the standard. |
| S N-n | Stakeholder need (Annex A). |
| D | Derived or project-specific. Not required by either standard. |

A tag followed by "adapted" means the standard concept is extended, typically to several subscribers.

### 1.5 Definitions

| Term | Meaning |
|---|---|
| Pool | A statically configured store of data with one defined exchange behaviour. |
| Source | The single producer of a pool's data. |
| Destination | A consumer of a pool's data. |
| Message | An indivisible unit of data written to or read from a pool. |
| Sampling pool | Holds the latest message only. A new message replaces the previous one (A653 sampling port, blackboard). |
| Queuing pool | Holds messages in first-in first-out order until each destination receives them (A653 queuing port, buffer). |
| Parameter pool | A set of identified on-board parameters (PUS on-board parameter). |
| Packet store | Time-tagged storage of telemetry packets for later retrieval (PUS ST[15]). |
| Refresh period | Maximum age at which a sampled message is still valid. |
| Partition | A space- and time-isolated application (A653). |

### 1.6 Conventions

"Shall" is mandatory, "should" is recommended, "may" is optional. Verification methods: **T** test, **A** analysis, **I** inspection.

## 2. Overview

| Pool type | Standard concept | Typical use |
|---|---|---|
| Sampling pool | A653 sampling port (between partitions), blackboard (within a partition) | Sensor data, actuator set-points |
| Queuing pool | A653 queuing port (between partitions), buffer (within a partition) | Commands and data that must not be overwritten |
| Parameter pool | PUS on-board parameters, used by ST[03], ST[12], ST[20] | Housekeeping, monitoring |
| Telecommand pool | Queuing behaviour with PUS ST[01] verification | Requests awaiting execution |
| Event pool | PUS ST[05] event reports | Events and anomalies |
| Packet store | PUS ST[15] | Telemetry storage and downlink |

```mermaid
flowchart LR
    SRC[Sensor, control and application sources] --> SP[Sampling pools]
    SRC --> PP[Parameter pool]
    SRC --> EP[Event pool]
    TCIN[Telecommand reception] --> TP[Telecommand pool]
    SP --> APP[Control, FDIR, actuator destinations]
    PP --> HK[Housekeeping, monitoring, parameter management]
    EP --> TMG[Telemetry generation]
    HK --> TMG
    TP --> EXE[Request execution]
    TMG --> PS[Packet stores]
    PS --> DL[Downlink]
```

## 3. Requirements

### 3.1 General and configuration

| ID | Requirement | Source | Verif. |
|---|---|---|---|
| MP-GEN-001 | All pools, their types, sources, destinations and capacities shall be defined by static configuration. | A, D | I |
| MP-GEN-002 | Each pool shall be created during initialisation. No pool shall be created, deleted or resized in normal operation, except packet stores as allowed by MP-PST-010. | A | I, T |
| MP-GEN-003 | Each pool shall have a unique name or identifier. | A | I |
| MP-GEN-004 | Each pool shall have exactly one source and one or more destinations. | S N-5, A adapted | I |
| MP-GEN-005 | Access to a pool shall have a declared direction (source or destination). An operation against the declared direction shall be rejected without changing the pool. | A | T |
| MP-GEN-006 | Each pool shall have a declared maximum message size. A message may be shorter. A longer or empty message shall be rejected. | A | T |
| MP-GEN-007 | A message shall be written and read as an indivisible unit. No destination shall receive parts of different messages. | A | T, A |
| MP-GEN-008 | Where source and destination are in different partitions, data shall pass only through configured channels. No application shall access another partition's memory. | A | I, A |
| MP-GEN-009 | Telemetry, telecommand, sensor and actuator data shall be held in separate pools. Data of different sensor systems and of different actuators shall be separable into different pools. | S N-2, N-3, N-4 | I |
| MP-GEN-010 | Activity or failure of one pool or destination shall not corrupt the content of any other pool. | A, D | T, A |

### 3.2 Sampling pools

| ID | Requirement | Source | Verif. |
|---|---|---|---|
| MP-SMP-001 | A sampling pool shall hold at most one current message, and each new message shall replace it. | A | T |
| MP-SMP-002 | Reading shall not consume or modify the message. | A | T |
| MP-SMP-003 | All destinations shall be able to read the current message independently. | A adapted | T |
| MP-SMP-004 | Each sampling pool shall have a configured refresh period greater than zero. | A | I |
| MP-SMP-005 | A read shall return the message, its length and its validity. | A | T |
| MP-SMP-006 | The validity shall be VALID when the age of the message is less than or equal to the refresh period, and INVALID otherwise. | A | T |
| MP-SMP-007 | A read of an empty pool shall report that no message is available, with validity INVALID and length zero. | A, A? | T |
| MP-SMP-008 | The pool status shall report refresh period, maximum message size, direction and validity of the last message read. | A | T |
| MP-SMP-009 | A sampling pool used within a partition should provide an operation to clear it to empty (blackboard behaviour). | A | T |
| MP-SMP-010 | The pool may tell a destination whether the message is new since its previous read. This shall not change MP-SMP-002 or MP-SMP-006. | D | T |

### 3.3 Queuing pools

| ID | Requirement | Source | Verif. |
|---|---|---|---|
| MP-QUE-001 | A queuing pool shall deliver messages to each destination in the order they were accepted. | A | T |
| MP-QUE-002 | Each queuing pool shall have a configured maximum number of messages. | A | I |
| MP-QUE-003 | Receiving shall remove the message for the receiving destination only. | A adapted | T |
| MP-QUE-004 | A queued message shall never be overwritten or discarded to make room for a new one. | A | T |
| MP-QUE-005 | When the queue of a destination is full, the new message shall not be queued for it, and the source shall be informed that the service is not available. | A adapted | T |
| MP-QUE-006 | A destination that missed a message because its queue was full shall be informed of the overflow at its next receive or status request. | A? | T |
| MP-QUE-007 | A full queue of one destination shall not prevent delivery to the other destinations. | D | T |
| MP-QUE-008 | Send and receive shall support a zero time-out (non-blocking). | A | T |
| MP-QUE-009 | A non-zero, finite time-out may be supported for send and receive. On expiry the operation shall report a time-out and leave the queue unchanged. | A | T |
| MP-QUE-010 | Where processes may wait on a pool, the waking order (first-in first-out or process priority) shall be configured per pool. | A | I, T |
| MP-QUE-011 | The pool status shall report the number of queued messages, maximum number, maximum message size, direction and number of waiting processes. | A | T |
| MP-QUE-012 | A destination shall be able to clear its queue. | A | T |

Note: MP-QUE-003, 005 and 007 define multi-destination behaviour that is a project choice (section 5, D-1).

### 3.4 Parameter pool

| ID | Requirement | Source | Verif. |
|---|---|---|---|
| MP-PAR-001 | Each on-board parameter shall have exactly one identifier, unique across the spacecraft. | P 5.4.3.2a | I |
| MP-PAR-002 | Each parameter shall be associated with exactly one minimum sampling interval. | P 5.4.3.2c | I |
| MP-PAR-003 | All parameters accessed by one application process shall have the same minimum sampling interval. | P 5.4.3.2d | I |
| MP-PAR-004 | The set of minimum sampling intervals shall be declared. | P 5.4.3.2b | I |
| MP-PAR-005 | Every parameter accessible to an application process shall be readable for housekeeping collection by that process. | P 6.3.3.1a | T |
| MP-PAR-006 | Parameters shall be readable at the collection interval of each report structure, including at sub-periods for super commutated parameters. | P 6.3.3.2c, 6.3.3.3e, f | T, A |
| MP-PAR-007 | A parameter value shall be readable by identifier. A request for an unknown identifier shall be rejected. | P 6.20.4.1 | T |
| MP-PAR-008 | Where setting is allowed, a parameter value shall be settable by identifier. A request for an unknown identifier shall be rejected. | P 6.20.4.2 | T |
| MP-PAR-009 | For requests with several instructions, valid instructions shall be processed even if others are rejected. | P 6.20.4.1f, 6.20.4.2f | T |
| MP-PAR-010 | Software writes to a parameter from anywhere other than its source shall go through the source or a declared set operation. | S N-5, D | I, A |

### 3.5 Validity and time

| ID | Requirement | Source | Verif. |
|---|---|---|---|
| MP-VAL-001 | All times shall be expressed in the spacecraft time reference. | P 6.9.3a | I |
| MP-VAL-002 | Each message shall carry the time it was written to the pool. This time shall be the basis of the age in MP-SMP-006. | A | T |
| MP-VAL-003 | Data acquired from sensors and systems shall also carry its acquisition time where it differs from the write time. | S N-9, D | T |
| MP-VAL-004 | Times shall be convertible to the absolute time format of the telemetry packet secondary header, together with the spacecraft time reference status where used. | P 7.4.3.1 | T |
| MP-VAL-005 | A parameter may have a validity condition made of a validity parameter, a bit mask and an expected value. The condition is true when the masked value of the validity parameter equals the expected value. | P 6.12.3.3h, i | T |
| MP-VAL-006 | A parameter whose validity condition is false shall be reported to users as invalid. Monitoring shall not evaluate its check. | P 6.12.3.6.3, D | T |
| MP-VAL-007 | A source may mark a message as invalid. A message shall be valid only if the source has not marked it invalid, it meets MP-SMP-006 where applicable, and its validity condition, if any, is true. | S N-9, D | T |
| MP-VAL-008 | No pool operation shall change a message from invalid to valid. | D | T, A |

### 3.6 Telecommand pool

| ID | Requirement | Source | Verif. |
|---|---|---|---|
| MP-TC-001 | The telecommand pool shall behave as a queuing pool (MP-QUE-001 to 004). | D | T |
| MP-TC-002 | Each entry shall keep the request identifier: source identifier, destination identifier, and sequence count or request name. | P 5.4.11.2.1c | T |
| MP-TC-003 | Each entry shall keep the acknowledgement flags for acceptance, start, progress and completion. | P 5.4.11.2.2a | T |
| MP-TC-004 | A telecommand shall never be dropped silently. | P 6.1.3.3f, 6.1.4.3f, D | T |
| MP-TC-005 | A telecommand that cannot be accepted, including because the pool is full, shall be reported to the pool user with a reason, so that a failed routing or acceptance report can be generated. | P 6.1.3.3, 6.1.4.3, D | T |
| MP-TC-006 | The entry shall stay identifiable until execution completes, so that start, progress and completion can be reported. | P 5.4.11.2.3a, 6.1.5 | T |
| MP-TC-007 | The telecommand pool shall support priority levels, with their number declared by configuration. The request with the highest priority shall be delivered first; within a level, delivery shall be first-in first-out. | S N-8, D | T |
| MP-TC-008 | Each priority level shall have its own capacity. Filling one level shall not cause rejection or loss at another level. | D | T |
| MP-TC-009 | The rule that assigns a priority to a request shall be declared by configuration. | D | I |
| MP-TC-010 | The pool shall accept requests released by time-based scheduling in the same way as directly received requests. | P 6.11.4.6, D | T |

Note: neither PUS nor A653 defines on-board telecommand priority levels. PUS mentions telecommand prioritisation on the uplink only (P 7.1.2.3).

### 3.7 Event pool

| ID | Requirement | Source | Verif. |
|---|---|---|---|
| MP-EVT-001 | Each event entry shall contain the event definition identifier and its auxiliary data, if any. | P 6.5.4e | T |
| MP-EVT-002 | Each event definition shall have one severity: informative, low, medium or high. | P 6.5.3b | I |
| MP-EVT-003 | Where report generation can be controlled, each event definition shall have an enabled or disabled status with a declared initial value, and disabled events shall not enter the pool as reports. | P 6.5.4c, 6.5.5.1 | T |
| MP-EVT-004 | Events shall be delivered in order of occurrence. | D | T |
| MP-EVT-005 | When the event pool is full, the pool shall not overwrite queued events, and shall count the events lost per severity. | D | T |
| MP-EVT-006 | Capacity should be reserved so that informative and low severity events cannot prevent storage of medium and high severity events. | D | T, A |
| MP-EVT-007 | Events from several detectors shall enter the pool through one event reporting source. | P 6.5.2, S N-5, D | I |

### 3.8 Packet stores

| ID | Requirement | Source | Verif. |
|---|---|---|---|
| MP-PST-001 | The maximum number of packet stores and the list of pre-defined stores shall be declared. | P 6.15.3.1a, b | I |
| MP-PST-002 | Each packet store shall be declared as circular (oldest packets overwritten when full) or bounded (new packets discarded when full). | P 6.15.3.1f | T |
| MP-PST-003 | Each packet shall be stored with a time tag. The time-stamping method (storage based or packet based) shall be declared. | P 6.15.3.2a, 6.15.3.3.1b | T |
| MP-PST-004 | Each store shall have an enabled or disabled storage status. Packets shall be stored only in enabled stores whose selection criteria they match. | P 6.15.3.3.1 | T |
| MP-PST-005 | Open retrieval shall return packets in time-tag order from a settable start time. Suspending and resuming shall cause no gap or overlap. | P 6.15.3.4.1 | T |
| MP-PST-006 | Where by-time-range retrieval is supported, it shall return in time order the packets tagged between a start and end time, without removing them. | P 6.15.3.5.1, D | T |
| MP-PST-007 | Where prioritised retrieval is supported, the priority policy shall be declared. | P 6.15.3.1m, n | I |
| MP-PST-008 | Each store shall report its storage, open retrieval and by-time-range retrieval status. | P 6.15.3.6c | T |
| MP-PST-009 | Deletion of content up to a specified time should be supported. | P 6.15.3.7.1 | T |
| MP-PST-010 | Where stores can be resized or their type changed, this shall be rejected while storage is enabled or a retrieval is active. | P 6.15.3.9 | T |

### 3.9 Operation outcomes

| ID | Requirement | Source | Verif. |
|---|---|---|---|
| MP-SVC-001 | Every operation shall return an outcome that distinguishes at least: success, no action (nothing to do or no message), not available (for example queue full), invalid parameter, invalid configuration, invalid mode, and timed out. | A | T |
| MP-SVC-002 | A rejected operation shall leave the pool unchanged. | A, D | T |

### 3.10 Performance, resources and safety

| ID | Requirement | Source | Verif. |
|---|---|---|---|
| MP-NFR-001 | All pool memory shall be allocated statically or at initialisation. No memory shall be allocated in normal operation. | D | I |
| MP-NFR-002 | Every non-blocking operation shall have a bounded worst-case execution time, determined on the target processor. | D | A, T |
| MP-NFR-003 | A destination shall not be able to delay the source without bound. | S N-5, D | A, T |
| MP-NFR-004 | Concurrent access, including from several processor cores where used, shall preserve MP-GEN-007 and the ordering requirements. | A, D | A, T |
| MP-NFR-005 | The design shall be simple and use as few pool behaviours as the requirements allow. | S N-5 | I |

### 3.11 Design constraints

These come from the stakeholders, not from the reference standards.

| ID | Constraint | Source | Verif. |
|---|---|---|---|
| MP-CST-001 | The component shall be implemented in C, with a formal specification in Lean. | S N-7 | I |
| MP-CST-002 | Each sampling pool shall be configurable to hold one or two internal copies of its message, with identical observable behaviour. | S N-10 | T, I |

## 4. Verification

Each requirement shall be verified by the method listed with it. Test cases, analyses and proofs, and their traceability to requirements, shall be recorded in separate verification documents.

## 5. Decisions to confirm

| ID | Decision | Proposed here |
|---|---|---|
| D-1 | A653 channels are statically configured; multi-destination behaviour of queuing channels was not confirmed. What happens when one destination is full? | Deliver to the others, inform source and the full destination (MP-QUE-005 to 007). |
| D-2 | Is time and space partitioning (A653) actually used on this OBC? If not, MP-GEN-008 does not apply and only the A653 behaviour model is followed. | Keep, conditional on partitioning. |
| D-3 | Which PUS services and capability sets are selected? PUS requires tailoring per mission. | ST[01], [03], [05], [20], with [12] and [15] as needed. |
| D-4 | Number of telecommand priority levels, assignment rule, and protection against starvation. | Configurable; starvation policy not yet specified. |
| D-5 | Capacities, refresh periods, sampling intervals and execution time limits. | To be set per mission. |
| D-6 | Must packet stores survive a processor reset? | Not specified. |

## Annex A: Stakeholder needs

| ID | Need | Covered by |
|---|---|---|
| N-1 | Memory pools with publish/subscribe for OBC software. | Sections 3.1 to 3.3 |
| N-2 | Separate telemetry and telecommand pools. | MP-GEN-009 |
| N-3 | Separate pools for different sensors and systems. | MP-GEN-009 |
| N-4 | Separate pools for different actuators. | MP-GEN-009 |
| N-5 | Simple structure, mostly one publisher and many subscribers. | MP-GEN-004, MP-NFR-003, MP-NFR-005 |
| N-6 | Review of related work. | Section 1.3 |
| N-7 | Lean and C. | MP-CST-001 |
| N-8 | Telecommand priority. | MP-TC-007 to 009 |
| N-9 | Data validity and timestamps. | Section 3.5 |
| N-10 | Single or two-slot state pools. | MP-CST-002 |

## Annex B: Changes from version 0.1

| Version 0.1 | Finding | Version 0.2 |
|---|---|---|
| Full stream pool overwrites the oldest item. | Conflicts with A653 queuing behaviour. Matches only the PUS circular packet store. | No overwrite in queuing pools; overwrite only in circular packet stores. |
| Telecommand levels overwrite the oldest item. | A telecommand could vanish without an ST[01] report. | Reject and report (MP-TC-004, 005). |
| Three-valued validity (valid, stale, invalid) with a caller-supplied age limit. | A653 uses VALID or INVALID from a configured refresh period. PUS uses a validity condition. | Refresh period, validity condition and source invalid mark. |
| Four fixed priority levels. | In neither standard. | Project requirement with configurable number of levels. |
| "New value only" poll. | Not an A653 behaviour. | Optional (MP-SMP-010). |
| Fixed message size. | A653 services pass a length up to a configured maximum. | MP-GEN-006. |
| No parameter identifiers or sampling intervals. | Required by PUS. | Section 3.4. |
| No telecommand request identifier or acknowledgement flags. | Required by PUS. | MP-TC-002, 003. |
| No event severity or report control. | Required by PUS ST[05]. | Section 3.7. |
| No bounded stores, time-tag retrieval or storage control. | Part of PUS ST[15]. | Section 3.8. |
| Requirements named C11 atomics, sequence-lock retries, slot indexing, function status codes, Lean theorems and test names. | Implementation detail. | Removed. |
