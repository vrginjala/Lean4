# Memory Pools - Software Requirements Specification (Single Partition)

| Item | Value |
|---|---|
| Document | MP-SRS-002 |
| Version | 0.2 (draft) |
| Date | 2026-12-26 |
| Component | On-board memory pools (publish/subscribe data exchange) for satellite On-Board Computer (OBC) software |
| Derived from | MP-SRS-001 version 0.2 |

## 1. Introduction

### 1.1 Purpose

This document specifies what the memory pools of the OBC software shall do when all of that software runs in one partition on one processor core. It is independent of any programming language, design or existing implementation, except for the stakeholder constraints in section 3.11.

It is complete on its own. MP-SRS-001 covers the case with several partitions.

### 1.2 Scope

The memory pools hold and distribute:

- sensor and system data,
- actuator data,
- on-board parameters for housekeeping and monitoring,
- event reports,
- stored telemetry packets,
- telecommands awaiting execution.

The pools support the services of ECSS-E-ST-70-41C (PUS). They do not implement PUS message encoding, or the logic of the PUS services (for example time-based scheduling, parameter monitoring or report generation).

Communication with software in another partition or on another computer is out of scope.

### 1.3 Assumptions

| ID | Assumption or consequence |
|---|---|
| AS-1 | All sources and destinations are processes of the same partition and can address the same memory. |
| AS-2 | The applicable ARINC 653 mechanisms are those for communication within a partition: the blackboard and the buffer. Sampling ports, queuing ports and channels are not used. |
| AS-3 | There is no memory protection between a pool and the processes that use it. A faulty process can corrupt any pool. Partitioning therefore gives no fault containment here (see MPS-GEN-010, MPS-GEN-011). This is accepted (decision D-2). |
| AS-4 | The partition runs on one processor core. Two pool operations never execute at the same instant, but one process can preempt another, so a read can interrupt an unfinished write (see MPS-NFR-006). |
| AS-5 | A partition is not a PUS application process. An on-board computer can host one or more PUS application processes (PUS clause 4), so the partition may contain several. |
| AS-6 | No pool operation waits for data, for free space or for another process. A process that finds no data tries again later, for example in its next cycle. |

### 1.4 References

| Ref | Document | How it was checked |
|---|---|---|
| [PUS] | ECSS-E-ST-70-41C, Telemetry and telecommand packet utilization, 15 April 2016 | Official text from ecss.nl. Clause numbers are cited. |
| [A653] | ARINC Specification 653, Part 1, Required Services | **Official text not available.** Checked against public secondary sources only (R1 and R2). |
| R1 | POK open-source ARINC 653 kernel (APEX blackboard and buffer interface and code), github.com/pok-kernel/pok | |
| R2 | Zhao et al., Event-based formalization of ARINC 653, arXiv:1508.06479 | |

### 1.5 Source tags

Each requirement carries its origin.

| Tag | Meaning |
|---|---|
| P x.y | PUS clause x.y. |
| A | ARINC 653 behaviour confirmed in R1 or R2. |
| S N-n | Stakeholder need (Annex A). |
| D | Derived or project-specific. Not required by either standard. |

A tag followed by "adapted" means the standard concept is extended, typically to several subscribers.

### 1.6 Definitions

| Term | Meaning |
|---|---|
| Pool | A statically configured store of data with one defined exchange behaviour. |
| Process | A schedulable unit of execution (task) inside the partition. Not a PUS application process. |
| Source | The single process that produces a pool's data. |
| Destination | A process that consumes a pool's data. |
| Message | An indivisible unit of data written to or read from a pool. |
| Sampling pool | Holds the latest message only. A new message replaces the previous one (A653 blackboard). |
| Queuing pool | Holds messages in first-in first-out order until each destination receives them (A653 buffer, extended to several destinations). |
| Parameter pool | A set of identified on-board parameters (PUS on-board parameter). |
| Packet store | Time-tagged storage of telemetry packets for later retrieval (PUS ST[15]). |
| Refresh period | Maximum age at which a sampled message is still valid. |
| Partition | The single execution environment that contains all of the OBC software considered here. |

### 1.7 Conventions

"Shall" is mandatory, "should" is recommended, "may" is optional. Verification methods: **T** test, **A** analysis, **I** inspection.

Requirements use the prefix MPS. A requirement with the same number as one in MP-SRS-001 covers the same topic. Numbers of removed requirements are not reused. Annex B lists the differences.

## 2. Overview

| Pool type | Standard concept | Typical use |
|---|---|---|
| Sampling pool | A653 blackboard | Sensor data, actuator set-points |
| Queuing pool | A653 buffer | Commands and data that must not be overwritten |
| Parameter pool | PUS on-board parameters, used by ST[03], ST[12], ST[20] | Housekeeping, monitoring |
| Telecommand pool | Queuing behaviour with PUS ST[01] verification | Requests awaiting execution |
| Event pool | PUS ST[05] event reports | Events and anomalies |
| Packet store | PUS ST[15] | Telemetry storage and downlink |

```mermaid
flowchart LR
    subgraph PART[Single partition]
        SRC[Sensor, control and application processes] --> SP[Sampling pools]
        SRC --> PP[Parameter pool]
        SRC --> EP[Event pool]
        TCIN[Telecommand reception] --> TP[Telecommand pool]
        SP --> APP[Control, FDIR, actuator processes]
        PP --> HK[Housekeeping, monitoring, parameter management]
        EP --> TMG[Telemetry generation]
        HK --> TMG
        TP --> EXE[Request execution]
        TMG --> PS[Packet stores]
    end
    PS --> DL[Downlink]
```

## 3. Requirements

### 3.1 General and configuration

| ID | Requirement | Source | Verif. |
|---|---|---|---|
| MPS-GEN-001 | All pools, their types, sources, destinations and capacities shall be defined by static configuration. | D | I |
| MPS-GEN-002 | Each pool shall be created during partition initialisation. No pool shall be created, deleted or resized in normal operation, except packet stores as allowed by MPS-PST-010. | A | I, T |
| MPS-GEN-003 | Each pool shall have a unique name or identifier. | A | I |
| MPS-GEN-004 | Each pool shall have exactly one source and one or more destinations. | S N-5, A adapted | I |
| MPS-GEN-005 | Only the declared source shall write to a pool or clear a sampling pool, and only declared destinations shall receive from a queuing pool. | S N-5, D | I |
| MPS-GEN-006 | Each pool shall have a declared maximum message size. A message may be shorter. A longer or empty message shall be rejected. | A | T |
| MPS-GEN-007 | A message shall be written and read as an indivisible unit. No destination shall receive parts of different messages. | D | T, A |
| MPS-GEN-009 | Telemetry, telecommand, sensor and actuator data shall be held in separate pools. Data of different sensor systems and of different actuators shall be separable into different pools. | S N-2, N-3, N-4 | I |
| MPS-GEN-010 | No pool operation, whatever its arguments, shall modify the memory of another pool. Processes shall access pool memory only through pool operations. | D | T, A, I |
| MPS-GEN-011 | After a start or restart of the partition, every pool shall be empty and usable before its first use, except packet stores where decision D-6 requires their content to be kept. | A, D | T |
| MPS-GEN-012 | No pool operation shall wait for data, for free space or for another process. An operation that cannot be completed shall return immediately with the outcome that applies. | S N-13 | T, I |

Note: MPS-GEN-005 and MPS-GEN-010 rely on inspection of the software, because nothing in a single partition enforces them at run time (AS-3).

### 3.2 Sampling pools

| ID | Requirement | Source | Verif. |
|---|---|---|---|
| MPS-SMP-001 | A sampling pool shall hold at most one current message, and each new message shall replace it. | A | T |
| MPS-SMP-002 | Reading shall not consume or modify the message. | A | T |
| MPS-SMP-003 | All destinations shall be able to read the current message independently. | A | T |
| MPS-SMP-004 | Each sampling pool shall have a configured refresh period greater than zero. | D | I |
| MPS-SMP-005 | A read shall return the message, its length and its validity. | A, D | T |
| MPS-SMP-006 | The validity shall be VALID when the age of the message is less than or equal to the refresh period, and INVALID otherwise, subject to MPS-VAL-007. | D | T |
| MPS-SMP-007 | A read of an empty pool shall report that no message is available, with validity INVALID and length zero. | A, D | T |
| MPS-SMP-008 | The pool status shall report whether the pool is empty or occupied, the maximum message size and the refresh period. | A, D | T |
| MPS-SMP-009 | A sampling pool should provide an operation to clear it to empty. | A | T |
| MPS-SMP-010 | The pool may tell a destination whether the message is new since its previous read. This shall not change MPS-SMP-002 or MPS-SMP-006. | D | T |

Note: an A653 blackboard has no refresh period or validity. MPS-SMP-004 to 006 add the behaviour of the A653 sampling port, because destinations need to detect old data (N-9).

### 3.3 Queuing pools

| ID | Requirement | Source | Verif. |
|---|---|---|---|
| MPS-QUE-001 | A queuing pool shall deliver messages to each destination in the order they were accepted. | A | T |
| MPS-QUE-002 | Each queuing pool shall have a configured maximum number of messages. | A | I |
| MPS-QUE-003 | Receiving shall remove the message for the receiving destination only. | A adapted | T |
| MPS-QUE-004 | A queued message shall never be overwritten or discarded to make room for a new one. | A | T |
| MPS-QUE-005 | When the queue of a destination is full, the new message shall not be queued for it, and the source shall be informed that the service is not available. | A adapted | T |
| MPS-QUE-006 | A destination that missed a message because its queue was full shall be informed of the overflow at its next receive or status request. | D | T |
| MPS-QUE-007 | A full queue of one destination shall not prevent delivery to the other destinations. | D | T |
| MPS-QUE-008 | A send to a full queue and a receive from an empty queue shall return immediately with the outcome "not available" (A653 zero time-out). | A, S N-13 | T |
| MPS-QUE-011 | The pool status shall report the number of queued messages for each destination, the maximum number and the maximum message size. | A adapted | T |
| MPS-QUE-012 | A destination should be able to clear its own queue. | D | T |

Note: an A653 buffer gives each message to one receiver only. Delivery to several destinations (MPS-QUE-003, 005, 006 and 007) is a project choice (section 5, D-1).

### 3.4 Parameter pool

| ID | Requirement | Source | Verif. |
|---|---|---|---|
| MPS-PAR-001 | Each on-board parameter shall have exactly one identifier, unique across the spacecraft. | P 5.4.3.2a | I |
| MPS-PAR-002 | Each parameter shall be associated with exactly one minimum sampling interval. | P 5.4.3.2c | I |
| MPS-PAR-003 | All parameters accessed by one application process shall have the same minimum sampling interval. | P 5.4.3.2d | I |
| MPS-PAR-004 | The set of minimum sampling intervals shall be declared. | P 5.4.3.2b | I |
| MPS-PAR-005 | Every parameter accessible to an application process shall be readable for housekeeping collection by that process. | P 6.3.3.1a | T |
| MPS-PAR-006 | Parameters shall be readable at the collection interval of each report structure, including at sub-periods for super commutated parameters. | P 6.3.3.2c, 6.3.3.3e, f | T, A |
| MPS-PAR-007 | A parameter value shall be readable by identifier. A request for an unknown identifier shall be rejected. | P 6.20.4.1 | T |
| MPS-PAR-008 | Where setting is allowed, a parameter value shall be settable by identifier. A request for an unknown identifier shall be rejected. | P 6.20.4.2 | T |
| MPS-PAR-009 | For requests with several instructions, valid instructions shall be processed even if others are rejected. | P 6.20.4.1f, 6.20.4.2f | T |
| MPS-PAR-010 | Software writes to a parameter from anywhere other than its source shall go through the source or a declared set operation. | S N-5, D | I, A |

### 3.5 Validity and time

| ID | Requirement | Source | Verif. |
|---|---|---|---|
| MPS-VAL-001 | All times shall be expressed in the spacecraft time reference. | P 6.9.3a | I |
| MPS-VAL-002 | Each message shall carry the time it was written to the pool. This time shall be the basis of the age in MPS-SMP-006. | D | T |
| MPS-VAL-003 | Data acquired from sensors and systems shall also carry its acquisition time where it differs from the write time. | S N-9, D | T |
| MPS-VAL-004 | Times shall be convertible to the absolute time format of the telemetry packet secondary header, together with the spacecraft time reference status where used. | P 7.4.3.1 | T |
| MPS-VAL-005 | A parameter may have a validity condition made of a validity parameter, a bit mask and an expected value. The condition is true when the masked value of the validity parameter equals the expected value. | P 6.12.3.3h, i | T |
| MPS-VAL-006 | A parameter whose validity condition is false shall be reported to users as invalid. Monitoring shall not evaluate its check. | P 6.12.3.6.3, D | T |
| MPS-VAL-007 | A source may mark a message as invalid. A message shall be valid only if the source has not marked it invalid, it meets MPS-SMP-006 where applicable, and its validity condition, if any, is true. | S N-9, D | T |
| MPS-VAL-008 | No pool operation shall change a message from invalid to valid. | D | T, A |

### 3.6 Telecommand pool

| ID | Requirement | Source | Verif. |
|---|---|---|---|
| MPS-TC-001 | The telecommand pool shall behave as a queuing pool (MPS-QUE-001 to 004). | D | T |
| MPS-TC-002 | Each entry shall keep the request identifier: source identifier, destination identifier, and sequence count or request name. | P 5.4.11.2.1c | T |
| MPS-TC-003 | Each entry shall keep the acknowledgement flags for acceptance, start, progress and completion. | P 5.4.11.2.2a | T |
| MPS-TC-004 | A telecommand shall never be dropped silently. | P 6.1.3.3f, 6.1.4.3f, D | T |
| MPS-TC-005 | A telecommand that cannot be accepted, including because the pool is full, shall be reported to the pool user with a reason, so that a failed routing or acceptance report can be generated. | P 6.1.3.3, 6.1.4.3, D | T |
| MPS-TC-006 | The entry shall stay identifiable until execution completes, so that start, progress and completion can be reported. | P 5.4.11.2.3a, 6.1.5 | T |
| MPS-TC-007 | The telecommand pool shall support priority levels, with their number declared by configuration. The request with the highest priority shall be delivered first; within a level, delivery shall be first-in first-out. | S N-8, D | T |
| MPS-TC-008 | Each priority level shall have its own capacity. Filling one level shall not cause rejection or loss at another level. | D | T |
| MPS-TC-009 | The rule that assigns a priority to a request shall be declared by configuration. | D | I |
| MPS-TC-010 | The pool shall accept requests released by time-based scheduling in the same way as directly received requests. | P 6.11.4.6, D | T |

Note: neither PUS nor A653 defines on-board telecommand priority levels. PUS mentions telecommand prioritisation on the uplink only (P 7.1.2.3).

### 3.7 Event pool

| ID | Requirement | Source | Verif. |
|---|---|---|---|
| MPS-EVT-001 | Each event entry shall contain the event definition identifier and its auxiliary data, if any. | P 6.5.4e | T |
| MPS-EVT-002 | Each event definition shall have one severity: informative, low, medium or high. | P 6.5.3b | I |
| MPS-EVT-003 | Where report generation can be controlled, each event definition shall have an enabled or disabled status with a declared initial value, and disabled events shall not enter the pool as reports. | P 6.5.4c, 6.5.5.1 | T |
| MPS-EVT-004 | Events shall be delivered in order of occurrence. | D | T |
| MPS-EVT-005 | When the event pool is full, the pool shall not overwrite queued events, and shall count the events lost per severity. | D | T |
| MPS-EVT-006 | Capacity should be reserved so that informative and low severity events cannot prevent storage of medium and high severity events. | D | T, A |
| MPS-EVT-007 | Events from several detectors shall enter the pool through one event reporting source. | P 6.5.2, S N-5, D | I |

### 3.8 Packet stores

| ID | Requirement | Source | Verif. |
|---|---|---|---|
| MPS-PST-001 | The maximum number of packet stores and the list of pre-defined stores shall be declared. | P 6.15.3.1a, b | I |
| MPS-PST-002 | Each packet store shall be declared as circular (oldest packets overwritten when full) or bounded (new packets discarded when full). | P 6.15.3.1f | T |
| MPS-PST-003 | Each packet shall be stored with a time tag. The time-stamping method (storage based or packet based) shall be declared. | P 6.15.3.2a, 6.15.3.3.1b | T |
| MPS-PST-004 | Each store shall have an enabled or disabled storage status. Packets shall be stored only in enabled stores whose selection criteria they match. | P 6.15.3.3.1 | T |
| MPS-PST-005 | Open retrieval shall return packets in time-tag order from a settable start time. Suspending and resuming shall cause no gap or overlap. | P 6.15.3.4.1 | T |
| MPS-PST-006 | Where by-time-range retrieval is supported, it shall return in time order the packets tagged between a start and end time, without removing them. | P 6.15.3.5.1, D | T |
| MPS-PST-007 | Where prioritised retrieval is supported, the priority policy shall be declared. | P 6.15.3.1m, n | I |
| MPS-PST-008 | Each store shall report its storage, open retrieval and by-time-range retrieval status. | P 6.15.3.6c | T |
| MPS-PST-009 | Deletion of content up to a specified time should be supported. | P 6.15.3.7.1 | T |
| MPS-PST-010 | Where stores can be resized or their type changed, this shall be rejected while storage is enabled or a retrieval is active. | P 6.15.3.9 | T |

### 3.9 Operation outcomes

| ID | Requirement | Source | Verif. |
|---|---|---|---|
| MPS-SVC-001 | Every operation shall return an outcome that distinguishes at least: success, no action (nothing to do), not available (for example pool empty or queue full), invalid parameter, invalid configuration, and invalid mode. | A | T |
| MPS-SVC-002 | A rejected operation shall leave the pool unchanged. | D | T |

### 3.10 Performance, resources and safety

| ID | Requirement | Source | Verif. |
|---|---|---|---|
| MPS-NFR-001 | All pool memory shall be allocated statically or at initialisation. No memory shall be allocated in normal operation. | D | I |
| MPS-NFR-002 | Every pool operation shall have a bounded worst-case execution time, determined on the target processor. | D | A, T |
| MPS-NFR-003 | A destination shall not be able to delay the source without bound. | S N-5, D | A, T |
| MPS-NFR-004 | Preemption of one process by another at any point of a pool operation shall preserve MPS-GEN-007 and the ordering requirements. | S N-12, D | A, T |
| MPS-NFR-005 | The design shall be simple and use as few pool behaviours as the requirements allow. | S N-5 | I |
| MPS-NFR-006 | A read that preempts an unfinished write to the same pool shall complete in bounded time without waiting for the source. It shall return either one complete message or the outcome "not available". | D | T, A |

### 3.11 Design constraints

These come from the stakeholders, not from the reference standards.

| ID | Constraint | Source | Verif. |
|---|---|---|---|
| MPS-CST-001 | The component shall be implemented in C, with a formal specification in Lean. | S N-7 | I |
| MPS-CST-002 | Each sampling pool shall be configurable to hold one or two internal copies of its message. Observable behaviour shall be identical, except that a pool with one copy may return "not available" more often under MPS-NFR-006. | S N-10 | T, I |

## 4. Verification

Each requirement shall be verified by the method listed with it. Test cases, analyses and proofs, and their traceability to requirements, shall be recorded in separate verification documents.

## 5. Decisions

### 5.1 Decisions taken

| ID | Question | Decision |
|---|---|---|
| D-2 | Is it acceptable that a faulty process can corrupt any pool (AS-3)? | Yes. MPS-GEN-005 and MPS-GEN-010 are checked by inspection. No integrity checks are required. |
| D-7 | Do the processes run on one processor core or several? | One core only. |
| D-8 | Are operations that wait for data or space needed? | No. No pool operation waits. |

### 5.2 Decisions to confirm

| ID | Decision | Proposed here |
|---|---|---|
| D-1 | An A653 buffer delivers each message to one receiver. What happens with several destinations when one of them is full? | Deliver to the others, inform the source and the full destination (MPS-QUE-005 to 007). |
| D-3 | Which PUS services and capability sets are selected? PUS requires tailoring per mission. | ST[01], [03], [05], [20], with [12] and [15] as needed. |
| D-4 | Number of telecommand priority levels, assignment rule, and protection against starvation. | Configurable; starvation policy not yet specified. |
| D-5 | Capacities, refresh periods, sampling intervals and execution time limits. | To be set per mission. |
| D-6 | Must packet stores survive a partition restart or processor reset? | Not specified. |

## Annex A: Stakeholder needs

| ID | Need | Covered by |
|---|---|---|
| N-1 | Memory pools with publish/subscribe for OBC software. | Sections 3.1 to 3.3 |
| N-2 | Separate telemetry and telecommand pools. | MPS-GEN-009 |
| N-3 | Separate pools for different sensors and systems. | MPS-GEN-009 |
| N-4 | Separate pools for different actuators. | MPS-GEN-009 |
| N-5 | Simple structure, mostly one publisher and many subscribers. | MPS-GEN-004, MPS-GEN-005, MPS-NFR-003, MPS-NFR-005 |
| N-6 | Review of related work. | Section 1.4 |
| N-7 | Lean and C. | MPS-CST-001 |
| N-8 | Telecommand priority. | MPS-TC-007 to 009 |
| N-9 | Data validity and timestamps. | MPS-SMP-004 to 006, section 3.5 |
| N-10 | Single or two-slot state pools. | MPS-CST-002 |
| N-11 | All OBC software runs in a single partition. | Section 1.3 |
| N-12 | One processor core only. | AS-4, MPS-NFR-004, MPS-NFR-006 |
| N-13 | Pool operations do not wait for data. | AS-6, MPS-GEN-012, MPS-QUE-008 |

## Annex B: Differences from MP-SRS-001 version 0.2

Requirements not listed here have the same content in both documents, apart from the ID prefix.

| Requirement | Change | Reason |
|---|---|---|
| GEN-001, SVC-002 | Source tag only. | Restated as project requirements. |
| GEN-002 | "Initialisation" is now "partition initialisation". | Wording. |
| GEN-005 | Declared direction and run-time rejection replaced by a rule on which process may write, clear or receive. | Blackboards and buffers have no direction. |
| GEN-007 | Source tag only. | Restated as a project requirement. |
| GEN-008 | Removed. | It covered data exchange between partitions. |
| GEN-010 | Limited to what pool operations can guarantee, and direct memory access forbidden. | No memory protection inside a partition. |
| GEN-011 | New. | A partition restart now affects every pool. |
| GEN-012 | New. | No operation waits (D-8). |
| SMP-003, 004, 006, VAL-002 | Source tags; SMP-006 now refers to VAL-007. | Blackboards allow many readers, but have no refresh period or validity. |
| SMP-005, 007 | Source tags only. | Blackboard behaviour. |
| SMP-008 | Direction and last validity removed; empty or occupied added. | Blackboard status. |
| SMP-009 | Applies to every sampling pool. | All are now blackboards. |
| QUE-006 | Source tag. | Buffers have no overflow indication. |
| QUE-008 | Zero time-out is now the only behaviour. | No operation waits (D-8). |
| QUE-009, QUE-010 | Removed. | They covered time-outs and the waking order of waiting processes (D-8). |
| QUE-011 | Direction and number of waiting processes removed; count given per destination. | Buffer status, and no operation waits (D-8). |
| QUE-012 | "Shall" is now "should". | R1 has no operation to clear a buffer. |
| SVC-001 | "Timed out" removed. An empty pool is reported as "not available", not "no action". | No operation waits (D-8); blackboard and buffer behaviour in R1. |
| NFR-002 | Applies to every operation. | All operations are now non-blocking. |
| NFR-004 | Covers preemption only, not several cores. | One core only (D-7). |
| NFR-006 | New. | A read can preempt a write inside one partition. |
| CST-002 | Exception added for a pool with one copy. | Consequence of NFR-006. |

## Annex C: Changes from version 0.1

| Change | Reason |
|---|---|
| Decisions D-2, D-7 and D-8 recorded as taken. | Stakeholder answers. |
| MPS-SMP-011, MPS-QUE-009 and MPS-QUE-010 removed. MPS-GEN-012 added. MPS-SMP-007, MPS-QUE-008, MPS-QUE-011, MPS-SVC-001, MPS-NFR-002 and MPS-NFR-006 simplified. | No operation waits (D-8). |
| MPS-NFR-004 limited to preemption. | One core only (D-7). |
