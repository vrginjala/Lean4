# MemoryPools

Publish/subscribe memory pools for a satellite OBC. Lean 4 model with proofs, plus a C11 implementation.

- `MemoryPools/` Lean model: `StatePool` (latest value), `StreamPool` (ring buffer), `PriorityStream` (TC), validity and timestamps in `Types.lean`. Build with `lake build`.
- `c/` C implementation (`include/mempool.h`, `src/mempool.c`). `make -C c test` or `make -C c tsan`.
