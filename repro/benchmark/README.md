# Exact distance near capacity

Run from this directory with CPython 3.10 or later and assertions enabled. The script locates the solver in a sibling `solver/` or `repro/solver/` directory. For a separate checkout, append `--solver /path/to/repro/solver` before redirecting the output.

```sh
PYTHONHASHSEED=0 python3 -B benchmark.py > repeat.csv
```

The script writes one CSV row per query. The structural columns and target encoding should match `benchmark.csv`. Timings and memory use depend on the machine, interpreter and load. All code uses the Python standard library.

## Endpoint selection

Fix the global height cap at 10 and the deficit δ in {3, 7, 11, 13, 15}. Set j = floor(log₂ δ) + 2 and s = 2ʲ − δ. On s leaves take the lexicographically first admissible preorder string at cap j, with 0 for a leaf and 1 for a branch. At each node with m leaves and remaining height k, allocate max(1, m − 2^(k−1)) leaves to its left child. This puts as many leaves as possible in the right subtree.

Run breadth-first search on nested ordered pairs, listing the rotations at each node before descending left and then right. At a node try the turn involving its left child first. Choose the last discovered state as target. The column `target_preorder` gives the local target as hexadecimal bytes (00 for a leaf and 01 for a branch). The search on byte strings checks that its early stop reaches the same distance and stores the same number of distinct states as the complete search on pairs.

At each successive level k from j through 9, make each current tree the left child of a new root and attach the same perfect tree of height k on the right. The resulting trees have 1024 − δ leaves. Every added split is fixed because δ < 2^(j−1). Exactly one residual block remains. The script checks its dimensions and verifies a shortest path by replaying all rotations. The first row is the article's 1,022-vertex example.

## Measurements

Record seven wall times with `time.perf_counter_ns` for single calls to `exact.solve(a, b, 10)` after warm-up. Each call computes distance only, including reduction and a fresh dictionary search without a row cache. Garbage collection runs before each measurement. Inputs, reference searches and path checks are outside the measured interval. The CSV reports individual times and the median in milliseconds. A separate call supplies `peak_bytes` via `tracemalloc`, measuring the peak of newly traced Python allocations and excluding pre-existing data. Process resident memory can be larger.

The recorded run used CPython 3.12.16 on Linux x86-64 in a virtual machine reporting an Intel Xeon Platinum 8573C processor. The target selection deliberately visits the entire residual component, so these five measurements characterize those components only. Other splits, sources and targets at the same deficit can have different search costs.
