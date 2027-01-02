# Weighted fan selection microbenchmark

Given two triangulations of one convex cell, nonnegative integer exit weights and an integer cap, choose a feasible fan minimizing (number of flips through that fan, height of the fan, vertex label). The endpoints have a level to spare. A negative answer rules out this class of routes only. The timings cover the selection call on in-memory inputs. They exclude route construction, verification, mesh processing and I/O.

Run `python3 bench.py` to reconstruct inputs, check the stored choices against the prefix/suffix scan and verify the summary. Run `python3 bench.py --write` in a copy to generate new timing files. Keep assertions enabled. The benchmark uses only the Python standard library, `fan.py` and `band.py`.

## Workload

Each cell has n exits and n+1 vertices. The seven sizes double from 16 to 1024. Each size and family uses seeds 721 through 725. The two endpoint trees are generated successively by the same seeded generator. For the balanced family each split lies in the middle third, sampled uniformly among allowed integer splits. The uniform family uses Rémy growth. The fan family chooses pivots in opposite outer thirds, from n/8 to floor(n/3) positions from the nearer end. Zigzags alternate left and right boundary cuts in opposite phases. Zigzag geometry is fixed for each size. Only its weights vary by seed.

Exit weights are sampled uniformly from 0 through 7. The endpoint cap H is one more than the larger weighted endpoint height. For balanced and uniform trees we also test a relaxed cap max(H, 3n/4+7) and a tight cap max(H, n/2+4). These three rules share endpoints and weights, and can coincide. Thus 140 input pairs yield 280 queries. In the stored workload 114 queries admit no fan, 143 admit some but not all pivots, and 23 admit all pivots.

## Methods

- `full` recomputes the explicit weighted height for every pivot in quadratic time.
- `sorted` excludes pivots whose unweighted height exceeds the cap, sorts the remainder by flip count and label, and stops after the shortest feasible length class. It first inspects the two exits adjacent to the pivot, then stops a height calculation as soon as it cannot improve the incumbent. Labels break ties because they are examined in increasing order.
- `scan` rejects 2h < n immediately, then computes all heights with one suffix and one prefix pass.
- `sorted_raw` and `scan_raw` omit the unweighted filters. The former retains early stopping during height evaluation and after the winning length class.
- `band` identifies the exact feasible interval for the inner pivots and tests the two base endpoints separately. It determines the shortest length by maximizing the total number of incident diagonals in the two inputs. It evaluates heights only for tied winners, switching to a shared prefix/suffix scan if necessary.

Number exits from 1 through n, and let h be the cap. On the left of an inner pivot k the scores are i + 1 + w[i] for i < k and k + w[k] at k. If j is the first index with j + w[j] at least h, the greatest permitted k is j for equality and j−1 for strict excess, clipped at n−1. If no such index exists the upper limit is n−1. All earlier scores remain feasible on moving one position beyond them because the inputs are integers. Reflecting the weights gives the lower limit. For W equal to the largest weight, terms more than W positions away from the adjacent exits cannot improve their unweighted lower bound. The implementation evaluates local windows only when their summed size is at most n, otherwise using the shared scan. The number of array operations and dictionary accesses is linear.

## Measurement

The reference run used CPython 3.12.16 on Linux x86-64 with an Intel Xeon Platinum 8573C processor. For each query the six answers are checked for exact agreement during warm-up. The order is shuffled for each of five trials with a separate generator seeded at 3901. A warm-up call sets a batch length targeting 0.4 ms, bounded by 1 and 16384 calls. `bench-raw.csv` records 8400 batches, including their order, call counts and elapsed wall-clock nanoseconds. Infeasible answers use −1 in all three output fields.

The summary first takes the median elapsed time per call across trials for each method and seed, then the median across seeds. Speed ratios are medians of per-seed ratios. A ratio above one favors the denominator. The feasible column counts successful seeds out of five. A machine under shared load can produce noisy timings. Small inputs, immediate cap rejections and near ties warrant particular caution. Results apply only to the specified synthetic inputs and selector implementations. In particular, the sorted method can win on small cells, and a large gain against full enumeration need not survive the stronger comparison.
