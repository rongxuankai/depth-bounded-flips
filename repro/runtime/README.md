# Replaying protected updates in C++17

The benchmark asks how much work a client performs **after** it receives an update plan. One client publishes the patch after each flip. A second constructs the target in another buffer and exposes only the endpoints. The latter is a useful option when the application can hide intermediate states.

## Reproduction

Run from this directory with Python 3 and GNU C++. The reference machine ran CPython 3.12.16, GCC 14.2.0 and Linux x86-64 on a shared Intel Xeon Platinum 8573C. All inputs are in the accompanying supplement. The Python driver compiles the C++ source in a temporary directory with `-std=c++17 -O3 -Wall -Wextra -Werror`. Keep assertions enabled.

~~~sh
python3 -B runtime.py --summary
python3 -B runtime.py
~~~

The first command recomputes both summaries from trials.csv. The second also builds the executable, regenerates the input stream from the saved paths, replays all states, repeats the timings and checks the reproducible structural results. It prints the summary of the stored measurements. Use the --write flag in a working copy to replace all three CSV files with a new run. Timing values will vary.

## Update and query model

All 200 pairs from the two synthetic groups enter once per policy. These are the 160 original pairs at stretch 1 and the 40 additional pairs with different interface layouts. The four separate stress tests do not enter this comparison. The driver reads the input triangulations, the fixed exterior visit counts and the original guarded traces from the traversal experiment. It reads the two new traces and their budget parameters from the engineering experiment. The policies are listed below.

- guarded uses the original shortened plan and a uniform limit on the visits inside the patch.
- common_joint keeps every common diagonal and limits both the patch peak and the whole-query peak.
- common_individual keeps every common diagonal and limits the increase separately for every exit.
- swap builds the target in a second buffer and switches the active buffer. No intermediate state is exposed.

For a strictly convex patch with vertices 0 through n, index each triangle with vertices a < p < b by its split p. Its two children represent [a,p] and [p,b]. A query to the known exit [i,i+1] descends left when i < p and right otherwise. It terminates at that exit. This gives the exact count of visited triangles under the geometric assumptions of the main experiment. Every split appears once. A flip is a rotation of two neighboring split records. Before timing, the program checks each recorded geometric depth at every state in both directions, checks the update of both budget data structures and checks the endpoint obtained by rebuilding the target.

For a flip replacing [a,c] by [b,d] with a < b < c < d, the depth decreases by one on [a,b) and increases by one on [c,d). The reverse flip exchanges these intervals. All commands have already been checked for geometric legality and locked edges in the original replay.

## Timing and payload

The program randomizes the order of the 600 pair-policy records with seed 4239. It warms each update mode with five round trips. Seven repetitions per record shuffle the update modes with seed 63521. All storage is preallocated and both endpoint depth vectors are available. An update batch replays forward and reverse paths alternately so that the same initial index is available for the next round. Elapsed time per update is the batch duration divided by twice the number of round trips. Plain, direct and tree use max(16, floor(3000 / max(n,m))) round trips, where m is the number of flips. Shadow uses max(32, floor(10000/n)). Each round trip comprises two complete updates. The same endpoint pair is used in all comparisons.

|Update mode|Operations included|Mutable array payload|
|---|---|---:|
|plain|Apply the entire certified flip list|12n bytes|
|direct|Initialize one remaining allowance per exit, check the increasing interval, update both intervals and apply the flips|16n bytes|
|tree|Initialize a segment tree, apply two lazy range additions per flip, check the maximum and apply the flips|44n bytes|
|shadow|Construct the target index from its supplied preorder in the second buffer, then exchange the two vector handles|24n bytes|

The payload counts three 32-bit integers per node including a sentinel, plus the guard arrays or the second index. It excludes inputs, plans, oracle vectors, geometry, recursion stack, allocator overhead and vector headers. The stored flip list can itself be larger than the second index. These numbers describe array layouts and do not estimate peak process memory. The timed kernel excludes path generation, computing endpoint preorder and depths, memory allocation, input parsing, geometric validation, synchronization, rendering and surface interpolation. A compiler barrier preserves each completed update.

The probe experiment is separate from the update batches. Each policy has 65 observation slots numbered k = 0 through 64. A client applying a list of m flips exposes the state after floor(km/64) flips. The shadow client shows the source for slots 0 through 31 and the target for slots 32 through 64. Each slot probes all n exits, permuted with the same seed schedule for every policy. Every probe actually traverses the inner split index and adds the previously measured constant exterior count. Probe timings include clock overhead and exclude exterior traversal. Only plain and shadow report probes since the guards do not participate in lookups. The trial table stores the number, total time and nearest-rank 99th percentile of these probes, together with the 99th percentile and maximum of the visit counts. There were 19,801,600 timed probes. A fixed number of slots makes probe loads comparable. It can skip short-lived states on long paths. Budget violations must be evaluated on the full geometric traces.

There is no concurrent reader. The handle exchange models endpoint-only publication in a single thread and does not implement reclamation or a lock-free index. Timings in this shared environment are descriptive. In particular, small differences in nanosecond-scale probe times should not be interpreted as changes in service latency.

## Reading the results

The 14,000 rows in trials.csv record one update batch per pair, mode and repetition. Query fields are zero for modes without a probe pass. Summary rows use the median over repetitions within each pair followed by the median over pairs. The all group pools all 200 pairs. Its P99 is a median of pair-specific P99 values. The paired.csv ratios divide each pair's left median update time by its right median and take the median of those ratios. A ratio above one favors the right mode.

The common_joint plan with direct checking reduced the median elapsed time per update from 1.3274 to 0.9168 microseconds relative to guarded with the corresponding direct check. The median paired ratio was 1.30 and 168 of 200 comparisons favored common_joint. Without live checks the medians were 0.3633 and 0.2450 microseconds. Endpoint-only publication took 0.1790 microseconds. If hidden intermediate states are acceptable, rebuilding a second index is competitive. On these small inputs the direct guard also outperformed the segment tree. The median pair-specific P99 visit count was 32 in all four policies. The result supports finer control of exceptional states, with no observed reduction in the typical P99 visit count.
