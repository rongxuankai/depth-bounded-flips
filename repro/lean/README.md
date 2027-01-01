# Formal statement index

Run `python3 verify.py` with Lean 4.19.0 on PATH. The script compiles the modules with warnings treated as errors in a fresh directory and replays eight paths. It compares source hashes and the output of the named dependency checks with audit.txt. Only the platform-specific version line is skipped. Preserve LF line endings. The development uses Std alone. The permitted core axioms are propext, Classical.choice and Quot.sound. Each line of the audit specifies the actual dependencies.

A walk budget counts at most the stated number of moves. Both endpoints must satisfy the cap. All names below are relative to namespace Paren. An interval of n non-base sides is represented by n leaves in boundary order.

| Article | Lean entry points |
| --- | --- |
| 2 and 5 | Polygon.restore, Polygon.retrieve, Polygon.flip_budget_iff, Polygon.flip_worst_iff, Polygon.flip_peak_max, Polygon.hexagon, Polygon.hexagon_minimal |
| 3.1 | Forced.check_entries, Forced.entry_break, Forced.rigid, Forced.forced, Forced.loose_lower, Forced.exact_costs |
| 3.1 | Obstruction.common_iff, Obstruction.endpoints, Obstruction.blocked, Obstruction.release, Obstruction.criterion |
| 3.2 | per_leaf, oneExtra |
| 3.3 | Protected.plug_step, Protected.compact, Protected.compose, Protected.face_safe, Protected.protect |
| 3.3 | Protected.CellBound.by_cells, Protected.CellBound.by_free_diagonals, Protected.CellBound.Small.linear, Protected.CellBound.small_cells, Protected.CellBound.triangles_and_quadrilaterals |
| 4.1–4.4 | classify, Algo.linked_iff, Algo.peak_correct |
| 4.5 | PeakTable.cross_free, PeakTable.enter_other, PeakTable.rival_exact, PeakTable.unique_excess, PeakTable.all_peaks, PeakTable.baseline_minimizer |
| 4.6 | connectivity, Polygon.polygon_threshold, Poly.recurrence |
| 5 | Tight.halve, Tight.linearBridge, Tight.grid, Tight.lower, Tight.diameter, Tight.linear, Tight.vacancies, Tight.Sharp.realize, Polygon.flip_sharp_order, Polygon.flip_bounds |
| 6.1 | Tight.Stable.partition_formula, Tight.Stable.log_stabilizes, Tight.Stable.firstWorst, Polygon.flip_stabilizes |
| 6.2–6.4 | Tight.Query.exact_reduction, Tight.Query.search_bound, Polygon.flip_reduction, Tight.Frame.case1021, Tight.Padding.reduction, Tight.Replay.test_iff |
| 7.2 | Joint.six, Joint.eight, Joint.closed_cage, Joint.stays, Joint.impossible |

## Interpreting the added certificates

Forced.lean works directly with four interval tests on leaves. The theorem rules out paths on which at every state at least one of the four marked intervals of a specified block survives. It quantifies over every block separately. For several blocks, the times of absence may differ. A table of 78 states provides a local certificate. Lean checks the relevant comparisons, each legal successor and its cost label. This avoids treating the code that produced the table as an oracle. The short route retaining every common diagonal is shown explicitly in the article and also replayed by the independent diagonal checker. The Lean theorem certifies its length and optimality. The paper's separate proof of the compulsory exchange uses only root splits.

Common.lean identifies the exact intersection of the two endpoint interval sets. Unbounded.lean proves that retaining all k suffixes is impossible at cap k + 3 and constructs a path after releasing any one suffix. The innermost release has budget eight and other releases have budget six. The choice of path can depend on the prescribed subset. The general statement makes no shortest-path claim.

For Theorem 4, CellBound.lean uses a hierarchy of cells. Each non-base side has its own label. The parameters c, d and q count cells, free diagonals and the sum of the squares of the free-diagonal counts in the cells. Theorem by_cells gives a path of budget q at one level above the larger endpoint height. In a polygon with n + 1 vertices and a dissection C, the hierarchy has c = |C| + 1 and d = n − 2 − |C|. SmallCells.lean gives q ≤ w d when each cell has at most w free diagonals. Protected.lean also constructs a fixed minimum-height completion.

PeakTable.lean proves the entry comparison for families of interval trees related by re-rooting. It proves that every static minimizer is optimal and at most one entry needs correction.

Joint.lean verifies the nonagon in Section 7.2. With A=[0,2], B=[0,3] and C=[5,7], the six-step witness fixes A,C and the eight-step witness fixes A,B. At cap four a four-state set containing the source excludes the target and is closed under all allowed flips preserving B,C. This proves impossibility for every budget. The full component sizes and shortest lengths are separately computed by the diagonal enumeration.

The geometry connecting a polygon's dissection to its hierarchy of cells, geometric reindexing at each side, the Euclidean segment interpretation, the executable Python and HTML implementations, running time, external complexity results and claims of novelty remain outside the Lean kernel check.
