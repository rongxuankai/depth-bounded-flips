# Formal statement index

Run `python3 verify.py` with Lean 4.19.0 on PATH. The script compiles the modules with warnings treated as errors in a fresh directory and replays eight paths. It compares source hashes and the output of the named dependency checks with audit.txt. Only the platform-specific version line is skipped. Preserve LF line endings. The development uses Std alone. The permitted core axioms are propext, Classical.choice and Quot.sound. Each line of the audit specifies the actual dependencies.

A walk budget counts at most the stated number of moves. Both endpoints must satisfy the cap. The names in the table are relative to namespace Paren. An interval of n non-base sides is represented by n leaves in boundary order.

| Article | Lean entry points |
| --- | --- |
| 2 and 5 | Polygon.restore, Polygon.retrieve, Polygon.flip_budget_iff, Polygon.flip_worst_iff, Polygon.flip_peak_max, Polygon.hexagon, Polygon.hexagon_minimal |
| 3.1 | Forced.check_entries, Forced.entry_break, Forced.rigid, Forced.forced, Forced.loose_lower, Forced.exact_costs |
| 3.1 | Obstruction.common_iff, Obstruction.endpoints, Obstruction.blocked, Obstruction.release, Obstruction.criterion |
| 3.2 | per_leaf, oneExtra |
| 3.3 | Protected.plug_step, Protected.compact, Protected.compose, Protected.face_safe, Protected.protect |
| 3.3 | Protected.CellBound.by_cells, Protected.CellBound.by_free_diagonals, Protected.CellBound.Small.linear, Protected.CellBound.small_cells, Protected.CellBound.triangles_and_quadrilaterals |
| 3.3 | Weighted.popFirst, Weighted.unique, Weighted.pass, Weighted.shorten, Weighted.lift, Weighted.drop, Weighted.bridge, Weighted.exit_caps |
| 3.3 | Protected.CellBound.Hierarchy.telescope, Protected.CellBound.protected_min, Protected.CellBound.protected_uniform |
| 3.3 | Protected.CellBound.Realize.realize_marked, Polygon.edge_iff, Polygon.induce_cells, Polygon.protected_path, Polygon.all_shared, Polygon.protected_lower |
| 3.3 and 7.4 | Channels.nested |
| 4.1–4.4 | classify, Algo.linked_iff, Algo.peak_correct |
| 4.5 | PeakTable.cross_free, PeakTable.enter_other, PeakTable.rival_exact, PeakTable.unique_excess, PeakTable.all_peaks, PeakTable.baseline_minimizer |
| 4.6 | connectivity, Polygon.polygon_threshold, Poly.recurrence |
| 5 | Tight.halve, Tight.linearBridge, Tight.saturate, Tight.shrinkGrid, Tight.fillGrid, Tight.grid, Tight.charged, Tight.lower, Tight.diameter, Tight.linear, Tight.vacancies, Tight.Sharp.realize, Polygon.flip_sharp_order, Polygon.flip_bounds |
| 6.1 | Tight.Stable.partition_formula, Tight.Stable.log_stabilizes, Tight.Stable.firstWorst, Polygon.flip_stabilizes |
| 6.2–6.4 | Tight.Query.exact_reduction, Tight.Query.search_bound, Polygon.flip_reduction, Tight.Frame.case1021, Tight.Padding.reduction, Tight.Replay.test_iff |
| 7.2 | Joint.six, Joint.eight, Joint.closed_cage, Joint.stays, Joint.impossible |
| 7.4 | Polygon.FixedWalk.raiseCap, Polygon.Guard.select_best, Polygon.Guard.safe_substitution |

## Reading the certificates

Forced.lean works directly with four interval tests on leaves. The theorem rules out paths on which at every state at least one of the four marked intervals of a specified block survives. It quantifies over every block separately. For several blocks, the times of absence may differ. A table of 78 states provides a local certificate. Lean checks the relevant comparisons, each legal successor and its cost label. This avoids treating the code that produced the table as an oracle. The short route retaining every common diagonal is shown explicitly in the article and also replayed by the independent diagonal checker. The Lean theorem certifies its length and optimality. The paper's separate proof of the compulsory exchange uses only root splits.

Common.lean identifies the exact intersection of the two endpoint interval sets. Unbounded.lean proves that retaining all k suffixes is impossible at cap k + 3 and constructs a path after releasing any one suffix. The innermost release has budget eight and other releases have budget six. The choice of path can depend on the prescribed subset. The general statement makes no shortest-path claim.

### Preserving a dissection

Start with Polygon.protected_path in ProtectedPolygon.lean. Its inputs are two legal interval triangulations on vertices 0 through n and any predicate C on ordered pairs of vertices such that each endpoint contains all specified edges. The relation FixedWalk in Fixed.lean requires legality, the depth cap and the specified edges at every state. Its budget is an upper bound. Polygon.all_shared retains all shared edges at once. SharpProtected.lean exhibits a (k + 4)-gon with one prescribed diagonal. A k-flip path works at the endpoint depth. Even an unrestricted path requires at least k flips.

RealizeCells.lean derives a hierarchy from a triangulation containing the prescribed intervals. Each non-base side receives its own label. In CellBound.lean the parameters c, d and q count cells, free diagonals and the sum of squared local free-diagonal counts. SmallCells.lean bounds q by w d for cells with at most w free diagonals. In the polygon interpretation with C consisting of internal diagonals, c = |C| + 1 and d = n − 2 − |C|.

Packet.lean defines the weighted alphabet. Spines.lean, Machinery.lean and Pass.lean prove that the two endpoint trees can be paired using the same ordered symbols. Accounting.lean and Bridge.lean prove the weighted path bound. ExitCaps.lean converts it to a guarantee for individual exit limits. Telescope.lean subtracts a largest attachment height at each cell and bounds the sum over all cells. General.lean proves the smaller of q and 6(2(n − 1) − b) in the hierarchy, where b is the larger endpoint depth. The two linear budgets transfer directly to interval triangulations by Polygon.protected_path.

### Entry choices and the nonagon

PeakTable.lean proves the entry comparison for families of interval trees related by re-rooting. It proves that every static minimizer is optimal and at most one entry needs correction.

Joint.lean verifies the nonagon in Section 7.2. With A=[0,2], B=[0,3] and C=[5,7], the six-step witness fixes A,C and the eight-step witness fixes A,B. At cap four a four-state set containing the source excludes the target and is closed under all allowed flips preserving B,C. This proves impossibility for every budget. The full component sizes and shortest lengths are separately computed by the diagonal enumeration.

Counting geometric cells by the cardinality of a diagonal set, geometric reindexing at each side, the Euclidean segment interpretation, the Python and HTML implementations, running times, external complexity results and claims of novelty remain outside the Lean kernel check.

### Numerical constants and substitutions

In LinearHeight.lean, Tight.saturate fills one end and leaves a middle
of height at most k. Tight.shrinkGrid and Tight.fillGrid use 27V and 37V
per endpoint. Tight.grid needs at most 76V. Tight.trim charges 143 turns
per leaf. Tight.repCharge handles the deficit of a trapped middle. With
h the cap, n the number of leaves and δ = 2^h − n, Polygon.flip_bounds in
FlipLength.lean checks min(294n, 232δ) both at the given and minimum
feasible depth for a reachable pair. Polygon.flip_sharp_order includes
the lower bound and the common factor 882 with respect to min(n − 2, δ).

Weighted.pass and Weighted.shorten prove the per-endpoint charge for a
pairing round. Weighted.bridge proves the bound 6Φ. Polygon.protected_path
proves 6(2(n − 1) − b) and 12(n − 2) for a prescribed set of intervals.
Guard.lean takes a sequence of stages with common endpoints for all
offers within each stage. Its planner minimizes the declared budget
subject to the cap and retains the original on ties. Its input hypothesis
requires valid fixed-edge walks. It does not parse the measurement files.

## Protected exit costs and replay

The audit covers 347 declarations and eight replays. In Channels.lean,
Paren.Channels.nested carries the exit costs through the hierarchy
of fixed cells. FanFilter.lean and FanBand.lean concern feasibility
tests for weighted fans. FanOrder.lean checks the peak inequality under
the stated interval ordering assumptions. Monitor.lean describes the
two interval changes for one diagonal exchange. These results concern
the mathematical models. Geometric predicates, raster data, experimental
measurements and the executable Python and C++ implementations are checked
separately outside Lean.
