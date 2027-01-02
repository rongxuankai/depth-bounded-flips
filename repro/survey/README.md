# Updating a terrain cavity after point removal

The terrain elevations come from the Jacksboro fault digital elevation model supplied with [Matplotlib](https://matplotlib.org/3.10.9/gallery/specialty_plots/topographic_hillshading.html). We generate a triangulated irregular network and test alternative fills of one cavity at a time. The experiment covers the exchange of one fill for the other **after** the central point is absent. The point removal itself is outside the flip sequence. The sample locations, removals and entries form a controlled workload. They do not come from operational edit logs.

## Reproduction

Use CPython 3.12.16, NumPy 2.3.5, Matplotlib 3.10.8 and, for regeneration of the initial triangulation, SciPy 1.17.0. The program reads the unmodified 344 by 403 elevation array from Matplotlib's sample_data/jacksboro_fault_dem.npz, checking its SHA-256 digest. It imports the planner from the adjacent engineering directory. Keep Python assertions enabled.

~~~sh
python3 -B survey.py
python3 -B audit.py
python3 -B survey.py --rebuild
~~~

The first command checks the archived TIN and regenerates the experiment, comparing all tabular results and decompressed state records. The second checks the paths against separately enumerated Catalan graphs. The third regenerates the initial TIN via SciPy and checks the archived triangulation too. A different Qhull version may triangulate cocircular sites differently. The first two commands use the saved initial faces. Adding --write replaces the corresponding reference data, so use a separate working copy for new measurements.

## Geometry and sampling

1. Sample 4,096 distinct positions by applying Python Random(20270102).sample to the row-major raster indices. Use the integer planar coordinates (4 times column, −5 times row), a fixed approximation to the local ratio of longitudinal to latitudinal spacing. This defines the metric for Delaunay tests and angles. The coordinates are in grid units, with elevations in the sample array's units.
2. Form the planar Delaunay triangulation. Verify positive face orientations, edge incidences, local empty circles and hull sides by integer predicates. Each candidate starts from this same network. Omit hull sites. Around each interior site, follow the cyclic list of neighbors counterclockwise from the smallest sample ID. The incident faces tile this polygon, with no other sampled point in its interior. Removing the central site leaves a cavity with no interior vertices. Retain it exactly when all turns are strictly positive. Check all nonincident vertices against every directed side as a second convexity test.
3. Use a planar empty-circle fill as the starting state. For the target, minimize the sum of squared vertical interpolation errors (SSE) on training points. The observations are all strictly interior raster positions. Reserve the removed point and every position satisfying (row + 2 column) mod 3 = 0 for evaluation, excluding them from the training objective. The observed boundary heights stay fixed. No held-out heights enter the selection of a cavity, endpoint, entry or path for that trial.
4. For each possible triangular face, compute the affine height residuals by integer barycentric numerators. Give half weight to samples on a diagonal, so a shared sample counts once and receives the same interpolated height from both faces. Compare scores as exact rational numbers. For a subpolygon [i,j] enumerate i < k < j and minimize the sum of the score for triangle (i,k,j) and the two subpolygon optima. The first split wins exact ties. Use the same split order with an empty-circle test for the starting fill. Keep the starting fill whenever it is already optimal.
5. For each changed pair test **every** boundary side as entry. Entry j means the edge from old position j−1 to j, cyclically. Rotate the numbering so position j becomes 0. The base is then [0,m−1] in a cavity with m vertices. Exit i is [i,i+1] for 0 ≤ i < m−1. Visits count faces along the unique route in the triangle adjacency tree. The program reconstructs that tree from each state and verifies the counts independently against its separating diagonals. Fixed external costs for a particular query cancel in the comparison with that query's own endpoints.

## Methods and measurements

All three methods lock **every** shared diagonal. The shortest method uses breadth-first search (BFS) without a depth cap. The capped method uses BFS with the coordinatewise larger endpoint depth plus one as the cap for each exit. Both searches try removed diagonals in increasing lexicographic order. The planned method calls the constructive planner with individual exit caps. Each flip must exchange the diagonals of two adjacent faces and retain every lock.

A failure means an entry case has at least one state violating the specified comparison. A global failure compares maximum depth with the larger of the two endpoint maxima plus one. An exit failure compares each exit separately. Violations on a selected shortest path need not occur on all shortest paths. Angle loss means an intermediate minimum planar triangle angle falls below the smaller endpoint minimum by more than 1e−10 degrees. Test overshoot means held-out SSE at some intermediate state exceeds both endpoint SSEs. The comparison uses exact SSEs before output rounding.

| Quantity | Value |
|---|---:|
| Interior sites, with 48 hull sites excluded | 4,048 |
| Strictly convex cavities, including 43 triangles | 2,126 |
| Identical fills | 575 |
| Changed fills | 1,551 |
| Changed fills with at least one common diagonal | 1,014 |
| Entries tested per method | 8,870 |
| Entries requiring at least two flips | 4,984 |

| Method | Total flips | Global failures | Exit failures | Test overshoots | Angle losses |
|---|---:|---:|---:|---:|---:|
| Shortest, no cap | 17,266 | 1 | 32 | 828 | 16 |
| Shortest, exit caps | 17,273 | 0 | 0 | 836 | 16 |
| Constructive, exit caps | 17,305 | 0 | 0 | 814 | 21 |

The constructive path matches the exact capped distance in 8,838 of 8,870 cases and takes one more flip in the remaining 32. Restricting to the 427 cavities with a common diagonal and at least two required flips, the planner matches 2,851 of 2,860 distances and takes one extra flip in each of the other nine cases. For cavities with at least seven vertices it matches 2,375 of 2,407 distances. These are empirical observations on small cavities of at most ten vertices. The uncapped path violates an exit cap in 32 cases across 22 cavities. In 25 of these cases a different shortest path works. In seven, the cap adds one flip to the optimum.

The pooled test RMSE of the changed fills is 38.92 initially and 30.50 at the target. This measures the choice of endpoints. It does not credit the route with an interpolation improvement. Pooling here sums endpoint SSEs over cavities, divides by the total held-out occurrences and takes a square root. Neighboring cavities can overlap, with 48,515 held-out occurrences at 33,297 distinct positions. A test position for one cavity can contribute to another cavity. Repeated entries likewise share endpoints. These counts are descriptive and do not represent independent samples. Constructive paths have 814 test overshoots in 167 cavities and 21 angle losses in seven cavities. The visit guarantee places no bound on these quantities.

## Files

- nodes.csv and triangles.csv record the sampled positions and counterclockwise TIN faces. Each row in cavities.csv records one sampled site including all exclusions, the ordered ring for interior sites, and the endpoint data for eligible cavities. Diagonals are pairs of local positions before entry rotation.
- paths.csv records a row per entry and method, including endpoint maximum, peak visits, worst per-exit increase, SSEs and angles. states.csv.gz contains each initial state and each exchange in rotated local indices, the exit visit vector and the quality data. Global IDs and local indices start at zero.
- summary.txt reports group counts. Its last column pools the largest held-out SSE along each route, with each entry weighted by its number of held-out samples. This differs from the endpoint RMSEs, which count a changed cavity only once.
- audit.py enumerates all triangulations of each size and joins them by agreement on all but one diagonal. It independently checks exact distances and every recorded move and visit vector. It tests every starting face against every surviving site by lifting planar coordinates, checks the target objective over the full state space using the same triangle scores, and separately evaluates endpoint SSEs by floating-point affine interpolation with first-containing-face assignment. Its checks are summarized in audit.txt.
