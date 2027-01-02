# Straight walks during local mesh updates

This experiment measures how many triangles a segment visits while a convex
patch in a planar triangulation is updated. A flip is one diagonal exchange.
A visit is one triangle crossed by one query. The two counts have different
units.

## Reproduce

Run in this directory with assertions enabled. The replay uses Python 3.10+
and the standard library, including the sibling module
`../paths/protected_paths.py`. The reference runs used CPython 3.12.16.
The separate figure script uses Matplotlib 3.10.8.

```sh
python3 -B experiment.py --workers 4
python3 -B draw.py
```

The first command checks every saved row in deterministic order, including
the decompressed state table. Omit `--workers 4` for serial execution.
Use `--write` only to replace all four data files. The figure script writes
`fig6.pdf` and accepts an optional output directory. Its left panel replays
the first balanced case at n = 16 with stretch 1, after flip 4. Exit 4 first
attains the peak of 8 at that step. Its walk visits 6 more triangles in the
collar. The right panel uses the terrain cavity at sample vertex 354 and entry 1. It compares four flips with five under the individual exit limits. The two paths are reconstructed from the adjacent [survey](../survey/README.md) records. Keep the directory layout intact.

## Inputs and sampling

There are n + 1 patch vertices, numbered counterclockwise from 0 through n.
The base is [0,n] and exit j is [j−1,j] for j from 1 through n. Take
n = 16, 32, 64, 96 and put x = n/16. Three prescribed diagonals
[2x,6x], [3x,5x] and [10x,14x] define four cells, with both nested and
disjoint attachments. Every method preserves these three interfaces.
Incidental common diagonals can change.

Each size has two random ensembles. For each ensemble the script retains
all seeds 0 through 19, with the two endpoints sampled successively using
`Random(seed)`. Given m ordered sides other than a cell's base, draw a split
k and recurse on lengths k and m−k until singletons.

- **Balanced.** Draw k uniformly among the integers from ⌈m/3⌉ to ⌊2m/3⌋.
  This constrains the local splits within each cell. The resulting entire
  patch need not be height-balanced.
- **Uniform.** Weight k by C(k−1) C(m−k−1), where C is the Catalan sequence.
  Recursing independently gives the uniform distribution on triangulations
  within each cell, hence on completions of the prescribed dissection.

Each size also has one deterministic stress pair called `swap`. Denote the
two large attachments by L and R, the flanks by A and C, and the 4x intervening
single sides by M. Both endpoints use the top split (left, right). The first
has left (A,L) and right (right-comb(M,R),C). The second has left
(A,left-comb(L,M)) and right (R,C). At the first endpoint the cells of L
are right combs and R is recursively halved. The second endpoint exchanges
these policies. The flanks always use recursive halving, with the smaller
half first. This construction places a tall attachment close to the base at
each endpoint. Updating the base first can bury the old tall attachment.

We use the same two embeddings for both endpoints of each pair. Take the
directions 2πi/(n+1), radius 10,000,000 + 2u, and integer u drawn uniformly
from −80 through 80 using a separate `Random(90000 + seed)`. Round the
Cartesian coordinates to the nearest integers, then multiply the horizontal
coordinate by 1 or 2. The inner patch and outer ring use respectively 4 and 5
times these integer points. The resulting second embedding is an exact
affine stretch of the first. Split each collar quadrilateral by connecting
inner i to outer i+1 cyclically. The entire mesh has 2(n+1) vertices and
3(n+1)−2 triangles. The script verifies strict convexity and the origin's
inclusion with signed integer areas. The floating-point trigonometry is only
used to prepare inputs. The exact coordinates are saved.

## Update policies

For each method except `parent_first`, first process the attachments
whose endpoint height decreases, then the base cell, then all remaining
attachments. Recurse in boundary order within each group. The baseline
implementations reconstruct cells and heights from diagonal sets. Identical
local endpoints require no moves.

- **protected** uses `protected_paths.protected` with exactly the three cuts.
- **parent_first** stably reorders that same flip list by cell, processing
  parents before children and siblings in boundary order. This isolates
  the scheduling decision with all local sequences and their lengths fixed.
- **fan** takes both local endpoints to a common fan. Each turn removes
  the lexicographically first diagonal whose flip increases the pivot's
  degree. For a p-vertex cell, the cost through pivot v is
  2(p−3)−d₁(v)−d₂(v), counting only internal diagonal incidences in d.
  Minimize this cost over all pivots. Resolve ties by the smaller peak
  in the entire patch during this cell update, then by vertex index.
  This minimizes length among routes through a complete fan.
- **lawson** takes both local endpoints to the same constrained Delaunay
  triangulation. Flip the lexicographically first locally illegal diagonal,
  using the signed integer incircle determinant. The script checks for zero
  determinants at every tested edge and checks agreement of the two terminal
  triangulations. For both hub methods follow the first path and reverse
  the second with no loop erasure.
- **shortest**, only at n = 16, uses breadth-first search over diagonal
  sets in each cell with lexicographic order of removed edges and no depth
  restriction. Any route preserving the interfaces projects to a route
  within each cell. Conversely concatenating shortest cell routes achieves
  their sum. This determines a shortest length, with one choice of path.

## Independent geometric replay

For each exit use the entire chord of the outer mesh through the midpoints
of the base and that exit. Twice the midpoint has integer coordinates.
No tested line passes through a mesh vertex. Starting at the intersected
outer edge, follow triangle adjacency to the opposite outer intersection.
For an incoming directed edge with endpoint signs (+,−) relative to the
line, the sign of the third vertex identifies the outgoing edge. The
precomputed signs depend only on the immutable coordinates. Every walk
is traced anew on the current faces, starting before the first flip and
again after every flip.

Each flip removes two incident triangles, verifies proper crossing by
orientation signs, and inserts two counterclockwise triangles. The script
checks the endpoint mesh areas and incidences, the retained edges, and
the collar visits. At every state the vector of measured patch counts is
compared with one plus the number of separating diagonals for each exit.
The path generator's tree heights do not enter this traversal.

## Files and units

- `inputs.jsonl` gives one object per embedded case. Coordinates are listed
  inner ring first, then outer ring. Lists of diagonal endpoints specify the
  initial and final triangulations and the fixed set.
- `states.csv.gz` gives all 137,082 states. Step zero is the initial mesh.
  Later rows give the exchange leading to that state, the state peak and a
  vector of n patch counts. Decode this vector using
  `tuple(bytes.fromhex(row['inside_hex']))` in exit order.
- `runs.csv` gives one row per path. Join states by `run_id`. The first four
  fields of an input case identify n, model, seed and stretch.
  `missing` counts target diagonals absent initially. The larger endpoint
  depth is `b`. The largest in-patch count over states and exits is `peak`,
  first attained at `peak_step` and one-based `peak_exit`.
  The difference `peak−b` is `excess`. The counts `bad_states` and
  `bad_walks` refer to strictly exceeding b+1, by state and by individual
  query respectively. The number of queries is n times (flips+1).
  `outside_hex` gives each exit's fixed collar count in the same encoding.
  `mesh_peak` takes the maximum after adding the corresponding collar count
  to each patch count. Both visit totals sum over states and exits.
  `quality_end` and `quality_min` report the minimum patch triangle quality
  4√3 area/(a²+b²+c²) for side lengths a, b, c across both endpoints and
  across the full path, respectively. This diagnostic is rounded to nine
  decimals and never used to accept a flip.
- `summary.csv` aggregates by size, model, stretch and method. A violation
  means that at least one walk on that path exceeded b+1 in the patch.
  The median excess is computed on paired differences.

## Interpretation and limitations

Across 1,394 paths, the 10,361,312 walks recorded 128,164,618 patch visits
and 147,708,096 collar visits. The two embeddings reuse the same 160 seeded
pairs and four stress pairs. At fixed combinatorics, affine stretching
leaves walk counts invariant. The Lawson sequences can change. Pooling
these two embeddings as independent endpoint samples would double-count
the pairs. The experiment measures traversal and update counts on synthetic
inputs with one interface pattern. It provides no throughput estimate,
mesh-quality guarantee, or claim about the best order among all possible
flip paths.

In the 40 seeded pairs at n = 16, one selected shortest path exceeds the
cap. Its second flip can be postponed until immediately after its fourth
flip. The resulting path has the same length and meets the cap. This extra
check is separate from the recorded trials.

```python
from experiment import Mesh, paths, apply

p, fixed, start, end, methods, b = paths(16, 'balanced', 13, 1)
moves = methods['shortest'].copy()
moves.insert(3, moves.pop(1))
assert b == 7 and len(moves) == len(end - start) == 9
mesh = Mesh(p, 16, start)
diags = set(start)
peaks = [max(mesh.walks()[0])]
for move in moves:
    mesh.flip(move, fixed)
    apply(diags, move)
    peaks.append(max(mesh.walks()[0]))
assert diags == end and max(peaks) == 8
```

## Testing every pivot and substituting shorter paths

Use the following commands from this directory to check the additional
paths, re-evaluate the 20 layouts in [robustness.md](robustness.md), and
rebuild [report.txt](report.txt) from saved rows.

    python3 -B alternatives.py --workers 4
    python3 -B robustness.py --workers 4
    python3 -B alternatives.py --layouts --workers 4
    python3 -B report.py

For each scheduled cell stage, keep the start and end states of the full
patch fixed. Score every fan pivot on the near-circular mesh using the
same lexicographic flip rule as the short fan. Do nothing for identical
local endpoints. The original protected sequence supplies a feasible
choice at every stage. The cap is the larger endpoint depth plus one.

- The peak fan uses only fan paths for changed cells. Its peak is the
  maximum over stages of their least candidate peaks. At this ceiling
  choose the shortest eligible fan route in each stage.
- The guarded route retains the original cell list unless a strictly
  shorter fan list respects the cap throughout. Among tied improving
  offers prefer the lower peak and then the smaller vertex number.
  In Guard.lean, list the offers in descending (peak, pivot) order to
  obtain this tie convention. The Lean statements assume that each offer
  describes a valid walk with the claimed budget and cap. Geometric
  replays of the selected routes are performed separately in Python.

The files candidates.csv and robustness-candidates.csv give all stage
costs, peaks and selected flags. The stage index starts at zero. Pivot
−1 denotes the protected list, and −2 denotes an unchanged cell. The
two alternatives use the same input records as the original methods at
stretch 1. The alternative path, group and state tables are respectively
alternatives.csv, alternative-summary.csv and alternative-states.csv.gz.
The same names with prefix robustness- apply to the extra layouts.

Across the main and layout comparisons including all alternatives, there
are 1,962 route replays, 191,154 states counted with multiplicity and
14,113,856 individual straight walks. These are repeated measurements
within 160 seeded main pairs, four designed pairs and 40 additional
pairs. Each chord starts and ends on the outer mesh boundary. The depth
constraint counts its visits inside the changing patch.

The primary comparison of flip counts uses the same endpoint pairs and
dissections before and after substitution. Compute savings as one minus
the ratio of total flips. Candidate evaluation work is excluded. This is
an offline method, with no claim that scanning all pivots reduces elapsed
time. The files record the realized sequences, including repeated moves.
