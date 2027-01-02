# Height profiles during a patch update

The question in Table 5 is whether a profile stays within a traversal limit during a sequence of visible edits. We compare paths between the same two meshes. The data source is the Jacksboro elevation array in Matplotlib 3.10.8 (DOI [10.5281/zenodo.17595503](https://doi.org/10.5281/zenodo.17595503)). Boundary geometry and profile locations are synthetic. The separate [cavity study](../survey/README.md) extracts boundaries from a sampled triangulated terrain.

## Checking Table 5

Run the following in this directory with assertions enabled. The first command needs only the Python standard library. The second independently replays the stored exchanges. The last reproduces the raster experiment with CPython 3.12.16, NumPy 2.3.5 and Matplotlib 3.10.8. It compares the inputs, outcomes, summary and decompressed traces. Use --write only in a new working copy. The raster is read from the installed sample_data/jacksboro_fault_dem.npz and checked against SHA-256 d493f50a33e82a4420494c54d1fca1539d177bdc27ab190bc5fe6e92f62fb637.

~~~sh
python3 -B report.py
python3 -B audit.py
python3 -B windows.py
~~~

## Sampling and fitting

For each of n = 16 and 32 we use one perturbed convex support with n+1 boundary vertices and a fixed outer ring. Translate the support to each of the 56 centers (25 + 50i, 24 + 49j) for i = 0 through 7 and j = 0 through 6. The two sizes share their centers. Coordinates increase east and north. One column is 2 million coordinate units and a row towards the south subtracts 2.5 million. Bilinear interpolation assigns heights to the boundary. Exclude the union of the four-point boundary stencils. Among strictly interior grid points, train on even column-plus-row offsets from the center and evaluate on odd offsets. This leaves 474 training and 473 evaluation points per small patch, 464 and 465 per large patch. No observation used for scoring lies on a possible diagonal.

Start with the planar Delaunay fill. For each possible triangle, round the training sum of squared vertical residuals to the nearest millionth. Use dynamic programming on intervals, minimizing the sum of these integer scores, then the sum of squared edge lengths over all triangles, then the split index. Test heights enter only the reported error measurements. The paper counts 112 comparisons. The repeated positions and supports preclude interpreting these as 112 independent terrain samples.

## Reading the controls

- lawson reverses the flips from the fitted target to the Delaunay fill. On these inputs all common edges survived.
- open and locked use the same planner under the same patch limit. Only the latter prescribes all common edges. The 31.7% reduction uses the two totals, 4,862 and 3,322. This comparison isolates the prescription of common edges within one implementation.
- joint requires both the patch and whole-segment limits. individual bounds each exit by its own larger endpoint count plus one. Both prescribe all common edges. The code subtracts B−b from every joint weight, leaving the available visit counts unchanged.
- joint_offer and individual_offer add each cell's subsequence of the reversed Lawson path to the candidates. Adopt it only when shorter and legal with the current attachments. These are the two weighted rows in Table 5. The versions without offers retain 3,424 and 5,259 flips, respectively.

## Interpreting the paired comparisons

Each comparison uses the case identifier. In the same planner at the patch limit, imposing all locks shortened every one of the 106 paths with a shared diagonal. The six other paths tied. A shorter path counts flips only. It need not take less time to compute.

For the joint limit, the two failure columns for reversed Lawson overlap on 18 cases. It misses at least one limit on 30 distinct patches. On the 82 patches where it meets both limits, joint_offer takes 2,095 flips in total and lawson takes 2,303. The comparison yields 49 shorter paths, 32 ties and one longer path for joint_offer. This is a descriptive comparison restricted to feasible cases. The planner can borrow local subsequences from the baseline, and does not always find a shortest path. The complete set of 112 cases remains in the table.

## Records

The file inputs.jsonl stores geometry, heights, endpoint diagonals and exterior counts. Each row of runs.csv describes one path. The fields lost and erased count distinct shared diagonals and triangles ever missing. An excess strictly greater than one is a violation. In traces.csv.gz, step zero is the source and subsequent rows contain removed and inserted diagonals. Each byte of depths_hex gives an interior visit count in exit order. There are 784 paths, 28,886 states and 804,432 exit readings including the controls. A path may worsen the minimum planar angle or the held-out height RMSE. The theorem controls visits. Neither fitting quality nor service latency follows from it.
