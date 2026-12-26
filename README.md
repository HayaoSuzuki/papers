# Papers

## Article drafts

| Article | Manuscript | Bibliography | Lean 4 |
| --- | --- | --- | --- |
| Improved Upper Density Bounds for Sets Avoiding *k*-Term Geometric Progressions | [PDF](GeometricProgressions/main.pdf) · [LaTeX](GeometricProgressions/main.tex) | [BibTeX](GeometricProgressions/references.bib) | [Density bounds](GeometricProgressions/anc/ChapterOne/Smooth/UpperDensity.lean) · [Prime extension](GeometricProgressions/anc/ChapterOne/Smooth/Support.lean) · [Limits](GeometricProgressions/anc/ChapterOne/Smooth/MixedLimit.lean) |
| A Divisor Criterion for Mixed van der Waerden Numbers | [PDF](MixedVanDerWaerdenNumbers/main.pdf) · [LaTeX](MixedVanDerWaerdenNumbers/main.tex) | [BibTeX](MixedVanDerWaerdenNumbers/references.bib) | [MixedVanDerWaerden](MixedVanDerWaerdenNumbers/anc/MixedVanDerWaerden.lean) |
| Making Graphs without Short Odd Cycles Bipartite | [PDF](NearlyBipartiteGraphs/main.pdf) · [LaTeX](NearlyBipartiteGraphs/main.tex) | [BibTeX](NearlyBipartiteGraphs/references.bib) | [ChapterTwo](NearlyBipartiteGraphs/anc/ChapterTwo.lean) |
| Cuts and odd-cycle packings in Erdős’s bipartization conjecture | [PDF](NearlyBipartiteGraphs/ErdosConjecture.pdf) · [LaTeX](NearlyBipartiteGraphs/ErdosConjecture.tex) | [BibTeX](NearlyBipartiteGraphs/references.bib) | [Entropy](NearlyBipartiteGraphs/anc/ChapterTwo/CycleEntropy.lean) · [Rounding](NearlyBipartiteGraphs/anc/ChapterTwo/PowerCut.lean) · [Four points](NearlyBipartiteGraphs/anc/ChapterTwo/FourPoints.lean) · [Endpoint allocation](NearlyBipartiteGraphs/anc/ChapterTwo/EndpointBudget.lean) · [Cycle weights and cuts](NearlyBipartiteGraphs/anc/ChapterTwo/WalkCover.lean) · [Small packings](NearlyBipartiteGraphs/anc/ChapterTwo/FlowRounding.lean) |
| Sharp Bipartization Bounds for Triangle-Free Cubelike Graphs | [PDF](CubelikeGraphs/main.pdf) · [LaTeX](CubelikeGraphs/main.tex) | [BibTeX](CubelikeGraphs/references.bib) | [Parity cuts and Clebsch graph](CubelikeGraphs/anc/Cubelike.lean) · [Supporting lemmas](CubelikeGraphs/anc/Cubelike/Core.lean) · [Verification](CubelikeGraphs/README.md) |

Each directory is self-contained. The manuscripts named `main.tex` print the principal Lean proofs using
[Lean's listings approach](https://lean-lang.org/documentation/latex-syntax-highlighting/).
The full project in `anc/` includes the supporting lemmas. The two thesis chapters
retain their theorem numbering. If a proof changes, update the corresponding listing in
`main.tex` and its source link.

### Python research environment

The papers share a [uv](https://docs.astral.sh/uv/) environment for symbolic
algebra, graph analysis and numerical optimization. From the repository root,
create `.venv` with Python 3.14 and run a sample verification.

```sh
uv sync --locked
uv run --locked python -B NearlyBipartiteGraphs/check_common_cuts.py
```

Use `uv add` or `uv remove` to change dependencies and commit
`pyproject.toml` and `uv.lock` together. The standalone verification
commands below still work without activating the shared environment.

### Building an article

Run the following commands inside the article directory. The included `main.bbl`
also allows pdfLaTeX to run without BibTeX when the bibliography is unchanged.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
bibtex main
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

For the Erdős article, run the same commands in `NearlyBipartiteGraphs/` with
`ErdosConjecture` in place of `main`. Section 2 proves the cut bound for graphs
mapping to long subdivisions. Section 3 proves the fractional bound for every odd
`g ≥ 5` using reciprocal degrees. Section 4 treats integral covers and both ends
of the fractional packing range. Let `p` be the maximum fractional odd-cycle packing
with unit capacities divided by `n²/g²`. For `g ≥ 7`, Corollary 9 proves the
cut bound when `p ≥ 1 − 1/(14g)`. Theorem 10 uses averages over pairs of
vertices and over packed cycles to prove the cut bound for small `p`.

| Odd girth lower bound | 5 | 21 | 29 | 81 | 201 | 501 |
| --- | --- | --- | --- | --- | --- | --- |
| Sufficient upper bound on `p` | 1/6 | 3/16 | 1/5 | 2/9 | 3/13 | 4/17 |

For `g = 5`, [Theorem 55](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=103)
strengthens the first entry to `1/3` using five-cycles alone. In particular,
the conjecture holds if deleting at most 10% of the edges eliminates every
five-cycle. Longer odd cycles may remain. [Theorem 59](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=108)
allows deletion of 21.6% of the vertices, or 20% of the vertices and a
further `n²/2000` edges, to eliminate all five-cycles.

[Theorem 61](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=110)
tests a proper coloring by counting ordered two-step walks, including
backtracks. In a triangle-free counterexample, the fraction with both
ends of the same color lies strictly between 35% and 62% in every
four-coloring. For five colors, define `J₅` by summing, over each vertex
and each of the other four colors, the squared difference between the
neighbor count in that color and one quarter of the degree, then dividing
by `n³`. The bound holds if `2m/n² ≥ 0.2615 + 50 J₅`.

The first two commands reproduce the integer certificates in Appendices A.5
and C. The other commands independently check five-vertex signed graphs, the
cycle weights and colorings, and the two averages in Theorem 10.

```sh
python3 check_four_points.py
python3 check_ball_growth.py
python3 check_square_packing.py
python3 check_walk_cover.py
python3 check_flow_rounding.py
```

[Theorem 33](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=63) proves
**`X_e ≤ n²/25` for every three-colorable triangle-free graph**.
The same conclusion holds if deleting at most `10⁻⁶ n²` edges makes the
graph three-colorable. For a proper three-coloring and `|E| ≤ 4n²/25`,
the proof gives `X_e < 0.039999 n²`. Above that density it uses
[Balogh, Clemen and Lidický, Theorem 2(b)](https://arxiv.org/pdf/2103.14179#page=2).

Run both checks on [the eleven certificates](NearlyBipartiteGraphs/tripartite_cuts.txt).

```sh
python3 -B check_tripartite.py
python3 -B audit_tripartite.py
```

[The first checker](NearlyBipartiteGraphs/check_tripartite.py) verifies
coverage and exact bounds. Its `tripartite_cut(colors, x, adj)` returns a
cut and its cost in the certified range, where the normalized edge mass
is at most `4/25`. [The second checker](NearlyBipartiteGraphs/audit_tripartite.py)
shares the input reader and recomputes the bounds by scoring complete
ordered samples. [SwitchCuts.lean](NearlyBipartiteGraphs/anc/ChapterTwo/SwitchCuts.lean)
checks the quartic estimate, the pair and averaging inequalities under
their stated hypotheses, and the final cost comparison.

[Theorem 34](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=66) gives
**$X_e<0.03999n^2$ without a prescribed coloring** for triangle-free graphs
with an independent set of size at least $0.463n$, or with
$\operatorname{Var}(d_v)+(D-11/40)^2/3\ge 3/500$, where $d_v=\deg(v)/n$
and $D$ is the mean of the $d_v$.
Run `python3 -B check_degree_cuts.py` to verify the
[independent set](NearlyBipartiteGraphs/independent_cuts.txt) and
[degree](NearlyBipartiteGraphs/variance_cuts.txt) certificates by integer
arithmetic. The [checker](NearlyBipartiteGraphs/check_degree_cuts.py)
also constructs cuts on three five-chromatic graphs. Its
`degree_cut(weights, adj, independent=None)` takes a specified independent
set for the first test and uses the degree test when the set is omitted.
[DegreeCuts.lean](NearlyBipartiteGraphs/anc/ChapterTwo/DegreeCuts.lean)
checks the weight splitting, moment identities and scalar deductions.

[Theorem 35](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=68) proves
the conjecture for triangle-free graphs with **fractional chromatic
number at most 2.7**. It allows a small weighted shortfall in the
probability that a vertex belongs to a random independent set.
Run `python3 -B check_fractional_cuts.py` to verify the
[coefficients](NearlyBipartiteGraphs/fractional_cuts.txt) on all 431
orbits and reproduce the cuts on 74 and 19 vertices.
The [checker](NearlyBipartiteGraphs/check_fractional_cuts.py) provides
`fractional_cut(weights, adj, cover=None)` for $D\le 0.3197$.
With a cover, pass pairs of independent sets and multiplicities.
Without one, it computes vertex weights from the degrees or six draws
and tests either a supplied independent set (`marker=`) or all open
neighborhoods. It returns `None` if none qualifies.

[Theorem 36](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=70)
raises the deletion allowance in Theorem 11 from 8% to **8.53%**
when the remaining graph has fractional chromatic number at most
2.5, including graphs mapping to a pentagon.
[FractionalCuts.lean](NearlyBipartiteGraphs/anc/ChapterTwo/FractionalCuts.lean)
checks the averaging, truncation and deficit estimates and the
exceptional-set inequalities under their stated hypotheses.

[Theorem 37](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=72) gives
two sufficient conditions for triangle-free graphs. Either all nonedges
have at least $0.105n$ common neighbors, or all share at least a fifth of
the union of their neighborhoods. The theorem also allows small weighted
deficits. [Proposition 38](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=74)
uses two minimum cuts on a neighborhood union to test for a cheap cut
and to find independent sets for Theorem 35.

[Theorems 39 and 40](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=75)
weight the overlap deficit by the number of paths of length three.
In a counterexample, more than `7n²/800` unordered nonedges each support
more than `n²/1000` such paths and share less than one quarter of their
neighborhood union. One can select more than `n²/680` edge-disjoint
paths on distinct qualifying pairs. With the stricter one-fifth overlap
threshold, more than `n²/17000` paths can be selected. More than
`n⁵/800000` five-cycles have a diagonal passing the quarter test.
[Theorem 41](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=80)
gives the exact minimum for blow-ups of the Mycielskian of the four-bit
graph with one size each for originals, shadows and the apex.

Run `python3 -B check_common_cuts.py` to verify the
[overlap](NearlyBipartiteGraphs/common_cuts.txt) and
[path coefficients](NearlyBipartiteGraphs/path_cuts.txt) on 700
classes with a distinguished pair and 410 classes of eight draws.
The [checker](NearlyBipartiteGraphs/check_common_cuts.py) provides
`common_cut(weights, adj)` for $D\le 0.3197$ and tests both flow networks
against exhaustive enumeration. It also compares `extend_cut` with all
extensions on six-vertex graphs and checks the 65,536 original colorings
in Theorem 41. [CommonCuts.lean](NearlyBipartiteGraphs/anc/ChapterTwo/CommonCuts.lean)
checks the expectation identities, path charges and interpolation under
the stated hypotheses.

For the stronger estimates in Theorem 40 the checker uses
[three integer certificates](NearlyBipartiteGraphs/path_packing.txt)
on 700 prefix classes and 1,897 types of nine draws. From
`NearlyBipartiteGraphs` run

```sh
c++ -std=c++17 -O3 check_path_packing.cpp -o /tmp/check-paths
/tmp/check-paths path_packing.txt
```

Append `--direct` to compare against every permutation.
[PathPacking.lean](NearlyBipartiteGraphs/anc/ChapterTwo/PathPacking.lean)
proves the scalar and summation estimates, the exchange of one path
for two, and the diagonal bound. The Python checker examines every
maximum packing on all 410 eight-vertex types.

[Theorem 42](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=81) allows
arbitrary part sizes and missing edges in the 33-vertex model.
The conjecture holds if deleting at most $3n^2/4000$ edges gives a
homomorphism to that graph. The equivalent test uses four cuts after
removing an independent set whose neighborhood is independent.
Run `python3 -B check_mycielski_cuts.py` from NearlyBipartiteGraphs
to check the [quartic certificate](NearlyBipartiteGraphs/mycielski_cuts.txt)
and the exact minimum of 1,661 edges on the six-chromatic example
with 214 vertices.

[Proposition 43](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=83)
covers all orders through 25 by sampling nine distinct vertices.
[Theorem 44](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=85) allows
two arbitrary vertices to be set aside before testing the four cuts.
The budget for deleting additional edges is $3n^2/4000$, or
$3n^2/2000$ if the two vertices are adjacent.
[ExceptionalCuts.lean](NearlyBipartiteGraphs/anc/ChapterTwo/ExceptionalCuts.lean)
checks the sampling identities, the homomorphism, and the cost estimates.
Run the integer checks from NearlyBipartiteGraphs.

~~~sh
c++ -O3 -std=c++17 check_finite_cuts.cpp -o /tmp/nbg-finite
/tmp/nbg-finite finite_cuts.txt
python3 -B check_two_vertices.py
~~~

The optional `--direct` argument after `finite_cuts.txt` compares the
grouped sums with direct summation over all $9!$ vertex orders.
The second checker also computes the exact costs of 72 and 104 edges
on the 50- and 66-vertex examples using minimum cuts.

[Theorem 45](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=87)
allows up to 6% of the vertices to be set aside before testing the
four cuts, with up to $n^2/100000$ further edge deletions. Sample one
exceptional vertex and record incidences with the entire exceptional set.
Run `python3 -B check_exceptional_cuts.py` from NearlyBipartiteGraphs
to verify the [coefficient table](NearlyBipartiteGraphs/exceptional_cuts.txt)
and the exact minimum $75k^2$ for a family of order $50k$.

[Theorem 46](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=90)
samples an ordered monochromatic edge of an optimal coloring so that
both endpoints have the prescribed vertex weights. This gives one
common flow for all pairs of neighborhoods at a weighted maximizer.
[Proposition 47](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=91)
allows a recursive cut to take part of a vertex weight. A single split
suffices. [Corollary 48](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=92)
improves the bound on the four-cycle density by more than
$12\cdot10^{-9}$ whenever the largest and smallest weighted degrees
differ by at most $0.001$. The improvement is independent of the
smallest vertex weight. Run `/tmp/check-paths --degrees degree_intervals.txt`
to verify the [three degree intervals](NearlyBipartiteGraphs/degree_intervals.txt).
Append `--direct` for a second check using all permutations.

[OptimalCuts.lean](NearlyBipartiteGraphs/anc/ChapterTwo/OptimalCuts.lean)
checks the finite optimization argument and the inequalities for adjacent
roots. [NearRegular.lean](NearlyBipartiteGraphs/anc/ChapterTwo/NearRegular.lean)
proves the degree estimates and the conversion from a common-neighbor
bound to the gain on two-edge walks. Run `python3 -B check_partial_deletion.py`
to compare the example with all 42,768 nonempty bipartite supports.

[Theorem 49](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=94)
fixes one neighborhood and sorts the remaining vertices by half
their degree minus the weight of their common neighbors with the root.
The resulting improvement exceeds $10^{-5}$ in the bound on the
four-cycle density of a weighted maximizer, without a regularity
hypothesis. [Proposition 50](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=96)
constructs arbitrarily large maximal triangle-free graphs where this
test works and every nonempty bipartite support fails the deletion test.

```sh
/tmp/check-paths --side side_cuts.txt --direct
python3 -B check_side_cuts.py
```

The first command verifies the [integer certificate](NearlyBipartiteGraphs/side_cuts.txt).
The [second](NearlyBipartiteGraphs/check_side_cuts.py) compares the
minimum with exhaustive search and constructs the example on 53,560
vertices. [SideCuts.lean](NearlyBipartiteGraphs/anc/ChapterTwo/SideCuts.lean)
and [SideGain.lean](NearlyBipartiteGraphs/anc/ChapterTwo/SideGain.lean)
prove the threshold rule and the finite inequalities used to convert
the certificate score into a gain.

[Theorem 52](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=99)
chooses edges repeatedly and gives opposite colors to the uncolored
parts of their neighborhoods. Optimizing the relative orientation of
the first two draws saves more than $n^2/400$ over a single draw
in a counterexample. [Proposition 51](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=98)
classifies the graphs with no gain from the orientation step.
[Theorems 53 and 54](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=101)
count the boundary of a pair of neighborhoods by induced paths on
four vertices. A counterexample with $m$ edges admits over $m/10$ such
paths sharing neither an edge nor an endpoint pair. For sufficiently
large orders the number exceeds $11m/50$.

[Theorem 55](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=103)
gives a fractional packing of five-cycles of size greater than
$2m/25+17n^2/5000$ with unit edge capacities in a counterexample.
This implies the edge deletion criterion in
[Corollary 56](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=105).
With unit vertex capacities a separate packing has weight greater than
$n/10$. For sufficiently large orders, edge-disjoint five-cycles cover over
half the edges, and a family of vertex-disjoint five-cycles covers over
half the vertices.

[Corollary 58](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=107)
gives five mixed vertex and edge budgets with a strict cut bound
for all densities. For example, if deleting at most $9n/50$ vertices and
$n^2/625000$ further edges destroys all five-cycles, then $X_e < 0.03999 n^2$.

[Theorem 59](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=108)
records pairs that share a neighbor in the remaining graph. Its three
budgets for $X_e\le n^2/25$ are as follows.

| Vertices removed | Additional edges removed |
| --- | --- |
| $n/5$ | $n^2/2000$ |
| $21n/100$ | $3n^2/20000$ |
| $27n/125$ | $n^2/100000$ |

[Corollary 60](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=109) applies
the last row to homomorphisms. A sufficient condition on a triangle-free
target is that the hypergraph of its five-cycles has fractional chromatic
number at most $125/98$.

```sh
/tmp/check-paths --exterior exterior_cuts.txt --direct
/tmp/check-paths --packing pentagon_packing.txt --direct
/tmp/check-paths --vertices vertex_packing.txt --direct
python3 -B check_exterior_cuts.py
python3 -B check_pentagon_deletion.py
python3 -B check_distance_cuts.py
python3 -B check_color_walks.py
```

The first three commands verify the [cut and path bounds](NearlyBipartiteGraphs/exterior_cuts.txt)
and the bounds with [edge](NearlyBipartiteGraphs/pentagon_packing.txt) or
[vertex](NearlyBipartiteGraphs/vertex_packing.txt) capacities.
The [Python check](NearlyBipartiteGraphs/check_exterior_cuts.py)
constructs deterministic cuts by conditional expectation.
[ExteriorRegular.lean](NearlyBipartiteGraphs/anc/ChapterTwo/ExteriorRegular.lean)
proves strong regularity in the reduced case.
[FirstHit.lean](NearlyBipartiteGraphs/anc/ChapterTwo/FirstHit.lean),
[FirstHitGain.lean](NearlyBipartiteGraphs/anc/ChapterTwo/FirstHitGain.lean)
and [BoundaryPaths.lean](NearlyBipartiteGraphs/anc/ChapterTwo/BoundaryPaths.lean)
cover the sequential coloring and the boundary calculation.
[RecordLoads.lean](NearlyBipartiteGraphs/anc/ChapterTwo/RecordLoads.lean)
and [TrimPacking.lean](NearlyBipartiteGraphs/anc/ChapterTwo/TrimPacking.lean)
check the load estimates and the adjustment to capacities.
[The deletion checker](NearlyBipartiteGraphs/check_pentagon_deletion.py)
verifies the [marked sample sums](NearlyBipartiteGraphs/pentagon_deletion.txt)
and includes a cut construction from a mixed deletion witness.
[PentagonWalks.lean](NearlyBipartiteGraphs/anc/ChapterTwo/PentagonWalks.lean)
and [PentagonHits.lean](NearlyBipartiteGraphs/anc/ChapterTwo/PentagonHits.lean)
prove the edge charge and the five budget implications given the lower bounds
on the ordered cycle counts.
[The two-step checker](NearlyBipartiteGraphs/check_distance_cuts.py)
verifies the [three tables](NearlyBipartiteGraphs/distance_cuts.txt)
by integer arithmetic and finds cuts when the density after the edge
deletions is at most 0.3197.
[PentagonRelation.lean](NearlyBipartiteGraphs/anc/ChapterTwo/PentagonRelation.lean)
proves the characterization by triples and its preservation under homomorphic
preimages.

[The color checker](NearlyBipartiteGraphs/check_color_walks.py)
verifies [four blocks](NearlyBipartiteGraphs/color_walks.txt) on six
colored draws and eight ordinary draws. It constructs cuts from a proper
coloring or from a split of each vertex into colored copies with a small
total weight of monochromatic edges.
[ColorWalks.lean](NearlyBipartiteGraphs/anc/ChapterTwo/ColorWalks.lean)
relates the walk counts to the squared deviations.

[Theorem 62](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=113)
tests all possible independent neighborhoods of new vertices at once.
For example, adding one vertex for each of the five stars of the Petersen
graph raises the normalized deletion cost from 0.030 to 0.032 at suitable
weights. [Theorem 63](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=114)
gives sufficient conditions for strict local maximality under simultaneous
changes in masses, adjacency and order, up to splitting twins.
[Theorem 64](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=116)
applies them to the 33-vertex Mycielskian of the Clebsch graph, at a
value of 0.037392976… below the uniform pentagon.
Run `python3 -B check_local_maximum.py` to verify the
[cut counts, independent sets and matrix inequality](NearlyBipartiteGraphs/check_local_maximum.py).
[IndependentSets.lean](NearlyBipartiteGraphs/anc/ChapterTwo/IndependentSets.lean)
checks the graph extension and its effect on the costs.
[LocalMaximum.lean](NearlyBipartiteGraphs/anc/ChapterTwo/LocalMaximum.lean)
checks finite minimax, the change of cut distribution and scalar estimates.

[Theorem 65](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=119)
allows a shadow for each of the 56 maximal independent sets of the
Clebsch graph. The bound holds if at most `n²/2500` deletions give a
map to this 73-vertex graph. Run `python3 -B check_independent_extensions.py`
to [check](NearlyBipartiteGraphs/check_independent_extensions.py)
the [quartic certificate](NearlyBipartiteGraphs/independent_extensions.txt)
and the minimum of 21,625 deletions in the 810-vertex example.
[IndependentExtension.lean](NearlyBipartiteGraphs/anc/ChapterTwo/IndependentExtension.lean)
proves the exact cut criterion at fixed shadow mass.
[RootExtension.lean](NearlyBipartiteGraphs/anc/ChapterTwo/RootExtension.lean)
checks the neighborhood and mapping rules for one and two roots.

[Theorem 66](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=121)
covers maps to a triangle-free graph with an odd cycle transversal of
size at most five. Run `python3 -B check_bipartite_remainder.py`
to [verify](NearlyBipartiteGraphs/check_bipartite_remainder.py)
the [coefficients](NearlyBipartiteGraphs/bipartite_remainder.txt)
and the 97-vertex example. The minimum cost is 312 edges.
[BipartiteRemainder.lean](NearlyBipartiteGraphs/anc/ChapterTwo/BipartiteRemainder.lean)
proves the mapping and the transfer of the weighted cut bound.

[Theorem 67](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=123)
classifies equality at the third layer. In a counterexample,
choosing three orientations saves more than $3n^2/1000$.
[Theorem 68](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=126)
raises the saving over the same one-edge cut to more than
$11n^2/2000$. It recolors by adjacency to the two ends and five
further sampled vertices. For the Clebsch graph, keeping both
neighborhoods intact costs at least 12 edges. Choosing the
cheapest available rule for each sample costs about 10.237 edges
on average. Choosing the sample as well attains the optimum of eight.

```sh
/tmp/check-paths --third third_orientations.txt --direct
/tmp/check-paths --recolor root_recoloring.txt --direct
python3 -B check_root_recoloring.py
```

The [checker](NearlyBipartiteGraphs/check_path_packing.cpp) verifies
the [42 orientation choices](NearlyBipartiteGraphs/third_orientations.txt)
and the [291 cut rules](NearlyBipartiteGraphs/root_recoloring.txt).
The [Python program](NearlyBipartiteGraphs/check_root_recoloring.py)
applies the rules and sums over all samples on small graphs.
[ThirdHit](NearlyBipartiteGraphs/anc/ChapterTwo/ThirdHit.lean),
[ThirdPentagon](NearlyBipartiteGraphs/anc/ChapterTwo/ThirdPentagon.lean)
and [RootRecoloring](NearlyBipartiteGraphs/anc/ChapterTwo/RootRecoloring.lean)
check the orientation gain, the reduced equality case and the passage
from the coefficient bounds to the expected saving.

[Theorem 69](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=128)
proves the conjectured bound when two induced bipartite subgraphs
cover at least $7/8$ of the edges or when a complete bipartite
subgraph contains at least $33\%$ of them.
[Theorem 70](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=129)
bounds the connectivity of the complement of the biclique line graph.
In a counterexample we could order the edges cyclically so that
each successive pair induces two separate edges or a four-vertex path.
[Theorem 71](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=130)
allows $\lfloor m/6\rfloor$ disjoint successive pairs to be
outer edges of induced five-vertex paths.

```sh
python3 -B check_edge_order.py
/tmp/check-paths --five five_path_packing.txt --direct
```

The [Python checker](NearlyBipartiteGraphs/check_edge_order.py)
uses [eight rules for three colors](NearlyBipartiteGraphs/three_color_deletion.txt).
The [C++ checker](NearlyBipartiteGraphs/check_path_packing.cpp)
compares two counts for all five [path inequalities](NearlyBipartiteGraphs/five_path_packing.txt).
[EdgeOrder](NearlyBipartiteGraphs/anc/ChapterTwo/EdgeOrder.lean)
and [FivePath](NearlyBipartiteGraphs/anc/ChapterTwo/FivePath.lean)
verify the sign changes and the numerical steps in the proofs.

[Theorem 72](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=133)
shows that a triangle-free graph with no induced $3K_2$ and two
anticomplete pentagons is three-colorable. Five edges between
the pentagons can be added simultaneously while preserving
both triangle-freeness and the coloring.
[Theorem 73](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=135)
proves the conjectured bound if deleting at most $10^{-5}n^2$
edges leaves no induced matching of size three. In a counterexample
three independent uniform edges would induce a matching with
probability greater than $10^{-6}$.

```sh
python3 -B check_pentagon_grid.py
/tmp/check-paths --matching induced_matching.txt --direct
```

The [grid enumeration](NearlyBipartiteGraphs/check_pentagon_grid.py)
tests all $25531$ supports and the four targets.
[PentagonBridges](NearlyBipartiteGraphs/anc/ChapterTwo/PentagonBridges.lean)
proves the extension in Lean using a separate case analysis.
[InducedMatching](NearlyBipartiteGraphs/anc/ChapterTwo/InducedMatching.lean)
proves the sampling identities and deductions from the four
[integer comparisons](NearlyBipartiteGraphs/induced_matching.txt)
checked in C++.

[Theorem 74](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=137)
forces an induced $C_5\cup K_2$ even after deleting up to
$n^2/10^5$ edges from a counterexample.
[Theorem 75](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=137)
gives a 13-vertex subdivision of $K_5$ when the graph is maximal
triangle-free. In [Theorem 76](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=139),
every counterexample of order $n\ge59$ retains a pentagon with
$\lfloor n/59\rfloor$ paths of length three per diagonal after
the same edge deletions. All internal vertices are distinct and
outside the pentagon. [Corollary 78](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=142)
counts more than $10^{-26}n^{15}$ subdivisions with all ten paths odd.

```sh
/tmp/check-paths --remote remote_pentagon.txt --direct
/tmp/check-paths --diagonals pentagon_diagonals.txt --direct
```

[RemotePentagon](NearlyBipartiteGraphs/anc/ChapterTwo/RemotePentagon.lean)
constructs the 13 vertices and the signed minor in Lean.
[MatchingReciprocals](NearlyBipartiteGraphs/anc/ChapterTwo/MatchingReciprocals.lean)
proves the bound on matchings with prescribed edges.
[DiagonalCount](NearlyBipartiteGraphs/anc/ChapterTwo/DiagonalCount.lean)
uses this bound to count the pentagons admitting the paths, given
the score estimate. The C++ checker verifies the integer sums on
all 1,897 triangle-free types of order nine.

[Theorem 79](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=144)
applies after the same edge deletions. More than 86.85% of ordered
vertex pairs are joined by a walk of length three. More than
$n^8/950$ ordered eight-tuples have this property for every pair.
For $n\ge6000$, some eight branches give a subdivision of $K_8$
with all paths of length one or three and disjoint interiors.
The corresponding sufficient orders for $K_6$ and $K_7$ are
1,220 and 1,780.

```sh
/tmp/check-paths --walks walk_moments.txt --direct
```

[WalkMoments](NearlyBipartiteGraphs/anc/ChapterTwo/WalkMoments.lean)
proves the variance identity for two trials with a shared vertex.
[WalkSelection](NearlyBipartiteGraphs/anc/ChapterTwo/WalkSelection.lean)
controls the sum of losses at each branch.
[WalkRainbow](NearlyBipartiteGraphs/anc/ChapterTwo/WalkRainbow.lean)
selects disjoint representatives from the families of middle edges.
[WalkBounds](NearlyBipartiteGraphs/anc/ChapterTwo/WalkBounds.lean)
checks the constants. The C++ checker verifies both density intervals
and the manuscript combines the groups of pairs.

The [standalone cubelike graph article](CubelikeGraphs/main.pdf) first
proves [the Erdős bound without computer assistance](CubelikeGraphs/main.pdf#page=2),
obtaining $X_e<N^2/27$. It then sharpens the bound to $N^2/32$ using
an [integer certificate](CubelikeGraphs/README.md). The [Lean development](CubelikeGraphs/anc/Cubelike.lean)
proves Theorem 1 and selected steps of Theorem 2. The article gives
a direct spectral estimate for unequal
fibers in [Corollary 8](CubelikeGraphs/main.pdf#page=8).

[Theorem 82](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=147)
proves **$X_e\le N^2/32$ for every triangle-free cubelike graph**
on $N=2^m$ vertices. A single parity check splits the vertices into
equal halves, each spanning at most $N^2/64$ edges. Equality holds
precisely for balanced blow-ups of the Clebsch graph. If
$X_e\ge(1/32-\varepsilon)N^2$ with $0\le\varepsilon\le1/4000$,
adding at most $5\varepsilon N^2$ edges gives such a blow-up.
The factor five is sharp.

[Corollary 83](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=151)
allows unequal fibers and exceptional edges. If the fractions in the
fibers are $p_x$ and at most $e n^2$ edges have a difference outside
the allowed sum-free set, $N\sum_x p_x^2+32e\le32/25$ suffices.
Every subgraph retaining at least $31N/40$ vertices satisfies the
conjecture at its own order.

[Corollary 84](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=151)
gives a test for arbitrary triangle-free graphs using random binary
labels. For a bijective labeling, a counterexample must change more
than $3N^2/500$ unordered pairs on average when all labels are
translated by the same uniform binary string.

From `NearlyBipartiteGraphs/`, check the [integer certificate](NearlyBipartiteGraphs/cubelike_cuts.txt)
with

```sh
c++ -O3 -std=c++17 check_cubelike.cpp -o /tmp/check-cubelike
/tmp/check-cubelike cubelike_cuts.txt
```

The checker classifies 2,534,530 sum-free sets in five dimensions
into 39 types. It verifies strictly negative scores on all 123,618
normalized six-dimensional cases in each of eight density intervals.
[Cubelike.lean](NearlyBipartiteGraphs/anc/ChapterTwo/Cubelike.lean)
proves the character and sampling identities, the additive extension
on dense slices and the transfer inequalities. The manuscript
connects the bit patterns to the samples and classifies the slices.

[Counterexample search](NearlyBipartiteGraphs/COUNTEREXAMPLES.md) gives the constructions,
search ranges and commands for reproducing the weighted enumeration.
Run `python3 check_counterexamples.py` for the explicit examples.

For triangle-free graphs, Theorem 11 proves the cut bound if removing at most
8% of the vertices leaves a graph mapping to a pentagon. Theorem 12 covers
graphs of any order mapping to a triangle-free graph on at most 19 vertices.
[FractionalCore.lean](NearlyBipartiteGraphs/anc/ChapterTwo/FractionalCore.lean)
checks the inequalities used in both proofs. From NearlyBipartiteGraphs,
first check the 25,379 nonbipartite targets through order 17.

```sh
c++ -std=c++17 -O3 search_bipartization.cpp -o /tmp/nbg-search
/tmp/nbg-search 5 17 /tmp/nbg-supports.txt
c++ -std=c++17 -O3 find_cut_covers.cpp -o /tmp/nbg-covers
/tmp/nbg-covers < /tmp/nbg-supports.txt > /tmp/nbg-bases.txt
python3 check_cut_covers.py /tmp/nbg-supports.txt /tmp/nbg-bases.txt
```

The remaining 3,292,527 targets use individual cut distributions, comparisons
of vertex weights and cubic polynomials. The search uses floating point and
[the verifier](NearlyBipartiteGraphs/check_target_cuts.cpp) uses integers.
Allow several GB of temporary space for the full run. For a shorter test,
replace 19 by 18 in both commands that specify an order.

~~~sh
/tmp/nbg-search --targets 19 > /tmp/nbg-targets
/tmp/nbg-covers --targets < /tmp/nbg-targets > /tmp/nbg-trees
awk '$2=="X" {print $1}' /tmp/nbg-trees > /tmp/nbg-exceptions
uv run --locked python -B find_target_cubics.py < /tmp/nbg-exceptions > /tmp/nbg-cubes
c++ -std=c++17 -O3 check_target_cuts.cpp -o /tmp/nbg-check-targets
/tmp/nbg-check-targets 19 /tmp/nbg-targets /tmp/nbg-trees /tmp/nbg-cubes
~~~

For the two circulants in Section 4.6, run the checks below.
[Counterexamples.lean](NearlyBipartiteGraphs/anc/ChapterTwo/Counterexamples.lean)
checks the fixed-order inequalities, the bounds for alternating weights and
the deductions from the matrix and coloring certificates.

```sh
python3 -B check_circulants.py
python3 -B check_five_parts.py
c++ -std=c++17 -O3 check_circulant_cuts.cpp -o /tmp/nbg-cuts
/tmp/nbg-cuts
```

Section 5 relates the entropy of the packing to rounding on a signed minor.
Theorem 16 shows that in a triangle-free counterexample every optimal cover
leaves a block of order at least eight containing an odd K₅ signed minor
after deleting unit edges and contracting zero edges. Run
`python3 -B check_block_mass.py` for the eight integer checks on component
weights. Theorem 16 also allows blocks of arbitrary order whose retained
circuits reduce to seven labels. Theorem 17 gives three bounds on the
rounding loss. In particular the loss vanishes when the retained circuits
in each block have a common vertex. Corollary 18 gives explicit sufficient
conditions for triangle-free graphs.
[BlockRounding.lean](NearlyBipartiteGraphs/anc/ChapterTwo/BlockRounding.lean)
checks the corresponding inequalities. Run `python3 -B check_block_rounding.py`
for the two-center obstruction and circulant distributions. The C++ check
above verifies the optimal edgewise probabilities for both circulants.

Theorem 19 chooses the root of a coloring by vertex weight. For graphs
mapping to the 40- or 55-vertex circulant, the cut bound holds up to
densities 0.283174 and 0.282065, respectively. The corresponding limits
on density after completing all allowed pairs are 0.286873 and 0.284213.
[RootedCuts.lean](NearlyBipartiteGraphs/anc/ChapterTwo/RootedCuts.lean)
checks the averaging, parity split and threshold comparisons. Run
`python3 -B check_rooted_cuts.py` for the eight integer certificates and
the obstruction to using a single cubic certificate on 40 vertices.

Theorem 20 gives a sufficient condition on ordinary minors by matching
colors on one or two shared vertices.
[MinorEntropy.lean](NearlyBipartiteGraphs/anc/ChapterTwo/MinorEntropy.lean)
checks the entropy and rounding calculations. Run `python3 -B check_separators.py`
for the metric polytope, marked triangles, local cut distributions and
examples showing the limits of this method.

Section 6 extends the bound to triangle-free graphs partitioned into
parts whose simple quotient is triangle-free of order at most 17.
Only parts containing an edge need the 8% mass limit. Proposition 22
counts the short paths needed in a smallest counterexample. Theorem 23
samples two vertices and raises the completed density limits for the
two circulants to 0.288886 and 0.285004. It also credits missing edges.
[PartitionCuts.lean](NearlyBipartiteGraphs/anc/ChapterTwo/PartitionCuts.lean)
checks the mass and cost inequalities. The
[Fourier notes](NearlyBipartiteGraphs/FOURIER_CUTS.md) explain the cubic
calculation. Run the following checks in `NearlyBipartiteGraphs/`.

```sh
python3 -B check_partition_cuts.py
python3 -B check_fourier_cuts.py
python3 -B check_pair_cuts.py
```

Theorem 24 constructs at most `n+3` cuts from a proper three-coloring
of a triangle-free graph. If each vertex has at least 40% of its neighbors
in each of the other two classes, one cut leaves at most `0.0398 n²`
monochromatic edges. With equal class sizes 37.5% suffices.
[ThreeColors.lean](NearlyBipartiteGraphs/anc/ChapterTwo/ThreeColors.lean)
checks the gain from recoloring, the sum over vertex pairs and the
scalar bounds. Run `python3 -B check_three_colors.py` to verify the
630 Bernstein coefficients and test the coloring procedures.

Theorem 25 extends the cut to a triangle-free graph with up to a
quarter of its vertices outside the three-colored subgraph. The three
classes must have equal size. It suffices that each vertex inside has at
least 45% of its internal neighbors in each other class and that each
outside vertex meets at most one class. The outside graph can have
arbitrarily high chromatic number.
[Attachments.lean](NearlyBipartiteGraphs/anc/ChapterTwo/Attachments.lean)
checks the cost inequalities. Run `python3 -B check_attachments.py` for
the 300 Bernstein coefficients, all 523 triangle-free extensions of a
fixed six-cycle by two labeled vertices and the 460-vertex example.

Theorem 26 samples two vertices with replacement from each class.
Under the same hypotheses the outside set may have size up to
`5n/14`. For sizes between `n/6` and `n/3` the internal neighbor
fraction can be relaxed to `3/7`. The weighted bound also permits
some neighbors in other classes.
[TwoSamples.lean](NearlyBipartiteGraphs/anc/ChapterTwo/TwoSamples.lean)
checks the edge and vertex inequalities given the polynomial bounds.
Run `python3 -B check_two_samples.py` for the 11,970 Bernstein coefficients,
1,569 weighted tests and an exact minimum of 164 deletions on a
90-vertex example. After recoloring, the function
`two_sample_cut(colors, x, adj)` returns the cost and the set of red vertices.

Theorem 28 uses the third moment of common neighbor masses in four
equal independent classes. If every vertex sees the same fixed fraction
of each other class, at most `0.03987 n²` deletions suffice. The theorem
also gives a variance bound for unequal degrees. It uses one cut per root.
[FourColors.lean](NearlyBipartiteGraphs/anc/ChapterTwo/FourColors.lean)
checks the sum-of-squares identity and scalar inequalities.
Run `python3 -B check_four_colors.py` for the 360 Bernstein coefficients,
the weighted five-vertex tests and an example with 680 vertices.
The function `four_cut(colors, x, adj)` returns a cost and a red set.

[Theorem 31](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=59) proves
**`X_e < 0.03999 n²` for every triangle-free graph admitting a proper
three-coloring into three equal classes**. No degree or neighborhood
conditions are required. The weighted version needs equal class masses.
For unequal class masses `z₁ ≥ z₂ ≥ z₃ > 0`, rescaling gives
`B_x < 0.35991 z₁ z₂`.

The function `balanced_cut(colors, x, adj)` in
[check_balanced.py](NearlyBipartiteGraphs/check_balanced.py) tries nine
cuts and then enumerates at most four ordered roots. It returns the
cost and red set. Theorems 29 and 30 describe a restricted family,
available as `restricted_cut`. Run `python3 -B check_balanced.py` to verify
the five blocks of [switch_cuts.txt](NearlyBipartiteGraphs/switch_cuts.txt)
and the thirteen blocks of [balanced_cuts.txt](NearlyBipartiteGraphs/balanced_cuts.txt)
using exact arithmetic on 307 orbits.
[SwitchCuts.lean](NearlyBipartiteGraphs/anc/ChapterTwo/SwitchCuts.lean)
checks the two rounding steps and the pair and average inequalities.
[BalancedCuts.lean](NearlyBipartiteGraphs/anc/ChapterTwo/BalancedCuts.lean)
checks the signed star inequalities, averaging and cut extraction given
the certificate bound.

[Theorem 32](NearlyBipartiteGraphs/ErdosConjecture.pdf#page=61) proves
**`X_e ≤ n²/25` for every triangle-free graph with a proper three-coloring
whose class sizes differ by at most one**. For arbitrary class masses
`z₀, z₁, z₂` of sum one, let `s` be the sum of the three squared pairwise
differences. The bound is `B_x < min(0.0401, 0.03999 + s/50)`.
For an equitable coloring with equal vertex weights, `n²s` is either
zero or two, so `25 X_e < n² + 1`. Integrality gives the claim.

Run `python3 -B check_unequal.py` to verify the eleven blocks of
[unequal_cuts.txt](NearlyBipartiteGraphs/unequal_cuts.txt).
The function `unequal_cut(colors, x, adj)` in
[check_unequal.py](NearlyBipartiteGraphs/check_unequal.py) returns
the cost and a red vertex set for any class sizes. The checker compares
the orbit expansion with direct vertex draws and tests 3,398 weighted
graphs. [SwitchCuts.lean](NearlyBipartiteGraphs/anc/ChapterTwo/SwitchCuts.lean)
checks the scaling, the sum over class pairs, the identity for `s`
and the final integer deduction.

To check the proofs with Git and elan installed, run these commands from the same directory.

```sh
cd anc
lake exe cache get
lake build
```

### Local source archives

From the repository root, rebuild the local ZIP files with the following command.
Each contains the [TeX sources and bibliography](https://info.arxiv.org/help/submit_tex.html)
and the [ancillary Lean project](https://info.arxiv.org/help/ancillary_files.html).
This step works locally and does not submit any draft.

```sh
for paper in GeometricProgressions MixedVanDerWaerdenNumbers NearlyBipartiteGraphs; do
  (
    cd "$paper" || exit 1
    zip -FS -X -r "$paper.zip" main.tex main.bbl references.bib anc -x 'anc/.lake/*' '*/.*'
  ) || exit 1
done

(
  cd CubelikeGraphs || exit 1
  zip -FS -X CubelikeGraphs.zip main.tex main.bbl references.bib \
    anc/lean-toolchain anc/lakefile.toml anc/lake-manifest.json \
    anc/*.lean anc/Cubelike/*.lean anc/check_cubelike.cpp anc/cubelike_cuts.txt
)
```

## Master's thesis

[Geometric Progressions and Nearly Bipartite Graphs in Discrete Mathematics](MasterThesis/papers/Master-Thesis.pdf)  
Hayao Suzuki, The University of Electro-Communications, 2014. Revised in 2026.

[LaTeX sources and Lean proofs](MasterThesis/)
