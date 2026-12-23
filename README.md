# Papers

## Article drafts

| Article | Manuscript | Bibliography | Lean 4 |
| --- | --- | --- | --- |
| Improved Upper Density Bounds for Sets Avoiding *k*-Term Geometric Progressions | [PDF](GeometricProgressions/main.pdf) · [LaTeX](GeometricProgressions/main.tex) | [BibTeX](GeometricProgressions/references.bib) | [Density bounds](GeometricProgressions/anc/ChapterOne/Smooth/UpperDensity.lean) · [Prime extension](GeometricProgressions/anc/ChapterOne/Smooth/Support.lean) · [Limits](GeometricProgressions/anc/ChapterOne/Smooth/MixedLimit.lean) |
| A Divisor Criterion for Mixed van der Waerden Numbers | [PDF](MixedVanDerWaerdenNumbers/main.pdf) · [LaTeX](MixedVanDerWaerdenNumbers/main.tex) | [BibTeX](MixedVanDerWaerdenNumbers/references.bib) | [MixedVanDerWaerden](MixedVanDerWaerdenNumbers/anc/MixedVanDerWaerden.lean) |
| Making Graphs without Short Odd Cycles Bipartite | [PDF](NearlyBipartiteGraphs/main.pdf) · [LaTeX](NearlyBipartiteGraphs/main.tex) | [BibTeX](NearlyBipartiteGraphs/references.bib) | [ChapterTwo](NearlyBipartiteGraphs/anc/ChapterTwo.lean) |
| Cuts and odd-cycle packings in Erdős’s bipartization conjecture | [PDF](NearlyBipartiteGraphs/ErdosConjecture.pdf) · [LaTeX](NearlyBipartiteGraphs/ErdosConjecture.tex) | [BibTeX](NearlyBipartiteGraphs/references.bib) | [Entropy](NearlyBipartiteGraphs/anc/ChapterTwo/CycleEntropy.lean) · [Rounding](NearlyBipartiteGraphs/anc/ChapterTwo/PowerCut.lean) · [Four points](NearlyBipartiteGraphs/anc/ChapterTwo/FourPoints.lean) · [Endpoint allocation](NearlyBipartiteGraphs/anc/ChapterTwo/EndpointBudget.lean) · [Cycle weights and cuts](NearlyBipartiteGraphs/anc/ChapterTwo/WalkCover.lean) · [Small packings](NearlyBipartiteGraphs/anc/ChapterTwo/FlowRounding.lean) |

Each directory is self-contained. The manuscripts named `main.tex` print the principal Lean proofs using
[Lean's listings approach](https://lean-lang.org/documentation/latex-syntax-highlighting/).
The full project in `anc/` includes the supporting lemmas. The two thesis chapters
retain their theorem numbering. If a proof changes, update the corresponding listing in
`main.tex` and its source link.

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
with unit capacities divided by `n²/g²`. The cut bound holds when `p ≤ 3/20`,
or when `g ≥ 7` and `p ≥ 1 − 1/(20g)`. Theorem 10 averages metric balls over
packed cycles to extend the first range to `p ≤ 1/6` for `g ≥ 31` and
`p ≤ 1/5` for `g ≥ 201`.

The first command reproduces the integer certificate in Appendix A.5. The other
commands independently check five-vertex signed graphs, the cycle weights and
colorings of Lemma 6 and Appendix B, and the two formulas for the average in Theorem 10.

```sh
python3 check_four_points.py
python3 check_square_packing.py
python3 check_walk_cover.py
python3 check_flow_rounding.py
```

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
```

## Master's thesis

[Geometric Progressions and Nearly Bipartite Graphs in Discrete Mathematics](MasterThesis/papers/Master-Thesis.pdf)  
Hayao Suzuki, The University of Electro-Communications, 2014. Revised in 2026.

[LaTeX sources and Lean proofs](MasterThesis/)
