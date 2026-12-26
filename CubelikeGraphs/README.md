# Sharp Bipartization Bounds for Triangle-Free Cubelike Graphs

Hayao Suzuki · [Article (PDF)](main.pdf) · [LaTeX](main.tex) · [Bibliography](references.bib)

A cubelike graph joins two binary strings exactly when their XOR belongs
to a fixed set of steps. [Theorem 1](main.pdf#page=1) proves that every
triangle-free cubelike graph on $N$ vertices has a bipartizing set of
at most $N^2/32$ edges. Equality holds precisely for balanced blow-ups
of the Clebsch graph.

If at least $(1/32-\epsilon)N^2$ edges must be deleted and
$0\le\epsilon\le1/4000$, adding at most $5\epsilon N^2$ edges gives
such a blow-up. The factor five is sharp.

## Proof and verification

| Part of the article | Supporting material |
| --- | --- |
| [Optimality of parity cuts](main.pdf#page=2) | [Cubelike.lean](anc/Cubelike.lean) defines XOR on bit strings, constructs the Walsh characters and proves `parity_optimal`. |
| [Dense step sets](main.pdf#page=3) | [Core.lean](anc/Cubelike/Core.lean) proves `four_good` and `extend`, which give the additive extension of the shifts. |
| [Strict gap for degree at most $3N/10$](main.pdf#page=4) | [Integer checker](anc/check_cubelike.cpp) and [coefficient table](anc/cubelike_cuts.txt) verify the signs. The Lean theorem `certificate_cut` takes the combined negative score as a hypothesis. |
| [Equality and stability](main.pdf#page=6) | `clebsch_sharp` proves the optimum of eight edges for the 16-vertex graph. The paper handles all blow-ups and proves the optimality of the stability factor. |
| [Graphs with binary labels](main.pdf#page=7) | `fiber_bound` uses the spectral estimates proved in the text. `fiber_budget` and `translate_budget` check the two numerical criteria. |

The proof combines a mathematical argument, a separate integer computation
and Lean proofs of selected steps. The classification of the slices, the
interpretation of the random restrictions and the completeness argument for
the enumeration are in the article. The C++ calculation runs outside Lean.

## Check the integer certificate

From this directory, using GCC or Clang with signed 128-bit integers, run

```sh
c++ -std=c++17 -O3 anc/check_cubelike.cpp -o /tmp/check-cubelike
/tmp/check-cubelike anc/cubelike_cuts.txt
```

The program reconstructs 39 types from 2,534,530 sum-free subsets in five
dimensions. It checks 123,618 normalized cases in six dimensions against each
of the eight blocks. Compare the eight maxima with the [table on page 6](main.pdf#page=6).
A nonnegative score or an invalid certificate makes the program exit with
failure. No optimization software is needed.

## Check the Lean proofs

The project pins the toolchain in [lean-toolchain](anc/lean-toolchain)
and its dependencies in [lake-manifest.json](anc/lake-manifest.json).
Run the following from this directory with elan and Git available.

```sh
cd anc
lake build
lake env lean Audit.lean
```

[Audit.lean](anc/Audit.lean) prints the axiom dependencies of all 33
public theorems. Only `propext`, `Classical.choice` and `Quot.sound`
occur. A fresh Mathlib installation can require several gigabytes. When
using an existing installation with the same manifest revisions, reuse its
package cache. The source archive excludes `.lake/`.

## Build the article

From the directory containing `main.tex`, run

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
bibtex main
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

The generated [main.bbl](main.bbl) is included. The printed Lean proofs in
Appendix A are excerpts from [Cubelike.lean](anc/Cubelike.lean).
