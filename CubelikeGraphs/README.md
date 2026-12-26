# Sharp Bipartization Bounds for Triangle-Free Cubelike Graphs

Hayao Suzuki · [Article (PDF)](main.pdf) · [LaTeX](main.tex) · [Bibliography](references.bib)

A cubelike graph joins two binary strings exactly when their XOR belongs
to a fixed set of steps. How many edges must be deleted to make a
triangle-free cubelike graph on $N$ vertices bipartite?

**Theorem 1 proves the Erdős bound without computer assistance.**
The [Fourier argument on pages 2–3](main.pdf#page=2) gives
$X_e(G)<N^2/27$, improving on the conjectured $N^2/25$ for this class.
If the step densities inside and outside the kernel of an optimal parity
cut are $\alpha$ and $\beta$, then $4X_e(G)/N^2=\alpha\le\beta(1-\beta)^2$.

**Theorem 2 gives the sharp bound.** The [Clebsch graph](main.pdf#page=3)
requires eight deletions on sixteen vertices. [Theorem 2](main.pdf#page=2)
proves $X_e(G)\le N^2/32$, with equality precisely for balanced blow-ups
of this graph. The proof uses an integer certificate in Section 4.
If at least $(1/32-\epsilon)N^2$ deletions are necessary and
$0\le\epsilon\le1/4000$, adding at most $5\epsilon N^2$ edges gives
such a blow-up. The factor five is sharp.

## Proof and verification

| Part of the article | Supporting material |
| --- | --- |
| [Optimality of parity cuts](main.pdf#page=2) | [Cubelike.lean](anc/Cubelike.lean) defines XOR on bit strings, constructs the Walsh characters and proves `parity_optimal`. |
| [The Erdős bound](main.pdf#page=3) | [Cubelike.lean](anc/Cubelike.lean) proves the density inequality in `optimal_cut_halves` and the strict bound for an optimal coloring in `erdos_bound`. |
| [Dense step sets](main.pdf#page=3) | [Core.lean](anc/Cubelike/Core.lean) proves `four_good` and `extend`, which give the additive extension of the shifts. |
| [Strict gap for degree at most $3N/10$](main.pdf#page=5) | [Integer checker](anc/check_cubelike.cpp) and [coefficient table](anc/cubelike_cuts.txt) verify the signs. The Lean theorem `certificate_cut` takes the combined negative score as a hypothesis. |
| [Equality and stability](main.pdf#page=7) | `clebsch_sharp` proves the optimum of eight edges for the 16-vertex graph. The paper handles all blow-ups and proves the optimality of the stability factor. |
| [Graphs with binary labels](main.pdf#page=8) | `fiber_bound` uses the spectral estimates proved in the text. `fiber_budget` and `translate_budget` check the two numerical criteria. |

The Lean proof of Theorem 1 starts with a finite set of XOR steps satisfying
`SumFreeSteps` in arbitrary dimension. [Steps.lean](anc/Cubelike/Steps.lean)
derives the moment identities for the two parts of the step set from
sum-freeness and the bounds on their coefficients from optimality.
[Halves.lean](anc/Cubelike/Halves.lean) proves the inequality using
the [supporting line calculation](main.pdf#page=11) for the convex function
in the paper. The proof uses no external certificate.

Theorem 2 uses a separate integer computation and Lean proofs of selected
steps. The classification of the slices, the
interpretation of the random restrictions and the completeness argument for
the enumeration are in the article. The C++ calculation runs outside Lean.

## Towards a proof of Theorem 2 without enumeration

The [research note](HandReduction.pdf) ([LaTeX](HandReduction.tex))
extends the argument of Theorem 1 and proves the strict gap in
Proposition 6 by hand for step densities
$d \le 0.156$ and $1/4 < d \le 0.30$. It suffices to handle
aperiodic maximal sum-free sets with $0.156 < d \le 1/4$ in
dimension at least seven.

[Theorem 7](HandReduction.pdf#page=6) gives an elementary proof in
dimension at most six. Outside the Clebsch equality case, the cost
is at most $3N^2/128$. The cut can depend on the six-dimensional
space. This leaves open how to obtain a single cut in higher
dimensions from those local choices. The article still uses its
integer certificate for the full result. The additional reductions
in the note have not been formalized.

## Check the integer certificate

From this directory, using GCC or Clang with signed 128-bit integers, run

```sh
c++ -std=c++17 -O3 anc/check_cubelike.cpp -o /tmp/check-cubelike
/tmp/check-cubelike anc/cubelike_cuts.txt
```

The program reconstructs 39 types from 2,534,530 sum-free subsets in five
dimensions. It checks 123,618 normalized cases in six dimensions against each
of the eight blocks. Compare the eight maxima with the [table on page 7](main.pdf#page=7).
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

[Audit.lean](anc/Audit.lean) prints the axiom dependencies of all 42
public theorems. Only `propext`, `Classical.choice` and `Quot.sound`
occur. It also checks the empty step set, a one-bit graph with two
different parity cuts, and the Clebsch densities $(1/8,1/2)$.

A fresh Mathlib installation can require several gigabytes. When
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
To build the separate research note, run
`pdflatex -no-shell-escape -halt-on-error HandReduction.tex` twice.
