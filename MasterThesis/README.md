# Geometric Progressions and Nearly Bipartite Graphs in Discrete Mathematics

Hayao Suzuki, The University of Electro-Communications, Tokyo, Japan

[Read the revised thesis (PDF)](papers/Master-Thesis.pdf) · [LaTeX source](papers/Master-Thesis.tex)

The thesis was submitted on January 30, 2014. This edition, revised on December 18, 2026, incorporates corrections and stronger estimates developed during formalization. The Lean proofs correspond to the revised statements.

## Reading the proofs

| Chapter | Main results | Lean |
| --- | --- | --- |
| [1. Geometric progressions](ChapterOne.lean) | Upper asymptotic density of sets avoiding geometric progressions | [Theorem 1.4](ChapterOne/Section1_3/1_4.lean) |
| [2. Nearly bipartite graphs](ChapterTwo.lean) | Vertex and edge deletions in graphs without short odd cycles | [Theorem 2.4](ChapterTwo/Section2_2/2_4.lean), [Theorem 2.5](ChapterTwo/Section2_3/2_5.lean), [Corollary 2.9](ChapterTwo/Section2_4/2_9.lean) |

The chapter files list the imports in reading order. The formalization covers the main results and supporting arguments. Background results cited in the introduction of each chapter are outside its scope.

## Checking the proofs

With Git and elan installed, run these commands from the repository root.

```sh
cd MasterThesis
lake exe cache get
lake build
```

The project pins Lean and Mathlib to v4.36.0. To inspect the dependencies of the main results, run the following from the same directory.

```sh
lake env lean --stdin <<'LEAN'
import ChapterOne
import ChapterTwo
#print axioms MasterThesis.theorem_1_4
#print axioms MasterThesis.Layers.theorem_2_4
#print axioms MasterThesis.LowerBound.theorem_2_5
#print axioms MasterThesis.LowerBound.corollary_2_9
LEAN
```

## Building the PDF

Use a TeX installation with upLaTeX, jsbook and dvipdfmx. The compiled bibliography is included. From the repository root, run

```sh
cd MasterThesis/papers
for pass in 1 2 3; do
  uplatex -halt-on-error Master-Thesis.tex || exit 1
done
dvipdfmx Master-Thesis.dvi
```
