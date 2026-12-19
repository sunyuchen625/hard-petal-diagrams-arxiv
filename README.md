# Obstructions to simplifying petal diagrams of knots

This repository accompanies the [article](paper/main.pdf) *Obstructions to simplifying petal diagrams of knots* by Yuchen Sun and Cheng Chen. The paper establishes an obstruction to shortening petal diagrams after one insertion, constructs rigid unknot diagrams of excess two at every odd size $N\ge 9$, determines the first-decrease behavior of the doubling words on two-strand torus knots, and proves finite probability bounds for rigidity in the Petaluma model ($|\mathbb{P}(R_N)-e^{-2}|\le 84/N$ and $\mathbb{P}(A_N\cap B_N)\le N(N+2)/((N-2)(N-4)(N-6))$ for all odd $N\ge 9$).

For the doubling word $L_N(j)=2j\bmod N$, every odd $N\ge 7$ is hard: a first decrease reaches at least $N+4$ petals when $N=4k+1$ ($k\ge 2$), whereas four moves reach $N-2$ petals within $N+2$ petals when $N=4k+3$ ($k\ge 1$). The excess to a minimal diagram is four for $L_9,L_{13}$ and two for $L_7,L_{11},L_{15}$.

A thirteen-petal figure-eight diagram also illustrates excess zero without a nonincreasing reduction: [FigureEight.lean](lean/HardPetal/FigureEight.lean) verifies a path within thirteen petals to the seven-petal endpoint together with full reachability and closure of Table S1, showing that every word reachable by nonincreasing moves has at least nine petals.

## Files

- [Article source](paper/main.tex) and [bibliography](paper/references.bib). The [figure check](scripts/verify_overnight_figures.py) reads both TikZ diagrams and verifies the pairings, traversal directions and signed crossings.
- [Supplementary calculations](paper/supplement.pdf) and [source](paper/supplement.tex). These contain finite reductions, the edge lists for the unknot construction and the local geometry of the doubling grid.
- Chinese edition: [article](paper/zh/main.pdf) and [supplement](paper/zh/supplement.pdf).
- [Lean formalization](lean/HardPetal). The base Lake project checks the move system, Lemma 2.1, mirror height complementation, bounded reachability, Table S1 reachability and insertion-layer counts, rigidity and five explicit reductions for the doubling words, and rigidity and reductions for the unknot family. The [proof library](lean/HardPetalProofs/README.md) checks the general first-decrease bounds for the doubling words, the return-disk isotopy in Lemma 3.1, the global polygonal chord replacement, boundary-relative planar chord-to-rounding isotopy and spatial rounding isotopy in Section S3, the regularized projection and its signed crossings, small-size rigidity counts, and Theorem 5.1 on cyclic words. The standard two- and three-dimensional PL sphere extension in Lemma 3.2, the cited external knot-theoretic results, and expository intermediate tables or inequalities whose conclusions are proved directly in Lean (the modular-sum columns of Section S2 and two auxiliary prose estimates in Section 5) are not formalized in Lean.
- [Family and probability computations](scripts/verify_all.py) and [small-word enumeration](scripts/verify_small_n.py). The latter includes the nine-petal figure-eight example. An [independent probability check](scripts/verify_overnight_petaluma.py) compares the two exchange tests and checks the finite bounds of Theorem 5.1 and the small-size counts in Section 5.
- The [manuscript check](scripts/verify_overnight_manuscript.py) replays the printed reductions, checks Tables 1 and S1–S3, enumerates the five insertion layers by orbits and verifies the exact finite rigidity counts.
- The [doubling check](scripts/verify_overnight_doubling.py) verifies full reductions for $k=1,2,3$ and initial moves for $4\le k\le40$, including the peak and the Fox determinant.
- [Verification output](paper/verification.log) and [MedJM submission files](submission/SUBMISSION_PACKAGE.md).

## Reproduction

Run from the repository root with Lean 4.36.0 and Python 3.9 or later. The geometry command takes a built mathlib checkout at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The Python scripts use the standard library and require assertions to be enabled.

```sh
(cd lean && lake build && lake env lean HardPetal/Main.lean)
./lean/HardPetalProofs/verify.sh /path/to/mathlib4
python3 -I scripts/verify_all.py
python3 -I scripts/verify_small_n.py
python3 -I scripts/verify_overnight_petaluma.py
python3 -I scripts/verify_overnight_figures.py
python3 -I scripts/verify_overnight_doubling.py
python3 -I scripts/verify_overnight_manuscript.py
(cd paper && latexmk -pdf main.tex supplement.tex)
(cd paper/zh && latexmk -g -xelatex main.tex supplement.tex)
(cd submission && latexmk -pdf initial-cover-letter.tex title-page-and-declarations.tex)
```
