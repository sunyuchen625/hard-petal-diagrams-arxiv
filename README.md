# Obstructions to simplifying petal diagrams of knots

Yuchen Sun and Cheng Chen study how many extra petals a knot diagram can require on a path to minimum petal number. The [article](paper/main.pdf) proves an obstruction to simplification after one insertion, constructs hard diagrams of the unknot at every odd size from nine onwards, and identifies hard diagrams on two-strand torus knots. For a uniform cyclic word of odd length $N\ge 9$ in the Petaluma model, the probability of rigidity differs from $e^{-2}$ by at most $84/N$, while words whose orbits admit an exchange but no deletion have probability at most $N(N+2)/((N-2)(N-4)(N-6))$. Hardness also depends on the minimum petal number of the represented knot.

The doubling word $L_N(j)=2j\bmod N$ is hard for every odd $N\ge7$. A first decrease requires at least four extra petals when $N=4k+1$, $k\ge2$. It requires exactly two when $N=4k+3$, $k\ge1$. The excess to a **minimal** diagram is four at $N=9,13$ and two at $N=7,11,15$.

A thirteen-petal figure-eight diagram has excess zero, yet every path to a minimal seven-petal diagram includes an insertion. [The Lean proof](lean/HardPetal/FigureEight.lean) verifies the path to the specified seven-petal endpoint within thirteen petals and checks every exchange and deletion successor in Table S1 of the supplement. Every word reachable along a nonincreasing path has at least nine petals.

## Files

- [Article source](paper/main.tex) and [bibliography](paper/references.bib). The [figure check](scripts/verify_overnight_figures.py) reads both TikZ diagrams and verifies the pairings, traversal directions and signed crossings.
- [Supplementary calculations](paper/supplement.pdf) and [source](paper/supplement.tex). These contain finite reductions, the edge lists for the unknot construction and the local geometry of the doubling grid.
- Chinese edition: [article](paper/zh/main.pdf) and [supplement](paper/zh/supplement.pdf).
- [Lean formalization](lean/HardPetal). The base Lake project formalizes words, moves, Lemma 2.1 (deletion characterization and cyclic even-arc forcing), mirror height complementation, bounded reachability, Table S1 reachability and insertion-layer counts, and the rigidity and reductions of the doubling and unknot families. The [geometric and probability proofs](lean/HardPetalProofs/README.md) cover the return-disk isotopy in Lemma 3.1, global polygonal chord replacement, boundary-relative planar chord-to-rounding isotopy and spatial rounding isotopy in Section S3, the regularized projection and its signed crossings, exact small-size rigidity counts and the full proof of Theorem 5.1 on cyclic words. Outside the checked Lean proofs lie the standard two- and three-dimensional PL sphere extension in Lemma 3.2, the cited external knot-theoretic results, and expository intermediate tables or inequalities where the Lean proofs establish the same conclusions directly (the modular-sum columns of Section S2 and two auxiliary prose steps in Section 5).
- [Family and probability computations](scripts/verify_all.py) and [small-word enumeration](scripts/verify_small_n.py). The latter includes the nine-petal figure-eight example. An [independent probability check](scripts/verify_overnight_petaluma.py) compares the two exchange tests and checks the finite bounds and small-size counts of Theorem 5.1.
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
(cd paper/zh && latexmk -xelatex main.tex supplement.tex)
(cd submission && latexmk -pdf initial-cover-letter.tex title-page-and-declarations.tex)
```
