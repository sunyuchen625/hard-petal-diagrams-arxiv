# Obstructions to simplifying petal diagrams of knots

Yuchen Sun and Cheng Chen

[Article](paper/main.pdf) · [Online Resource 1](paper/supplement.pdf) · [中文正文](paper/zh/main.pdf) · [中文补充](paper/zh/supplement.pdf)

How far must a petal diagram grow before it can be shortened? Start with **any** minimal petal word of length $p(K)$. At every odd size $N\ge p(K)+8$ we construct a diagram of the same knot that requires an insertion before any decrease. One insertion suffices to recover the prescribed word at peak $N+2$. The construction replaces a surviving strand of a rigid unknot diagram. Until an insertion, every exchange stays inside the replacement block. Eight is the smallest even offset that works uniformly over knots, by the unknot case.

There is also a construction for **any prescribed word** of length $n$, whether minimal or not. At every odd size $N\ge 5n+4$ a rigid word needs a peak of at least $N+4$ even to get shorter. The same peak suffices to return to the prescribed word. Replacing just $h>0$ strands meeting all traversal edges with one odd run gives the sharper sufficient threshold $n+8h$. For minimal targets the two constructions give exact excesses two and four. For the unknot both occur at every odd size from nine on. The same eight-petal offset suffices for both costs when the minimal word has no isolated chord. Counting an insertion, one exchange and a deletion as a single move lowers the least peak to the given target by exactly two for each construction.

For the doubling word $L_N(j)=2j\bmod N$, the least peak **to a first decrease** is $N+4$ for $N=4k+1$, $k\ge2$, and $N+2$ for $N=4k+3$, $k\ge1$. Seven and four moves, respectively, attain those peaks. The excess **to a minimal diagram** is four for $L_9,L_{13}$ and two for $L_7,L_{11},L_{15}$. Its general value is open. Section S1 also gives a thirteen-petal figure-eight diagram of excess zero from which no nonincreasing path reaches a minimal diagram.

In the Petaluma model, the probability that every chord meets another in every matching tends to $e^{-3}$. The probability that no shorter word is reachable under the starting cap tends to $e^{-2}$. Minimal words also qualify. Among the words that cannot be shortened within the starting cap, the probability that one vertex covers all edges with one odd run tends to $2/e$. Every such target admits both constructions at every odd size at least eight above its own. The frequency of hard words remains open.

## Finding the evidence

| Result | Paper or code |
|---|---|
| Definitions, proofs and two TikZ figures | [Main TeX](paper/main.tex), [references](paper/references.bib), [diagram check](scripts/verify_overnight_figures.py) |
| Explicit reductions, insertion layers, edge tables, geometry and probability estimates | [Supplement TeX](paper/supplement.tex), [transcript and table reader](scripts/verify_overnight_manuscript.py), [independent layers](scripts/verify_small_n.py) |
| Word obstruction, orbit bounds and finite examples | [Core Lean](lean/HardPetal), [formalization map](lean/HardPetalProofs/README.md) |
| Theorem 1.4, one insertion | [`theorem14`](lean/HardPetalProofs/BlockTheorem.lean), [`theorem14_fixed`](overnight_artifacts/lifecycle/research/fixedcut/Contracted.lean), [independent substitution test](scripts/verify_overnight_inflation.py) |
| Theorem 1.5, exact four-petal peak | [`theorem15`](lean/HardPetalProofs/ShieldTheorem.lean), [printed certificates](lean/HardPetalProofs/TriplePaths.lean), [independent paths](lean/HardPetalProofs/ShieldCertificates.lean), [`composite15`](lean/HardPetalProofs/TripleTheorem.lean), [both editions and ambient paths](scripts/verify_overnight_shields.py) |
| Matchings, doubling paths and obstructions to local recursions | [Chords](scripts/verify_overnight_chords.py), [paths](scripts/verify_overnight_peaks.py), [doubling](scripts/verify_overnight_doubling.py), [local tests](scripts/verify_overnight_local.py) |
| Cyclic probabilities and counts | [Finite bounds in Lean](overnight_artifacts/lifecycle/research/finite/FiniteTheorem.lean), [Contraction bounds](scripts/verify_overnight_petaluma.py), [switching](scripts/verify_overnight_frequency.py), [exits](scripts/verify_overnight_escape.py), [marked exchanges](scripts/verify_overnight_marked.py), [two C++ counts](scripts/verify_overnight_census.py), [independent cover counts](scripts/verify_overnight_cover.py) |

The topological interpretation uses written arguments and external knot results. Lean checks the three finite bounds of Theorem 5.1. The expansions and the covering argument use written proofs. The [proof map](lean/HardPetalProofs/README.md) identifies the exact machine-checked statements and the three finite computations that rely on Lean's compiled evaluator.

## Reproduction

Run from the repository root. The verification environment uses Linux, Lean 4.36.0, a built Mathlib checkout at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Python 3.10 and a C++ compiler. Lake requests one standard Lean worker per file. Pass `-j1` for standalone Lean invocations as shown below. Keep Python assertions enabled. For a short check of the doubling paths and both constructions, run

```sh
python3 -I scripts/verify_overnight_peaks.py
python3 -I scripts/verify_overnight_inflation.py
python3 -I scripts/verify_overnight_shields.py
```

For the 140 modules under `lean`, set `MATHLIB4_DIR` to that checkout and run

```sh
export LEAN_NUM_THREADS=1
(cd lean && lake build && lake env lean -j1 HardPetal/Main.lean && lake env leanchecker --fresh --verbose HardPetal)
./lean/HardPetalProofs/verify.sh "$MATHLIB4_DIR"
```

The [review archive](overnight_artifacts/lifecycle/reviewer/petal-review.zip) includes these modules and 29 additional Lean modules for the [fixed-cut path](overnight_artifacts/lifecycle/research/fixedcut/README.md) and the [finite probability bounds](overnight_artifacts/lifecycle/research/finite/README.md). See the [archive instructions](overnight_artifacts/lifecycle/reviewer/README.md) for a short check and for full mathematical verification without TeX. Both the archive and the full gate replay all 169 modules and compare the five layer sets in Lean, Python and C++.

Run the full gate in a clean, disposable checkout (no `lean/.lake/build`) with Git objects `39faee4` and `6cc38bd` in its history. The latter pins the mathematical sources for the review archive. GNU `sha256sum` and `cmp` are required. Set `BIRKJOUR_CLS` to the unmodified [Springer class](https://media.springer.com/full/springer-instructions-for-authors-assets/zip/814998_birkjour.zip). Use TeX Live 2026 with LuaLaTeX, Java 17 and `VERAPDF` set to the full path of the veraPDF 1.30.4 CLI. `GATE_LOG_DIR`, if supplied, should be a new directory outside the checkout. The [verification report](overnight_artifacts/03_VERIFICATION_LOG.md) lists the PDF, TeX, font and Python dependencies, resource use and individual checks.

```sh
bash scripts/verify_overnight_gate.sh
```

To rebuild just the papers and the intake forms in that environment, run

```sh
(cd paper && latexmk -g -pdf -halt-on-error main.tex supplement.tex)
(cd paper/zh && latexmk -g -xelatex -halt-on-error main.tex supplement.tex)
python3 -I scripts/embed_gb1.py
(cd submission && latexmk -g -pdf -halt-on-error initial-cover-letter.tex title-page-and-declarations.tex)
python3 -I overnight_artifacts/lifecycle/checks/packages.py "$(mktemp -d)" --same-engine --write
python3 -I overnight_artifacts/lifecycle/checks/accessible.py "$(mktemp -d)" --write
python3 -I overnight_artifacts/lifecycle/checks/merge.py overnight_artifacts/lifecycle/visual
```

The [tagged supplement](submission/ESM_1.pdf) includes MathML. The automated checks cover structure, destinations and machine-testable requirements. Reading order, pronunciation and [figure descriptions](submission/figure-alt-text.md) also require human review.

[MedJM and arXiv file guide](submission/SUBMISSION_PACKAGE.md) · [Author review](overnight_artifacts/MORNING_REPORT.md)
