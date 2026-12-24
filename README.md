# Obstructions to simplifying petal diagrams of knots

Yuchen Sun and Cheng Chen

[Article](paper/main.pdf) · [Online Resource 1](paper/supplement.pdf) · [中文正文](paper/zh/main.pdf) · [中文补充](paper/zh/supplement.pdf)

[Lean statements](lean/MedJM/Article.lean) · [Proof guide](lean/MedJM/README.md) · [Check from source](LEAN_CHECKS.md) · [Source ZIP](overnight_artifacts/medjm-lean/medjm-lean.zip)

Fix **any** minimal petal word of length $p(K)$. At every odd size $N\ge p(K)+8$ we construct a diagram of the same knot that requires an insertion before any decrease. One insertion suffices to recover the prescribed word at peak $N+2$. The construction replaces a surviving strand of a rigid unknot diagram. Until an insertion, every exchange stays inside the replacement block. Eight is the smallest even offset that works uniformly over knots, by the unknot case.

The second construction works for **any prescribed word** of length $n$. At every odd size $N\ge 5n+4$ a rigid word needs a peak of at least $N+4$ even to get shorter. The same peak suffices to return to the prescribed word. Replacing just $h>0$ strands meeting all traversal edges with one odd run gives the sharper sufficient threshold $n+8h$. For minimal targets the two constructions give exact excesses two and four. For the unknot both occur at every odd size from nine on. The same eight-petal offset suffices for both costs when the minimal word has no isolated chord. Counting an insertion, one exchange and a deletion as a single move lowers the least peak to the given target by exactly two for each construction.

For the doubling word $L_N(j)=2j\bmod N$, the least peak **to a first decrease** is $N+4$ for $N=4k+1$, $k\ge2$, and $N+2$ for $N=4k+3$, $k\ge1$. Seven and four moves, respectively, attain those peaks. The excess **to a minimal diagram** is four for $L_9,L_{13}$ and two for $L_7,L_{11},L_{15}$. Its general value is open. Section S1 also gives a thirteen-petal figure-eight diagram of excess zero from which no nonincreasing path reaches a minimal diagram.

In the Petaluma model, the probability that every chord meets another in every matching tends to $e^{-3}$. The probability that no shorter word is reachable under the starting cap tends to $e^{-2}$. Minimal words also qualify. Among the words that cannot be shortened within the starting cap, the probability that one vertex covers all edges with one odd run tends to $2/e$. Every such target admits both constructions at every odd size at least eight above its own. The frequency of hard words remains open.

## Finding the evidence

| Result | Paper or code |
|---|---|
| Definitions, proofs and two TikZ figures | [Main TeX](paper/main.tex), [references](paper/references.bib), [diagram check](scripts/verify_overnight_figures.py) |
| Explicit reductions, insertion layers, edge tables, geometry and probability estimates | [Supplement TeX](paper/supplement.tex), [transcript and table reader](scripts/verify_overnight_manuscript.py), [independent layers](scripts/verify_small_n.py) |
| Word obstruction, orbit bounds and finite examples | [Core Lean](lean/HardPetal), [formalization map](lean/MedJM/README.md), [combinatorial proofs](lean/HardPetalProofs/README.md) |
| Geometry, minima and paths | [Reading an unlabelled drawing](lean/MedJM/OutsideRead.lean), [minimum over drawings](lean/MedJM/OutsideMinimum.lean), [paths of diagrams](lean/MedJM/OutsideRoute.lean), [displaced grid and signed closed braid](lean/MedJM/WarpS3.lean) |
| Theorem 1.4, one insertion | [`theorem14`](lean/HardPetalProofs/BlockTheorem.lean), [`theorem14_fixed`](overnight_artifacts/lifecycle/research/fixedcut/Contracted.lean), [independent substitution test](scripts/verify_overnight_inflation.py) |
| [Theorem 1.5, fixed cuts and exact four-petal peak](paper/main.tex#L924-L1000) | [`theorem15`](lean/HardPetalProofs/ShieldTheorem.lean), [printed certificates](lean/HardPetalProofs/TriplePaths.lean), [independent paths](lean/HardPetalProofs/ShieldCertificates.lean), [`composite15`](lean/HardPetalProofs/TripleTheorem.lean), [both editions and ambient paths](scripts/verify_overnight_shields.py) |
| Matchings, doubling paths and obstructions to local recursions | [Chords](scripts/verify_overnight_chords.py), [paths](scripts/verify_overnight_peaks.py), [doubling](scripts/verify_overnight_doubling.py), [local tests](scripts/verify_overnight_local.py) |
| [Cyclic probabilities and counts](paper/main.tex#L1008-L1245) | [Theorem 5.1](lean/MedJM/CoverPaths.lean), [all rows of Table S4](lean/MedJM/FrequencyStatement.lean), [finite bounds in Lean](overnight_artifacts/lifecycle/research/finite/FiniteTheorem.lean), [Contraction bounds](scripts/verify_overnight_petaluma.py), [switching](scripts/verify_overnight_frequency.py), [exits](scripts/verify_overnight_escape.py), [marked exchanges](scripts/verify_overnight_marked.py), [two C++ counts](scripts/verify_overnight_census.py), [independent cover counts](scripts/verify_overnight_cover.py) |

## Verifying the mathematics

The [numbered interfaces](lean/MedJM/Article.lean) cover all six theorems and seven lemmas. [The proof guide](lean/MedJM/README.md) relates them to both editions and to S1–S4. After [preparing Mathlib](LEAN_CHECKS.md), run the following from the repository root.

```sh
python3 -I lean/check-medjm.py "$MATHLIB4_DIR" --article --history --fresh --jobs 5 --keep --out "$PWD/checked-report"
```

The run compares the TeX inputs, builds all project modules from source, checks declaration-level axiom dependencies, traces selected proof terms and performs a fresh kernel replay. For the current text-only revision, [compare the source bundle](scripts/verify_medjm_revision.py) against the last full kernel replay. See the [verification record](overnight_artifacts/medjm-lean/publication/revision.md). The finite layer proofs use kernel-checked data. For example, [FigureEightLayers](lean/HardPetal/FigureEightLayers.lean) relates the original five worklists to the five certified tables.

The geometry includes PL ambient motions of actual curves. In Lemma 3.2 both the paper and Lean undo the displacement and turn the grid into a signed closed braid. [A separate check](scripts/verify_lemma32.py) traces the archived proof dependencies and tests the grid reading for both signs through $k=512$. Theorem 5.1 includes all four asymptotic formulas and the three finite estimates. The cited general existence of petal diagrams, completeness of the moves, and general results on torus-knot petal numbers remain external. [The connectivity hypothesis](lean/MedJM/TrailConnection.lean) is explicit in the part of Theorem 1.2 that uses it.

## Publication files

[MedJM file guide](submission/SUBMISSION_PACKAGE.md) · [Lean verification report](overnight_artifacts/medjm-lean/REPORT.md)

The [tagged supplement](submission/ESM_1.pdf) includes MathML. Automated checks cover structure, destinations and machine-testable requirements. Reading order, pronunciation and [figure descriptions](submission/figure-alt-text.md) also require human review.
