# Lean proofs for the doubling diagrams and rigidity probabilities

The modules use the word and move definitions in [HardPetal](../HardPetal) and the coordinates of Section 3 and Section S3 of the [article and supplement](../../paper).

| Manuscript result | Lean declarations |
|---|---|
| The two bounds for a first decrease in Theorem 1.2 | [HardPetalReferee.lean](HardPetalReferee.lean) and [FourBounded.lean](FourBounded.lean) |
| Lemma 3.1, intersection of each closed rectangle with the fixed arc and relative PL ambient isotopy | [Geometry/Checked.lean](Geometry/Checked.lean), `manuscriptStep` and `manuscriptLemma31` |
| Global polygonal chord replacement by elementary 3D PL triangle moves and boundary-relative planar chord-to-rounding isotopy (Section S3) | [PolygonalChord.lean](PolygonalChord.lean), `polygonalChordReplace`, `globalPolygonalChordReplace`, `manuscriptGlobalChordReplace`, `chordToRounding_inj`, `chordToRounding_inside_open` and `chordToRoundingAmbient` |
| Terminal knot, rounded joins, crossing count and crossing signs | [Proofs.lean](Proofs.lean) and [CircleDomain.lean](CircleDomain.lean) |
| Traversal orders and cyclic orders of half-edges in Lemma 3.2 | [VisitOrder.lean](VisitOrder.lean) and [Ribbon.lean](Ribbon.lean) |
| Whole-pair counting, ratios and the tail estimate in Theorem 5.1 | [PairProbability.lean](PairProbability.lean), [ProbabilityBound.lean](ProbabilityBound.lean) and [SharpProbability.lean](SharpProbability.lean) |
| Counting permutations with an exchange and no modular unit gap | [ExchangeCount.lean](ExchangeCount.lean) and [Petaluma.lean](Petaluma.lean), `PetalProbability.exchangeLoss` |
| Self-contained Bonferroni circle-contraction bounds for $A_N$ and $R_N$ | [CircularGap.lean](CircularGap.lean), `gapFree_prob_approx` and `rigid_prob_approx` |
| Exact cyclic-word bridge to `HardPetal.Omega.Rigid` and full Theorem 5.1 | [PetalumaBridge.lean](PetalumaBridge.lean), `rigid_iff`, `cyclic_exchangeLoss`, `cyclic_gapFree_approx` and `cyclic_rigid_approx` |
| Finite rigidity counts at five, seven and nine petals | [RigidCounts.lean](RigidCounts.lean), `rigidSmall`, using `native_decide` |

The circle isotopy for rounding is an isotopy of embeddings, and [PolygonalChord.lean](PolygonalChord.lean) formalizes both the single-join and globally composed polygonal chord replacements of Section S3 via elementary polyhedral PL triangle moves together with the boundary-relative ambient planar isotopy inside each local square between the projected chord and $B(s)$. The proof that the signed diagram lifts to the specified braid closure uses the standard two- and three-dimensional PL sphere extension in Lemma 3.2. The article cites the minimal petal numbers of the resulting knots.

In Theorem 5.1, `exchangeLoss` bounds the fraction of permutations of $N=2m+5$ heights ($m\ge 2$) with no modular unit gap and an exchange after some height rotation. [CircularGap.lean](CircularGap.lean) proves the explicit finite Bonferroni bounds $|\mathbb{P}(A_N)-e^{-2}|\le 75/N$ and $|\mathbb{P}(R_N)-e^{-2}|\le 84/N$. [PetalumaBridge.lean](PetalumaBridge.lean) establishes the exact equivalence between the permutation model and `HardPetal.Omega.Rigid` (including dihedral reflection invariance) and lifts all three bounds through the $N$-to-$1$ quotient onto uniform cyclic words of odd length $N\ge 9$.

In [Geometry/Polyhedral.lean](Geometry/Polyhedral.lean), each coordinate is affine on each member of a finite cover by closed polyhedra. The bounding hyperplanes of all coordinates give a common subdivision. Intersecting with a locally finite cubical grid and triangulating the resulting bounded cells compatibly gives a locally finite triangulation on which the map is affine on every simplex. This applies to the inverse as well.

## Reproduction

With Lean 4.36.0 and a built mathlib checkout at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run from the repository root

```sh
./lean/HardPetalProofs/verify.sh /path/to/mathlib4
```

The script builds the required word modules from the parent Lake project, compiles the geometric and counting proofs in dependency order and prints the axiom dependencies of the selected theorems. The [build log](verification.log) records the checked declarations.
