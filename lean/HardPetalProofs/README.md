# Lean proofs for the doubling diagrams and rigidity probabilities

The modules use the word and move definitions in [HardPetal](../HardPetal) and the coordinates of Section 3 and Section S5 of the [article and supplement](../../paper).

| Manuscript result | Lean declarations |
|---|---|
| The two bounds for a first decrease in Theorem 1.2 | [HardPetalReferee.lean](HardPetalReferee.lean) and [FourBounded.lean](FourBounded.lean) |
| Lemma 3.1, intersection of each closed rectangle with the fixed arc and relative PL ambient isotopy | [Geometry/Checked.lean](Geometry/Checked.lean), `manuscriptStep` and `manuscriptLemma31` |
| Terminal knot, rounded joins, crossing count and crossing signs | [Proofs.lean](Proofs.lean) and [CircleDomain.lean](CircleDomain.lean) |
| Traversal orders and cyclic orders of half-edges in Lemma 3.2 | [VisitOrder.lean](VisitOrder.lean) and [Ribbon.lean](Ribbon.lean) |
| Whole-pair counting, ratios and the tail estimate in Theorem 5.1 | [PairProbability.lean](PairProbability.lean), [ProbabilityBound.lean](ProbabilityBound.lean) and [SharpProbability.lean](SharpProbability.lean) |
| Counting permutations with an exchange and no modular unit gap | [ExchangeCount.lean](ExchangeCount.lean) and [Petaluma.lean](Petaluma.lean), `PetalProbability.exchangeLoss` |
| Finite rigidity counts at five, seven and nine petals | [RigidCounts.lean](RigidCounts.lean), `rigidSmall`, using `native_decide` |

The circle isotopy for rounding is an isotopy of embeddings. Section S5 also gives a polygonal representative by elementary triangle moves. The proof that the signed diagram lifts to the specified braid closure uses the sphere argument in Lemma 3.2. The article identifies the knots and gives the cited minimal petal numbers.

In Theorem 5.1, `exchangeLoss` bounds the fraction of permutations of $N=2m+5$ heights, $m\ge 2$, with no modular unit gap and an exchange after some height rotation. The permutation model reads the pairs at offsets $1+2i,2+2i$ from the basepoint. The proof counts the admissible assignments and eliminates the length-three case by exhibiting a length-one exchange. The reduction to rotations, the passage from linear to cyclic words and the asymptotic estimates are given in the article.

In [Geometry/Polyhedral.lean](Geometry/Polyhedral.lean), each coordinate is affine on each member of a finite cover by closed polyhedra. The bounding hyperplanes of all coordinates give a common subdivision. Intersecting with a locally finite cubical grid and triangulating the resulting bounded cells compatibly gives a locally finite triangulation on which the map is affine on every simplex. This applies to the inverse as well.

## Reproduction

With Lean 4.36.0 and a built mathlib checkout at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run from the repository root

```sh
./lean/HardPetalProofs/verify.sh /path/to/mathlib4
```

The script builds the required word modules from the parent Lake project, compiles the geometric and counting proofs in dependency order and prints the axiom dependencies of the selected theorems. The [build log](verification.log) records the checked declarations.
