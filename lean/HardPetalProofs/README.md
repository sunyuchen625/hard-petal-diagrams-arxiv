# Proof map

The [article](../../paper/main.pdf) and [supplement](../../paper/supplement.pdf) use cyclic words. The core library models them by lists of natural numbers. [Moves](../HardPetal/Moves.lean) gives cyclic recutting, height rotation, simultaneous reversal, exchange, deletion and insertion. [Nonincreasing](../HardPetal/Nonincreasing.lean) counts insertions and [InsertionPeak](../HardPetal/InsertionPeak.lean) minimizes the cap for reaching a *specified length*. Determining the minimum petal number of a knot requires a separate topological argument.

| Manuscript | Where to start |
|---|---|
| Theorem 1.1 and Lemmas 2.1–2.3 | [Lemma21](../HardPetal/Lemma21.lean), [Obstruction](../HardPetal/Obstruction.lean), [GapReturn](GapReturn.lean) `return_iff`, [ChordRuns](ChordRuns.lean) `tests_iff`, [ChordOrbit](ChordOrbit.lean) `closure_iff_orbit`, [ChordLock](ChordLock.lean) `first_peak`, `both_nine` |
| Theorem 1.2, first decrease and larger strides | [HardPetalReferee](HardPetalReferee.lean), [FourBounded](FourBounded.lean) `fourFirstDecreaseIff`, [SevenMoves](SevenMoves.lean) `firstDecreaseIff`, [ChordStride](ChordStride.lean) `stride_peak` |
| Lemma 3.1 | [Geometry/Checked](Geometry/Checked.lean) `manuscriptStep`, `manuscriptLemma31` for each return disk, its intersection with the fixed arc and the relative PL moves |
| Lemma 3.2 and S3, geometry | [PolygonalChord](PolygonalChord.lean) `manuscriptGlobalChordReplace`, `chordToRoundingAmbient`, [CircleDomain](CircleDomain.lean), [Proofs](Proofs.lean) for the rounded projection, crossings and signs |
| Lemma 3.2 and S3, combinatorics and local extension | [VisitOrder](VisitOrder.lean), [Ribbon](Ribbon.lean), [RibbonCells](RibbonCells.lean) `identified`, [RibbonFaces](RibbonFaces.lean) `polygon_faces`, [ConePieces](ConePieces.lean), [ConeIsotopy](ConeIsotopy.lean) `jointly_PL`, `seam` |
| Theorem 1.3 and S2 | [OmegaSpectrum](../HardPetal/OmegaSpectrum.lean) `peak_to_zero`, `excess_two`, `min_insertions`, [Residues](Residues.lean) `plus_edge_sum`, `minus_edge_sum`, [Exceptional](Exceptional.lean) for the remaining candidates and blockers, [RigidCounts](RigidCounts.lean) `all_hosts_rigid` |
| Theorem 1.4 and Lemma 4.2 | [BlockLock](BlockLock.lean) `preserve`, [BlockInflate](BlockInflate.lean) `at_height`, [BlockEnds](BlockEnds.lean) and [BlockShort](BlockShort.lean) for the marked strand, [BlockTheorem](BlockTheorem.lean) `theorem14` |
| Theorem 1.5 and S1, fixed cuts | [ShieldEdges](ShieldEdges.lean), [ShieldCover](ShieldCover.lean), [ShieldCertificates](ShieldCertificates.lean), [ShieldTheorem](ShieldTheorem.lean) `cover_bound`, `theorem15`, `both_unknot` |
| Section 4 and S1, counting an insertion, one exchange and a deletion as a single move | [TripleMove](TripleMove.lean) `Once`, `Enlarged`, [TriplePaths](TriplePaths.lean) `short_relative`, [TripleTheorem](TripleTheorem.lean) `composite_cover`, `composite15` |
| S1 | [FigureEight](../HardPetal/FigureEight.lean), [InsertionCounts](../HardPetal/InsertionCounts.lean), [FigureEightLayers](../HardPetal/FigureEightLayers.lean) and [FigureEightCounts](../HardPetal/FigureEightCounts.lean) for reachability and closure, the exact layers and minimum insertion counts |
| Theorem 5.1, short exchanges and S4 | [ShortExchange](ShortExchange.lean) `cyclic_shortAt`, [PairProbability](PairProbability.lean), [ProbabilityBound](ProbabilityBound.lean), [SharpProbability](SharpProbability.lean), [ExchangeCount](ExchangeCount.lean) and [Petaluma](Petaluma.lean) `exchangeLoss` |
| S4, contraction and the cyclic quotient | [CircularGap](CircularGap.lean) and [PetalumaBridge](PetalumaBridge.lean) `rigid_iff`, `cyclic_exchangeLoss`, `cyclic_gapFree_approx`, `cyclic_rigid_approx`, with [FiniteEstimates](FiniteEstimates.lean) for intermediate inequalities |
| S4, small counts | [SmallCensus](SmallCensus.lean) `counts5`, `counts7`, `counts9`, [RigidCounts](RigidCounts.lean) `rigid_eq_tally`, `rigidSmall` |

## Scope of the formal statements

- For Theorem 1.4, `Safe p` says that no shorter word is reachable within the original cap. A minimal word satisfies it because the moves preserve the knot. The formal conclusion specifies the constructed word, its size, a lower bound for *all* shorter targets and a one-insertion path to the exact input list. It also covers the one-letter case. The Lean path uses height rotations in the displayed cut of the host. The written proof gives an additional choice of initial height cut for which the path needs no rotations. The [fixed-cut test](../../scripts/verify_overnight_inflation.py) replays both versions.
- Theorem 1.5 assumes only a petal word, odd size $N$ and $5n+4\le N$. The more general bound takes a nonempty list of heights covering all edges with one odd run. The paper's $G_d$ are `HardPetal.Shield.W9` through `W15` for odd $d$. Kernel reduction checks the four finite certificates. The resulting `Plain` path uses cyclic readings and the three petal moves. Its target is the given list. The lower bound applies to all shorter lists in the full move system and requires at least two insertions. The [independent reader](../../scripts/verify_overnight_shields.py) also checks the first decrease after exactly two insertions in each block path. The interpretation as knot excess four requires minimality of the target.
- For Theorem 1.5, `composite15` supplies a single witness for both move systems. Its path to the target uses a single triple under the reduced cap. The lower bound even allows arbitrary steps that expand within two extra petals. The four printed paths in `TriplePaths` consist of 47 operations in all. The alternative certificates in `ShieldCertificates` have 49. The fixed-cut and composite refinements of Theorem 1.4 remain written arguments with independent finite tests.
- The geometric modules use finite covers by closed polyhedra with affine pieces. [Geometry/Polyhedral](Geometry/Polyhedral.lean) gives the convention. The square-coordinate cone proof assumes mutually inverse boundary-fixing maps with the given piecewise affine data. The global PL sphere extension, matching the lifts, braid identification, larger-step braid calculation and external knot results are written arguments.
- For $N\ge9$ odd, the unconditional probability bounds in Lean are $F_N$, $75/N$ and $84/N$, with $F_N=N(N+2)/((N-2)(N-4)(N-6))$. The improved finite bounds have some verified arithmetic and a conditional combination lemma. The matching and switching estimates themselves and the asymptotic expansions are proved in the paper. The last two rows of Table S4 are independent computations.
- Three uses of `native_decide` in [FigureEightLayers](../HardPetal/FigureEightLayers.lean) rely on the compiled evaluator. They concern the finite layer checks. The 120 buckets in [SmallCensus](SmallCensus.lean) instead use kernel reduction. The [axiom inventory](../../overnight_artifacts/03_VERIFICATION_LOG.md) lists the transitive dependencies. Kernel replay accepts axiom declarations, including those generated by native evaluation.

## Reproduction

With Lean 4.36.0 and a built Mathlib checkout at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run from the repository root

```sh
export LEAN_NUM_THREADS=1
./lean/HardPetalProofs/verify.sh "$MATHLIB4_DIR"
```

The script builds the required word modules, checks the [unit list](units.txt), then compiles the proofs in a fresh directory. Its last line gives that directory. For the complete replay and source checks see the [repository instructions](../../README.md).
