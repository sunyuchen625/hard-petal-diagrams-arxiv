# A proof guide for *Obstructions to simplifying petal diagrams of knots*

Start with [the thirteen statements](Article.lean) and the [instructions for a clean run](../../LEAN_CHECKS.md). The [reader's guide](../Guide.lean.in) can be checked against the same import. The main questions for a reader are what counts as a path, which minimum occurs in a claim, and which knot the path represents.

```sh
python3 -I lean/check-medjm.py "$MATHLIB4_DIR" --article --history --fresh --jobs 5 --keep --out "$PWD/checked-report"
```

For a source distribution with exactly the required inputs, see [medjm-lean.zip](../../overnight_artifacts/medjm-lean/medjm-lean.zip). It includes the instructions and the four TeX inputs. The [recorded run](../../overnight_artifacts/medjm-lean/REPORT.md) lists the checks and the remaining mathematical inputs. On the recorded CPU run, with Mathlib ready, the full command took 65 minutes and 27 seconds including 37 minutes and 44 seconds for fresh replay. The short query below took about nine seconds using the retained objects. A plain Lake build from `lean/` only builds the standalone library.

## Numbered statements

The output links below go straight to Lean's printed type and axiom list for each result. For a short first reading, see the [sample query](../../overnight_artifacts/medjm-lean/verification/Query.lean) and its [output](../../overnight_artifacts/medjm-lean/verification/query.log). Theorem 1.2 illustrates why both matter. Its type displays a conditional assertion about paths to shortest representatives. The hypothesis of that implication will never appear as an axiom.

Links on the left open the English statement. The second column gives line numbers in [the Chinese text](../../paper/zh/main.tex). Each name in the third column is under `HardPetal.Article`. Other `HardPetal` prefixes are generally omitted below. [Claims.tsv](../Claims.tsv) records both texts and the full names of related results. After a run, consult `links.tsv` to distinguish references in a proof term from other proofs of related claims.

| English article | Chinese lines | Lean entry | What to inspect |
|---|---|---|---|
| [1.1](../../paper/main.tex#L125-L130) | 66–71 | [theorem11](Article.lean#L30) · [output](../../overnight_artifacts/medjm-lean/verification/Statements.log#L2329-L2337) | Universal over paths to **any** shorter word. The second bound needs the extra exchange exclusion and length at least five. |
| [1.2](../../paper/main.tex#L142-L154) | 77–92 | [theorem12](Article.lean#L40) · [output](../../overnight_artifacts/medjm-lean/verification/Statements.log#L2338-L2373) | Rigidity, both chiralities, nonminimality for $N≥7$, the two optimal first descents with seven or four moves, and the five exact excesses. The separate existence conjunct uses `Connection`. |
| [1.3](../../paper/main.tex#L168-L173) | 98–103 | [theorem13](Article.lean#L69) · [output](../../overnight_artifacts/medjm-lean/verification/Statements.log#L2374-L2392) | The odd threshold in both directions, rigidity of the witnesses and a single path realizing both optima. The geometric version is [spectrum](OutsideMinimum.lean). |
| [1.4](../../paper/main.tex#L179-L184) | 107–110 | [theorem14](Article.lean#L79) · [output](../../overnight_artifacts/medjm-lean/verification/Statements.log#L2393-L2408) | The premise quantifies over every representative of the same spherical knot. The path ends at the prescribed list with one insertion and peak $N+2$. |
| [1.5](../../paper/main.tex#L192-L197) | 114–117 | [theorem15](Article.lean#L88) · [output](../../overnight_artifacts/medjm-lean/verification/Statements.log#L2409-L2422) | An arbitrary valid target suffices at every odd $N≥5n+4$. The path has peak $N+4$. The exact excess conclusion uses minimality. |
| [2.1](../../paper/main.tex#L244-L254) | 134–139 | [lemma21](Article.lean#L98) · [output](../../overnight_artifacts/medjm-lean/verification/Statements.log#L2423-L2472) | Modular unit gaps, the two parities, all entries of the even arc, their pairing and their height intervals. [ExchangeFull](ExchangeFull.lean) starts at a legal exchange. |
| [2.2](../../paper/main.tex#L275-L279) | 145–150 | [lemma22](Article.lean#L130) · [output](../../overnight_artifacts/medjm-lean/verification/Statements.log#L2473-L2475) | [Both directions](../HardPetalProofs/GapReturn.lean) with dihedral closure before and after insertion. |
| [2.3](../../paper/main.tex#L355-L360) | 201–204 | [lemma23](Article.lean#L134) · [output](../../overnight_artifacts/medjm-lean/verification/Statements.log#L2476-L2483) | The isolated chord criterion includes the converse with an insertion into the actual starting word. |
| [3.1](../../paper/main.tex#L523-L530) | 298–303 | [lemma31](Article.lean#L146) · [output](../../overnight_artifacts/medjm-lean/verification/Statements.log#L2484-L2510) | Relative PL motion and its inverse, the column and row endpoints, and [heights along all four arms](ReturnArms.lean), including the bottom connector. |
| [3.2](../../paper/main.tex#L643-L646) | 383–388 | [lemma32](Article.lean#L174) · [output](../../overnight_artifacts/medjm-lean/verification/Statements.log#L2511-L2517) | The displaced set and the signed closed two-braid are related by PL ambient motions. The proof in Lean takes the route described below. |
| [4.1](../../paper/main.tex#L816-L823) | 471–476 | [lemma41](Article.lean#L187) · [output](../../overnight_artifacts/medjm-lean/verification/Statements.log#L2518-L2525) | Equivalence to the rows in the two blocks, including the exceptional ranges. [The table data](PrintedPairs.lean) also identify the witnesses. |
| [4.2](../../paper/main.tex#L909-L913) | 522–525 | [lemma42](Article.lean#L194) · [output](../../overnight_artifacts/medjm-lean/verification/Statements.log#L2526-L2534) | Minimality of the inserted word forces an insertion on any descent. Rigidity passes to the inflated word under the stated rigidity hypothesis. |
| [5.1](../../paper/main.tex#L1047-L1063) | 559–576 | [theorem51](Article.lean#L207) · [output](../../overnight_artifacts/medjm-lean/verification/Statements.log#L2535-L2569) | Four asymptotic formulas and three finite inequalities on the same cyclic probability space. [CoverPaths](CoverPaths.lean) uses the move events and actual paths. |

## How to read the geometry and the minima

**A drawing.** [OutsideDiagram](OutsideDiagram.lean) takes the incident spatial segments, the simple exterior polygonal chains in projection, and the order of the visits along the knot. The heights are distinct. Through the multiple point the projected germs are straight and transverse. The one-petal case uses [a simple polygon](RoofLoop.lean). For a multiple crossing, `Unnested` puts every point of each other loop, away from the center, in an unbounded connected subset of the planar complement of the given loop.

[OutsideJump](OutsideJump.lean) accounts for both endpoints of a ray crossing, including vertical segments. [OutsideRegions](OutsideRegions.lean) sums over a chain. In a closed polygon the endpoint contributions cancel, and the sum vanishes on the unbounded region. [OutsideSector](OutsideSector.lean) compares two opposite short rays. This forces consecutive petal rays, and [OutsideTurns](OutsideTurns.lean) gives one consistent sense of travel. [OutsideReturn](OutsideReturn.lean) changes the parametrization when necessary. [OutsideRead](OutsideRead.lean) recovers the ranked word and gives a PL ambient motion to its canonical curve. Conversely [OutsideStandard](OutsideStandard.lean) verifies global nonnesting of the canonical drawings. In particular the definition of a drawing contains no preassigned word, chosen slope chart, filling disks, or knot equivalence.

**A path.** [TrailPath](TrailPath.lean) records every intermediate list and the operations. A cyclic recut has zero cost. A deletion across the cut incorporates the two recuts. The ordinary paths use only insertion, exchange and deletion up to cuts. [TrailMinimum](TrailMinimum.lean) proves attainment of the maximum, and [TrailConcat](TrailConcat.lean) splits at the first decrease. [OutsideRoute](OutsideRoute.lean) realizes the entire path by diagrams, with an ambient motion at every step. A final redrawing may keep the exact same word.

**A minimum.** [SpaceLevel](SpaceLevel.lean) and [SpaceCommon](SpaceCommon.lean) use the boundary of a four-dimensional cube as a polyhedral three-sphere. The space-time map preserves the time coordinate. Both directions are PL. The sphere motion can move points outside the coordinate patch. The relation is stable under increasing the radius. [SpaceNumber](SpaceNumber.lean) minimizes over all words of the spherical class. [OutsideMinimum](OutsideMinimum.lean) identifies the result with the least number of petals among actual drawings. [SpaceExcess](SpaceExcess.lean) minimizes the peak once a path to a minimum exists. There is no default value for the empty family of paths.

**Detecting shorter representatives.** The small lower bounds use an invariant of the actual knot complement. [SpaceShell](SpaceShell.lean) and the sphere comparison relate the tests on different charts. [AngularAtlas](AngularAtlas.lean) proves both directions between the complement tests and finite cyclic equations. [AffineCriterion](AffineCriterion.lean) specializes them to affine group tests. [SpaceDoubling](SpaceDoubling.lean), [SpaceCosts](SpaceCosts.lean) and [SpaceFirst](SpaceFirst.lean) use the resulting bounds. [DrawingFigureKnot](DrawingFigureKnot.lean) relates all five figure-eight examples to the same explicit three-braid closure.

**The doubled grid.** The [relative return moves](../HardPetalProofs/Geometry/Checked.lean) fix the static part. [WarpLemma](WarpLemma.lean) reverses the displacement and moves the grid into braid position. [WarpS3](WarpS3.lean) supplies the polyhedral sphere version. [TorusIdentification](TorusIdentification.lean) identifies the signed two-braid in an embedded solid torus and checks the winding in both coordinates. The constant speed comparison there is an intrinsic torus isotopy. The ambient PL assertion for the grid uses the explicit closed braid. For more strands, [StrandSteps](StrandSteps.lean) proves the power of the signed braid word and the geometric identification. [StrandUse](StrandUse.lean) isolates the cited upper bound for the positive torus knot.

## Further claims in the article and Online Resource 1

| Passage | Formal result and scope |
|---|---|
| [§2, lines 204–243](../../paper/main.tex#L204-L243) | [Moves](../HardPetal/Moves.lean), [TrailPath](TrailPath.lean) and [TrailConnection](TrailConnection.lean). `Connection` is the cited completeness implication with a choice of reading direction. It has no peak bound. Its consequence `Connection.value` gives attainment and parity. |
| [§2, lines 404–431](../../paper/main.tex#L404-L431) | [The five curves](DrawingFigureKnot.lean), [their spherical minima and costs](SpaceCosts.lean) and [peak changes under insertions](SpaceEnvelope.lean). |
| [§3, lines 432–495](../../paper/main.tex#L432-L495) | [TrailFirst](TrailFirst.lean) and [SpaceFirst](SpaceFirst.lean). The first endpoint of length $4k+1$ on the $4k+3$ branch is minimal precisely for $k=1$. |
| [§3, lines 496–714](../../paper/main.tex#L496-L714) | [BoardDoubling](BoardDoubling.lean), [WarpLemma](WarpLemma.lean), [TorusIdentification](TorusIdentification.lean), [SpaceChirality](SpaceChirality.lean), [StrandGrid](StrandGrid.lean) and [StrandUse](StrandUse.lean). |
| [§4, lines 715–895](../../paper/main.tex#L715-L895) | [OmegaSpectrum](../HardPetal/OmegaSpectrum.lean), [PrintedPairs](PrintedPairs.lean), [SpaceManuscript](SpaceManuscript.lean) and [the small spherical cases](SpaceUnknot.lean). |
| [§4, lines 896–1024](../../paper/main.tex#L896-L1024) | [The fixed cut](../../overnight_artifacts/lifecycle/research/fixedcut/Contracted.lean), [TrailTargetPair](TrailTargetPair.lean), [TrailComposite](TrailComposite.lean), [TrailCover](TrailCover.lean) and [SpaceShortcuts](SpaceShortcuts.lean). Includes the first decrease on the attaining path, the vertex cover bound and both contracted move costs. |
| [§4, lines 1025–1037](../../paper/main.tex#L1025-L1037) | [BraidApplication](BraidApplication.lean) computes the prescribed permutations, the two constructions for each and its mirror, and the consequence of minimality. Identifying the cited family and establishing its range of minimality use the paper's references. |
| [§5, lines 1065–1201](../../paper/main.tex#L1065-L1201) | [DinnerRuns](DinnerRuns.lean) starts the inclusion-exclusion argument. [OrbitTypical](OrbitTypical.lean) gives the conditional undoing estimate. [Theorem51](Theorem51.lean) combines the expansion for exchanges, the exit correction, the joint rare-event estimate and the finite bounds. |
| [§5, lines 1203–1219](../../paper/main.tex#L1203-L1219) | [CoverSize](CoverSize.lean) and [CoverPaths](CoverPaths.lean) give the conditional $2/e$ limit with its error and both constructions for individual targets. [Incomparable](Incomparable.lean) checks the two examples. The questions about frequency and general excess remain open in the paper. |
| [S1, lines 50–188](../../paper/supplement.tex#L50-L188) | [PrintedMinimum](PrintedMinimum.lean) checks all twelve transcripts, their endpoints and optimal peaks. [RunsFinish](RunsFinish.lean) proves the stated iteration and length formula, including the cases reaching a minimum for $k≤3$. |
| [S1, lines 189–368](../../paper/supplement.tex#L189-L368) | [Table S1](../HardPetal/FigureEight.lean#L450-L476), [five layers](../HardPetal/FigureEightLayers.lean) and [their reachable sets](../HardPetal/FigureEightCounts.lean), [the lower bound for any minimum](SpaceCosts.lean) and [the four fixed-cut paths](../HardPetalProofs/TriplePaths.lean). |
| [S2, lines 369–563](../../paper/supplement.tex#L369-L563) | [PrintedPlus](PrintedPlus.lean), [PrintedMinus](PrintedMinus.lean), [PrintedTables](PrintedTables.lean) and [PrintedPairs](PrintedPairs.lean) give the printed indices, endpoints, residues, witness edges and exceptional cases. |
| [S3, lines 564–788](../../paper/supplement.tex#L564-L788) | [The rectangle checks](../HardPetalProofs/Geometry/Checked.lean), [chord replacement](../HardPetalProofs/PolygonalChord.lean), [RoundingKnot](RoundingKnot.lean) and [RoundingVisits](RoundingVisits.lean) include the actual rounded lift, crossing data and nine-petal example. The rounding motion is continuous. The PL claim uses the polygonal representatives. |
| [S3, lines 789–862](../../paper/supplement.tex#L789-L862) | The matching by signed visits, bands and complementary regions is the route in the text. The conditional [bridge](Lemma32.lean) exposes the required data. [WarpS3](WarpS3.lean) proves the asserted ambient equivalence by a separate construction, without those hypotheses. |
| [S4, lines 863–1052](../../paper/supplement.tex#L863-L1052) | The finite counting bounds, the marked exchanges and the first possible exits enter [Theorem51](Theorem51.lean). [ExampleThirteen](ExampleThirteen.lean) checks the example requiring a further exchange. |
| [S4, lines 1053–1185](../../paper/supplement.tex#L1053-L1185) | [FiniteTheorem](../../overnight_artifacts/lifecycle/research/finite/FiniteTheorem.lean) gives the sharper bounds. [PetalumaBridge](../HardPetalProofs/PetalumaBridge.lean) covers the earlier bounds by inclusion and exclusion. |
| [S4, lines 1186–1223](../../paper/supplement.tex#L1186-L1223) | [FrequencyStatement](FrequencyStatement.lean) verifies all 25 entries in the five event columns. The four disjoint classes exhaust the independent count for $A$. The cyclic denominator is $(N-1)!$. |

## Checking finite computations

The three former uses of compiled evaluation in [FigureEightLayers](../HardPetal/FigureEightLayers.lean) are replaced by proofs. The original hash sets, finite iteration and layer predicates are retained. The C++ [generator](../cert/build.cpp) supplies sorted rows and proposed routes between them. In [Lanes](../HardPetal/Lanes), the arithmetic on binary columns is proved correct, the indicated moves are checked, every successor is covered and each listed row has an incoming justification. A strictly decreasing rank rules out circular justifications within a layer. [Worklist](../HardPetal/Lanes/Worklist.lean) relates these checks to the queue recursion.

* `FigureEight.Layers.replay` identifies each of the five actual hash-set enumerations with its checked list, up to permutation. `record_count` counts 934,491 **layer records**. A word present at two insertion depths contributes twice.
* `Space.three_required` proves that every path from the specified figure-eight word to a minimum needs at least three insertions. This lower bound uses layers zero through two. Layers three and four also check the reported endpoints.
* [Controls](../HardPetal/Lanes/Controls.lean) exercises errors in sorting, rank and coverage. The analogous [S4 generator](../cert/frequency.cpp) supplies data for an independent kernel check of the small cyclic counts.

The dependency report scans each declaration of every project module, including private lemmas and auxiliary declarations. It rejects project axioms and transitive axioms outside `propext`, `Quot.sound` and `Classical.choice`. Fresh replay uses the import-only root. The inspection programs, the comparison scripts and the C++ producers supply no mathematical axioms. The source hash comparison and the mutation tests have a narrower purpose. They help detect changes in the reviewed text or in the expected type of a proof.

### What entered kernel replay

Lean 4.36.0 excludes partial and unsafe declarations from replay. [This inspection](../../overnight_artifacts/medjm-lean/verification/ReplayScope.lean) checks the flags on each project entry and compares it with the imported constant. The [87 excluded definitions](../../overnight_artifacts/medjm-lean/verification/ReplayScope.log) all have names ending in `._unsafe_rec` or `.ctorIdx._impl`. All theorem names and the ordinary definitions corresponding to those auxiliaries are eligible. The [reference check](../../overnight_artifacts/medjm-lean/verification/crosscheck.log) also tests that no eligible project type or body refers to an excluded name.

To inspect your own retained build, run the following from the repository root. These two reading tools are in the repository alongside the recorded results. The source ZIP suffices for the proof check itself.

```sh
(
  set -eu
  r="$PWD/checked-report"
  v="$PWD/overnight_artifacts/medjm-lean/verification"
  . "$r/environment.sh"
  lean -j1 "$v/ReplayScope.lean" > "$r/ReplayScope.log"
  python3 -I "$v/crosscheck.py" "$r"
)
```

## External inputs

1. [Trail.Connection](TrailConnection.lean) records the direction of the petal Reidemeister theorem that takes a knot equivalence to a path. In the thirteen numbered interfaces it appears in one conjunct of Theorem 1.2. The converse, from a path to ambient equivalence, is proved. For $N≥7$ every path from the doubling word to a minimum must exceed its starting size. Existence of such a path for the full family uses the cited implication. Each of the five exact excess examples has its own unconditional witness.
2. [Space.Presented](SpaceNumber.lean) means that a compact set in the chart has a petal representative. The general existence theorem for tame knots is cited. The constructions begin with the supplied word. The framework takes a polygonal drawing with straight transverse germs, as in the diagram convention.
3. The cited general petal numbers and bounds for torus knots, and the interpretation of the Lee–Lee representatives, are external. The explicit braid curves, signs, small lower bounds and the cuts and path calculations are verified separately.

A declaration with only the three standard axioms may still be an implication. For its mathematical assumptions read the type in `Statements.log`. The formalization proves the stated results by the routes above. It does not certify the wording of prose, the provenance of a citation or every intermediate argument along an alternative written proof.
