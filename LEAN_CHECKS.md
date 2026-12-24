# Checking the proofs

**Obstructions to simplifying petal diagrams of knots**

Yuchen Sun and Cheng Chen

The 13 numbered statements, in article order, are in [Article.lean](lean/MedJM/Article.lean). The paper uses cyclic words. The [reader's guide](lean/Guide.lean.in) expands the moves, the paths, the geometry, the minima and the probability events. [Claims.tsv](lean/Claims.tsv) pairs each statement with both language versions. This is a source distribution for checking mathematics. The four TeX files are inputs to the comparison, so no TeX installation is needed.

## One command with a prepared Mathlib checkout

Use Linux, Python 3.10 or later with its standard library, Git, a C++17 compiler available as `c++` or `CXX`, Lean 4.36.0 and the Mathlib revision below. Use a new output directory. From the directory containing `lean/` and `paper/`, run

```sh
python3 -I lean/check-medjm.py "$MATHLIB4_DIR" --article --history --fresh --jobs 5 --keep --out "$PWD/checked-report"
```

Use fewer jobs for less concurrent memory use. Some individual finite proofs use large integers. On the test machine the complete run required tens of minutes. The command builds the project in isolation. It uses no previously built project objects. `--keep` retains the resulting objects for local queries. Omit it to remove them after verification. The report directory remains in either case.

For a first run, set `MATHLIB4_DIR` to a fresh directory outside this tree. With Git, elan and network access, the following prepares the dependencies. The last command fetches the cache for just the required imports and their dependencies.

```sh
export MATHLIB4_DIR="$HOME/mathlib4-petal-436"
elan toolchain install leanprover/lean4:v4.36.0
git init "$MATHLIB4_DIR"
git -C "$MATHLIB4_DIR" remote add origin https://github.com/leanprover-community/mathlib4.git
git -C "$MATHLIB4_DIR" fetch --depth=1 origin fc4f59e577feb1a4956671bc04ac18aaaf8cd842
git -C "$MATHLIB4_DIR" checkout --detach FETCH_HEAD
python3 -I lean/check-medjm.py --imports > "$MATHLIB4_DIR/petal-imports.txt"
(cd "$MATHLIB4_DIR" && lake exe cache get $(cat petal-imports.txt))
```

The standalone word library, including the finite figure-eight layers, also runs without Mathlib. For that subset use `python3 -I lean/check-medjm.py --core --fresh`.

## Reading the result

* Look for exit code zero and `success.txt`. Check that fresh replay, historical comparison and article comparison are all true. `sources.sha256` records the exact inputs. The source bundle includes the same list as `review-inputs.sha256`.
* `Guide.log` prints the definitions and statements. `Statements.log` gives the selected theorem types and their transitive axioms. `Dependencies.log` covers all project declarations. `fresh.log` records the separate kernel replay of the import-only root.
* `claims.log` locates each theorem in both TeX files. `links.tsv` distinguishes direct and transitive references from companion results. `routes.log` follows named constants through actual proof bodies. `References.tsv` has columns for module, declaration, references in its type and references in its body.
* `article.log` compares paths, tables and selected arrays with the formal inputs. `mutations.log`, `countercheck.log` and `numbered.log` exercise the comparisons on altered copies. Rejected proof terms are regression checks. The linguistic match between a paragraph and its mathematical meaning still requires a reader.
* `history.log` checks archived declaration inventories. Files under `overnight_artifacts/lifecycle/logs/` are historical comparison inputs, including former dependencies. Current dependencies are computed from the new build.

With `--keep`, a subsequent query takes only an import. For example, run the following in a subshell on the same machine.

```sh
(
  . "$PWD/checked-report/environment.sh"
  cat > "$PWD/checked-report/Query.lean" <<'LEAN'
import MedJMComplete
open HardPetal
#print Trail.Connection
#check Article.theorem12
#print axioms Article.theorem12
#check Petal.Fill.Outside.Drawing.unlabelled
#check Petal.Fill.Outside.prescribed
#check Article.lemma32
#check FigureEight.Layers.replay
#print axioms FigureEight.Layers.record_count
#check Article.theorem51
LEAN
  lean -j1 "$PWD/checked-report/Query.lean"
)
```

## Mathematical scope

A diagram is read from an actual polygonal knot. [OutsideDiagram](lean/MedJM/OutsideDiagram.lean) expresses nonnesting by membership in unbounded complementary regions. [OutsideRead](lean/MedJM/OutsideRead.lean) recovers the word. [OutsideRoute](lean/MedJM/OutsideRoute.lean) realizes all vertices by drawings with ambient motions. [OutsideTargets](lean/MedJM/OutsideTargets.lean) gives both constructions in this language. The first-decrease peak and the peak to a globally minimal representative are separate quantities.

For Lemma 3.2 the Lean proof moves the displaced diagram back to the grid and then into braid position. The paper and Section S3 use the same construction. In the coordinates of the proof the braid runs along the scaled row, the lanes are ordered by column, and the overpass has smaller original z. The array of crossing rows is in S3 next to its derivation.

For Theorem 1.5 the four fixed-cut reductions now appear in Section 4 of each main text. The checker matches all 47 moves to [TriplePaths](lean/HardPetalProofs/TriplePaths.lean) and the four starting lists to [ShieldCertificates](lean/HardPetalProofs/ShieldCertificates.lean). It recomputes the endpoint tests and the successive basepoint positions. S1 still supplies the twelve cyclic reductions, with a different cut convention.

For Theorem 5.1 the proof in Section 5 now contains the cancellation, the double-mark correction and the backward count along exchange paths. [Theorem51](lean/MedJM/Theorem51.lean) combines the four asymptotic formulas and three finite inequalities. [OrbitGroups](lean/MedJM/OrbitGroups.lean), [OrbitPersist](lean/MedJM/OrbitPersist.lean) and [OrbitPreimage](lean/MedJM/OrbitPreimage.lean) control exchange paths. Some probability estimates have independent Lean proofs. The checks on the displayed constants in Section 5 are regression tests. They do not establish the asymptotic estimates.

The cited general existence of petal presentations, the completeness direction of the move theorem and general formulas for the petal numbers of torus knots remain external. In Theorem 1.2 the existence of a path to an arbitrary global minimum uses the explicit premise `Trail.Connection`. The lower bounds, optimal first descents and the five stated finite excesses are independent of that premise. Theorems 1.4 and 1.5 start with the prescribed word as in the paper. They construct the paths.

C++ produces candidate data for finite checks. The proofs verify these data in Lean, including exhaustiveness. The axiom check permits only `propext`, `Classical.choice` and `Quot.sound`. It rejects every project axiom. The check of axioms does not remove ordinary mathematical hypotheses, which are visible in the theorem types.
