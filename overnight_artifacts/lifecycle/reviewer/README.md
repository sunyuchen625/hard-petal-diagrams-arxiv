# Obstructions to simplifying petal diagrams of knots

## Source snapshot for mathematical review

The four files under `paper` with extension `.tex` give the article and
supplement in English and Chinese. The English texts are the reference
editions. This archive includes 140 Lean modules under `lean` and another
29 under `overnight_artifacts/lifecycle/research`. The 171 Lean files
include these modules, the Lake configuration and a layer reader. The
archive also contains 16 Python verification drivers, the four C++
enumerations, additional checks and a fifth C++ program for the three-way
comparison of the finite layers. Installed dependencies and
compiled output are excluded. `REVISION` identifies the mathematical
inputs. The two files `README.md` and `check.sh` were prepared for this
archive. `SHA256SUMS` lists the inputs including this runner.

Extract `petal-review.zip` into a new directory on Linux. Start with

```sh
bash check.sh
```

This reads the checksums, tests the path families and the two constructions
and checks the figure instructions and drawn paths against TeX. It needs
Python 3.10 or later and GNU coreutils. To include the four C++ enumerations
through 13 petals, the 490 path tests and the matching and switching checks,
run the finite suite with

```sh
bash check.sh finite
```

This needs g++ with C++17 support. No Python packages, network access
or TeX installation are required. The largest layer search uses
substantial RAM. For the formal proofs and full layer comparison, run

```sh
MATHLIB4_DIR=/path/to/built/mathlib4 bash check.sh formal
```

The formal run needs Python with lzma, g++, git, Lean 4.36.0 including
Lake and leanchecker and a clean tracked checkout of Mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with its dependencies and
compiled oleans. Use a fresh extraction with no project build. The runner
uses one standard worker per Lean invocation. Allow several hours. Use
`bash check.sh all` with the same environment to run both suites together.
The verifier prints the paths to the temporary proof and layer results.
Set `TMPDIR` to a writable scratch directory if needed.

## What the replay checks

The formal run compiles the core, the extensions and both additional proof
families. It runs fresh kernel replay on the core, the original combined
imports and then all 169 modules. It compares declaration records and
calls the additional results with the hypotheses in the article's word
and probability models. A second check compares all 934,491 layer records
from Lean, Python and C++. The three native decisions in
`lean/HardPetal/FigureEightLayers.lean` still rely on compiled evaluation.
The axiom inventory identifies every affected theorem. The negative
controls deliberately compile broken copies in a separate directory.
See `extras/rejection.log` in the reported proof directory for their diagnostics.

For Theorem 1.4, `fixedcut/Contracted.lean` proves the path with a fixed
height cut. The assumption for the lower bound is that no shorter word
is reachable at the original cap. Minimality as a knot diagram implies
this assumption. For Theorem 5.1, `finite/FiniteTheorem.lean` proves all
three finite estimates. The asymptotic formulas, the global PL extension
and the identification of lifts use written arguments. The data and code
paragraph in the article details the scope of formalization.

For typesetting use the separate journal or arXiv source package. The
full repository contains further PDF, manuscript and submission checks.
This review copy identifies the authors and retains their draft declarations.
It is for local review pending approval by both authors before circulation.
