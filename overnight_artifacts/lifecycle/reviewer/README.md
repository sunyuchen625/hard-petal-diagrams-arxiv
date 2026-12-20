# Obstructions to simplifying petal diagrams of knots

## Source snapshot for mathematical review

Read the four TeX files under `paper` for the mathematical statements. The
English article and supplement are the reference texts. The archive contains
the source of all 140 Lean modules, the 16 Python drivers, four C++ programs
and three additional mathematical checks. It includes neither build products
nor installed dependencies. `REVISION` identifies the mathematical inputs. The review wrappers
`README.md` and `check.sh` were added for this archive. The file
`SHA256SUMS` lists the input files including the runner.

In a new directory on Linux, extract `petal-review.zip` and run

```sh
bash check.sh
```

This verifies the checksums, checks the path families and the two
constructions, and reads the stated instructions and drawn paths from TeX.
The default needs Python 3.10 or later and GNU coreutils. For all finite
calculations, including the four C++ counts through 13 petals, use

```sh
bash check.sh finite
```

This also needs g++ with C++17 support. No Python packages, network access
or TeX installation are required for the finite checks. The largest layer
search uses substantial RAM. Use the formal proofs separately with

```sh
MATHLIB4_DIR=/path/to/built/mathlib4 bash check.sh formal
```

The formal run requires Python with lzma, git, the Lean 4.36.0 toolchain
(including Lake and leanchecker), and a clean tracked checkout of
Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with dependencies
and compiled oleans already available. The build can take hours. The
extension verifier prints its scratch path. Use `bash check.sh all` with
the same environment to run both suites. The runner requests one standard worker per Lean invocation.
The three native decisions in HardPetal/FigureEightLayers.lean appear
in the transitive dependency report. This run also replays the combined
imports and checks the theorem and declaration inventory.

Finite tests check identities, examples, explicit paths and finite counts.
They do not prove infinite claims. See the article's data and code statement
for the precise boundary of the formal results, including the use of
rotations for Theorem 1.4, the PL extension and the probability estimates.
For typesetting, use the separate journal or arXiv source package. This
review copy does not run the publisher-specific build, PDF, mutation or report checks. The included
sources identify the authors and retain their draft declarations. This is a
local review copy, subject to approval by both authors before circulation.
