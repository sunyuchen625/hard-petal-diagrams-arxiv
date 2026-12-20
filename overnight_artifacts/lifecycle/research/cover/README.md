# Conditional cover numbers

The [eleven-page note](distribution.pdf) and its [source](distribution.tex) are for author review. They stay outside the manuscript, Online Resource 1, the submission archives, the Lean claims and the article gate. This study continues the probability question in Section 5. It uses the [one-chord law](../exchanges/isolation.pdf) and the proof of the exit estimate in [Section S4](../../../../paper/supplement.tex#L911).

A reading edge seen at three bases contributes one edge to the graph. The statistic $\tau$ is its minimum vertex cover size, including zero. The construction in Section 4 uses $h=\max(1,\tau)$. For example, the two bad edges of $(8,3,1,4,2,5,0,6,9,7,10)$ both meet height zero. The word has neither a unit adjacency nor a midpoint event. Its full cover needs one vertex. The truncated cover needs none.

## Checks

From the complete repository root on the CPU host, with a writable private temporary directory, GNU coreutils, Python 3.10 or later and a GNU C++17 compiler supporting unsigned 128-bit integers, run

~~~sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
d=overnight_artifacts/lifecycle/research
bash "$d/cover/verify.sh" all && python3 -I "$d/verify-distribution.py"
~~~

The first command checks the [manifest](inputs.sha256) on both sides of the run. It compiles four programs into a fresh directory, regenerates fourteen tables, compares their bytes with the [archive](../../logs/cover/) and runs the exact Python checks. The runner prints a fresh transcript and removes its temporary directory. The last command uses Poppler and PyMuPDF and reads the archived transcript and exit status of `covercheck2`. It compares the source and the rendered tables to the counts and checks ten damaged copies. For a quick replay from the archived tables use `bash "$d/cover/verify.sh" tables`. That mode skips the C++ computations.

|Question|Independent calculations|Scope|
|---|---|---|
|Ordinary moments|[Interval components](moments.py) and [reading slots](placements.cpp), combined by [cross.py](cross.py)|All $r+j\le4$, ten odd sizes 13–31, with direct checks at 5, 7 and 9. The denominator for the normalized moment $\mathbb E[(X)_r(Y)_j]/2^r$ is $(N-1)_{r+2j}$ before cancellation.|
|Marked graph|[Gap parities](transfer.py) and [slot filling](families.cpp) using [incidence constraints](incidence.hpp), compared by [audit.py](audit.py)|Up to four selected events including at most two outer events. Actual thinning of 40,320 cycles at nine. Exact interpolation for 17–43 with held-out values.|
|Unsigned rows|[raw.py](raw.py) against both C++ tables|Reuses the gap routines and distinguishes both signs. Includes 112 translation orbits covering every height interval and 2,577 multisets of nonwrapping U, V and L components. Checks 766 plain keys including explicit zeros, and 11,838 marked keys.|
|Split correction|[split.py](split.py) and the four-variable polynomial on page 7|Lagrange interpolation, then 625 exact points. The degree lemma on pages 3–5 supplies the all-size justification.|
|Missing lengths and exits|[corrections.py](corrections.py) and pages 8–9|The ascending fillers specify only parities on the local pattern. No avoidance condition is imposed on the fillers. Two different inner edges can share a height. The overlap test measures the four prescribed edges.|
|Finite cover counts|[spectrum.cpp](spectrum.cpp) and [inverse.cpp](inverse.cpp), with [spectrum.py](spectrum.py)|All odd sizes 5–15, with 3,150 positive joint cells. Compare both the labelled tables and the available marginals of [the earlier census](../../logs/census2). At 15 the two external marginal checks are $\lvert A\rvert$ and the total number of short marks on $A$.|

### Reading the rows

The files are whitespace-delimited. Every row in `spectrum1-N.tsv` and `inverse1-N.tsv` has eight columns. Columns 1–6 are size, full cover, number of midpoint events, number of outer marks, truncated cover and number of bad edges. Column 7 codes the outcome under cap $N$.

|Code|Outcome on $A$|
|---|---|
|0|Rigid|
|1|An exchange exists and no descent is possible|
|2|Some exchange permits an immediate deletion|
|3|A descent is possible only after more than one exchange|

Column 8 counts oriented cyclic words. Thus $D$ consists of rows 0 and 1, and $C$ is picked by a zero full cover. The reduction by reversing the reading direction in one counting program is a symmetry of these statistics. It is not used to identify knot types. The other program weights the cyclic step sequence of the inverse word by its least period.

The ordinary slot file `pos2.tbl` has columns $N,r,j,s_0$ and count. The marked slot file `fam3.tbl` has $N,k,r,\ell,s_0$, cover degree, sign bit and nonnegative count. That bit is one for a negative term. At seventeen, adding two to both 56 and 1,008 in the opposite-sign pair preserves the signed sum, but `raw.py` rejects the change. Another control swaps the weights of two cells at fifteen with the same printed marginals.

### Rebuilding the note

Use TeX Live with Latin Modern, AMS and microtype. To compare extracted text in a private temporary directory use

~~~sh
(
set -euo pipefail
out=$(mktemp -d "${TMPDIR:-/tmp}/distribution.XXXXXXXX")
cp "$d/cover/distribution.tex" "$out/"
(
  set -eu
  cd "$out"
  for pass in 1 2; do
    pdflatex -halt-on-error -interaction=nonstopmode distribution.tex > "run$pass.log"
  done
  pdftotext -layout distribution.pdf distribution.txt
)
pdftotext -layout "$d/cover/distribution.pdf" - | cmp - "$out/distribution.txt"
cmp "$out/distribution.txt" "$d/../logs/cover/probprint4out/distribution.txt"
)
~~~

See the [full run](../../logs/cover/covercheck2), [typesetting log](../../logs/cover/probprint4) and [300 dpi tables](../../visual/notes/). The asymptotic remainder, the threshold implicit in “sufficiently large” and the optimizer argument require mathematical review. The finite tests do not extend to every $N$ or to knot types.
