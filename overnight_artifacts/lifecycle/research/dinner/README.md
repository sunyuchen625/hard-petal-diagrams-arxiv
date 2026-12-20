# Finite estimates for rigid cyclic words

The [five-page note](finite-note.pdf) is for mathematical review by the authors. Its estimates are separate from the article, Online Resource 1, the submission archives, the Lean statements and the main verification gate. The note uses the cyclic sample space in Section 5 of the article and keeps the exchange test of Section 2. Write \(p_n\) for the probability of no common edge on the two circles. We obtain \(0< e^{-2}-p_n\le 4e^{-2}/n\) for all \(n\ge3\), with the sharp constant even on the odd subsequence. For odd \(N\ge9\), the loss to exchanges is less than \(1/(3N)\) and \(0< e^{-2}-\Pr(R_N)<7/(8N)\). The last two constants are upper bounds. We make no claim of priority for the recurrence or the coefficient in the circular count.

## Original recurrence

P. Poulet's [reply to question 4750](https://oeis.org/A326411/a326411.pdf) begins on p. 117. The [table on p. 118](https://oeis.org/A326411/a326411_1.pdf) uses unoriented polygons. After eliminating the reading origin, the count here is twice the first column for $n\ge3$. In [equation (6) on p. 120](https://oeis.org/A326411/a326411_2.pdf) set the original index to $n-2>5$. The independent derivation in the note yields the relation for $n\ge8$. The extrapolation to $n=7$ with $a_2=0$ leaves residual $-34$. The linear problem at the end of the reply has two solutions on four letters. The cyclic count at four is zero. See the [scan metadata and hashes](../../logs/poulet5).

## Reproduction

Use the complete repository, Python 3 with SymPy (tested with 1.14), Poppler and the checked-in PDF. From the repository root, in the CPU workspace, run

~~~sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
d=overnight_artifacts/lifecycle/research/dinner
python3 -I "$d/review.py"
~~~

The [runner](review.py) executes the following checks.

- [Algebra](algebra.py) manipulates formal series and rational identities, including the two recurrences, the recurrence for the normalized difference, the residual at order six, the two matching probabilities and the fourth-order estimate on three stretches.
- [Integer and rational checks](exact.py) compare the circle counts with direct permutations through nine letters, inclusion–exclusion at selected larger sizes and a second recurrence through 1001. They enumerate conditional assignments and matchings for the counterexamples and use the [marked series](../marked_series.py) for another route to the short-exchange estimate.
- The runner reconstructs the five rows by selecting subsets of edges. It compares them in order with the [source](finite-note.tex) and Poppler extraction and requires six damaged copies to fail. These comparisons concern the table. The rest of the argument needs mathematical review.

To rebuild in an empty directory with TeX Live, keeping the checked-in PDF unchanged, use

~~~sh
(
set -euo pipefail
out=$(mktemp -d "${TMPDIR:-/tmp}/dinner.XXXXXXXX")
cp "$d/finite-note.tex" "$out/"
(
  set -eu
  cd "$out"
  for pass in 1 2; do
    pdflatex -halt-on-error -interaction=nonstopmode finite-note.tex > "run$pass.log"
  done
  pdffonts finite-note.pdf
  pdftotext -layout finite-note.pdf finite-note.txt
)
pdftotext -layout "$d/finite-note.pdf" - | cmp - "$out/finite-note.txt"
cmp "$out/finite-note.txt" "$d/../../logs/dprint6out/finite-note.txt"
)
~~~

See the [mathematical checks](../../logs/dreview6), [layout run](../../logs/dprint6) and the linked sources on page 5. The PDF says “Author review copy”. No part of this note certifies authorship, journal approval or machine verification of its inequalities.
