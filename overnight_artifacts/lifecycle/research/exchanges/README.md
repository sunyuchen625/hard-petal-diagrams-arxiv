# Testing exchanges on a cyclic word

Read the [seven-page note](isolation.pdf) or its [source](isolation.tex) for the common-basepoint argument, the algorithm and the counting problem. This material is for author review. It is separate from the paper, the supplement, the 169-module gate and the referee archive. It concerns one-step choices after recutting. A count of choices does not decide whether a sequence leads to a decrease.

## One word

Use a permutation of $0,\ldots,N-1$ with odd $N\ge5$. In the CPU workspace at the repository root, run

~~~sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
d=overnight_artifacts/lifecycle/research/exchanges
python3 -I "$d/exchange.py" 0 8 5 1 10 7 4 2 9 6 3
~~~

The [implementation](exchange.py) returns JSON with five fields. The input is the original oriented word, with zero-based indices. It is unnecessary to rotate the input to height zero.

- `isolated[i]=[b,k]` gives every base **position** at which the traversal edge starting at position $i$ is isolated. Read $b,b+2,\ldots,b+2(k-1)$ modulo $N$. A zero count gives the empty set. Look up the entry in the word to obtain a base **height**.
- `moves` lists the distinct height permutations, with centres, inner radii, two edge indices and base certificates. The corresponding transpositions are $(h-r,h-r-1)$ and $(h+r,h+r+1)$ modulo $N$. In the fixed height cut omit actions containing the transposition of zero and $N-1$. Two different choices can have the same cyclic successor. A call to `perform(p,move)` first checks membership among the current actions.
- `cover` is one minimum vertex cover of the bad traversal edges, in position coordinates. Use the maximum of one and its size for $h$ of the block construction.
- `deletions` includes unit gaps crossing the height seam. A word is rigid precisely when both the deletion and the move lists are empty.
- `blockers` gives the backward and forward distances to crossing edges in the step-two order, or a pair of zeros when the edge can be isolated. For a positive certificate of rigidity, `verify_blockers(p,blockers)` checks sufficient crossing witnesses in linear time. With `every=True` it requires a blocker at every edge, testing the stronger obstruction. The checker does not need to trust any of the other fields. A rejected certificate alone has no implication about the word.

The $O(N\log N)$ time and $O(N)$ space bounds include the compressed list. Expanding each possible base can require quadratic space. They use the ordinary word RAM convention in Section 3 of the note.

## Independent checks

Use Python 3.10 or later and SymPy. The [recorded run](../../logs/exchanges/exall7) includes the following commands.

~~~sh
python3 -I "$d/literal.py" 9
python3 -I "$d/extrema.py"
python3 -I "$d/stacks.py"
~~~

[Literal matchings](literal.py) test all oriented cycles on 5, 7 and 9 heights, and other families through 101. The 100,001-height example checks the predicted sizes of the compressed and expanded outputs without expanding the latter. [Extremal constructions](extrema.py) include all 4,094 ordered compositions of 2 through 12 and ten negative controls. One original control changed an internal endpoint convention without affecting the output in the test domain. The [failed run](../../logs/exchanges/extreme1) led to an extra strict-crossing invariant in the sweep. [Run and slot counts](stacks.py) check the formulas and short examples. In Section 7 of the note, $a$ counts the heights in the **shorter remaining interval** after the four endpoints of a potential exchange have been set aside. In the [cover note](../cover/distribution.pdf) it counts heights inside a **single** edge. The constants for long exchanges do not supply the whole third-order term for the union of all exchanges.

## Separate Lean exercise

Use Lean 4.36.0, Lake, a POSIX host with Bash and GNU coreutils and a private temporary directory. From the repository root, run

~~~sh
bash "$d/check-nested.sh"
~~~

The [runner](check-nested.sh) checks the [manifest](nested.sha256) and staged copies, creates a new local library, checks the names and exact axiom lists of the public tests and invokes `leanchecker --fresh --verbose` on each of six targets. They are the four pre-existing chord modules and two files provided here. The manifest also pins the source tree from which the two needed HardPetal roots are built. Inclusion in the manifest does not imply a dependency on every module it lists.

The [new proof](Nested.lean) starts with two nested edges written as ordered pairs at either orientation. The test `executable_iff` uses the original Boolean expression for a move. For an arbitrary petal word, `arbitrary_iff` takes separate witnesses of isolation and produces a valid exchange at a common cut, and conversely. Here the outer endpoints are $a,b+2$, the inner endpoints $a+1,b+1$ and $a<b$. Finally `recut_iff` allows the three recut operations and concludes existence of the original relation `XMoveAtZero`. The established equivalence of recuts and an explicitly listed orbit lives in [ChordOrbit](../../../../lean/HardPetalProofs/ChordOrbit.lean). It is outside this separate runner.

The [applications](Cases.lean.in) distinguish an excluded parameter choice from a word with no exchange anywhere. The word $(0,4,5,1,3,2,6)$ rejects $(m,w)=(0,3)$ and allows $(0,5)$ at position 1. The nine-petal word `FigureEight.f` supplies the global negative test. This exercise proves the two-edge existence equivalence. Full base-set inclusion for an interval, the sweep, the combinatorial counts and the probability formulas remain written arguments.

To verify a rebuild of the PDF against the archived extraction use

~~~sh
(
set -euo pipefail
out=$(mktemp -d "${TMPDIR:-/tmp}/isolation.XXXXXXXX")
cp "$d/isolation.tex" "$out/"
(
  set -eu
  cd "$out"
  for pass in 1 2; do
    pdflatex -halt-on-error -interaction=nonstopmode isolation.tex >"run$pass.log"
  done
  pdftotext -layout isolation.pdf isolation.txt
)
pdftotext -layout "$d/isolation.pdf" - | cmp - "$out/isolation.txt"
cmp "$out/isolation.txt" "$d/../../logs/exchanges/fastprint3out/isolation.txt"
)
~~~
