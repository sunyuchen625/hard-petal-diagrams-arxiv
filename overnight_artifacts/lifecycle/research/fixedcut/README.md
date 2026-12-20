# A fixed height cut for Theorem 1.4

[Contracted](Contracted.lean) proves `theorem14_fixed`. Take a petal word $p$ of length $n$ and an odd $N\ge n+8$. Set $M=N-n+1$. In the host $\Omega_M$ replace the strand of height $z$ by the word $p$, where $z$ is [survivor](../../../../lean/HardPetalProofs/BlockTheorem.lean). In the resulting word subtract $z$ modulo $N$ **once**, when choosing the starting diagram. The block now uses heights $0,\ldots,n-1$. No subsequent step rotates the heights or reflects the word.

## Two statements with different hypotheses

- `ordinary_path` assumes only that $p$ is a petal word and $M$ is odd with $M\ge9$. The [Opening](Opening.lean) certificate allows cyclic readings of the traversal, one insertion, one exchange, one deletion, one exchange, then deletions. It reaches the input list $p$. After the first four counted steps the lengths have been $N+2,N+2,N,N$. There is at least one further deletion. The fifth step first takes the length below $N$ on this path.
- `theorem14_fixed` also assumes [Safe](../../../../lean/HardPetalProofs/BlockPath.lean). This says no path to a shorter word stays under the starting cap $n$. The *same* starting diagram then requires cap at least $N+2$ and at least one insertion for **every** shorter target, even with all symmetries. Its least excess for reaching length $n$ is two. The transfer of rigidity requires a rigid inner word. A minimal diagram of a knot satisfies `Safe` because the moves preserve the represented knot. Recognizing that a particular input is minimal is an external step.

## Reading the proof

[Gap](Gap.lean) separates the moving heights from the two outside bands. [Prefix](Prefix.lean) checks the two exchanges explicitly, using the parity of the two intervening lists. [Anchored](Anchored.lean) treats $M=9,11$. [HighBands](HighBands.lean) identifies the remaining word after the eight-vertex reduction. [Peel](Peel.lean) replaces the two pairs of extreme heights by ordinary consecutive deletions in the chosen cut. [Ends](Ends.lean) checks the terminal paths and $M=13,15$. [AllSizes](AllSizes.lean) supplies both inductions, starting at 17 and 19.

[Trace](Trace.lean) obtains the counts $1,2,(N+2-n)/2$ for insertions, exchanges and deletions directly from the ordered script. [Contracted](Contracted.lean) contracts precisely the first three steps to a [Triple](../../../../lean/HardPetalProofs/TripleMove.lean), giving a path with one such move under cap $N$. [RigidTransfer](RigidTransfer.lean) proves the rigidity clause of Lemma 4.2 for every host of length at least five and every insertion site, with $n>1$. The one-letter case in the construction reduces to the host.

The [finite tests](../../checks/extra_examples.py) illustrate two limits. A safe inner word can have exchanges. Also the first deletion and the second exchange can occur in either order in the nine-petal example. Equal counts alone cannot recover the ordered script or justify contracting its first three steps. The certificate in Lean records the moves and endpoints. The [original simulation](../../../../scripts/verify_overnight_inflation.py) also tracks individual strands in the host.

Use [the additional proof runner](../../checks/extra_proofs.py) through the full gate or the accompanying mathematical source archive. The [contract examples](../../checks/extra_contracts.lean.in) call these results without extra hypotheses.
