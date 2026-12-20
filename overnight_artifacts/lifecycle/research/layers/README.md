# Comparing all five layers in Section S1

From the repository root, after building the pinned core with Lake, run
`bash overnight_artifacts/lifecycle/research/layers/run.sh` in the isolated CPU environment described in [03](../../../03_VERIFICATION_LOG.md).
Python 3.10 or later and a C++17 compiler are required. The script records the source hashes and leaves its three raw sequences in a fresh directory under TMPDIR.
The input formats and all six negative controls are specified in [compare.py](compare.py).

* [LayerDump.lean](LayerDump.lean) imports the project's actual five finite sets.
  It writes one record per element, without taking a second quotient or normalizing a word.
* [read_python.py](read_python.py) observes the unchanged Python function after exhaustion
  of each worklist. Its line number, source statement, frame code, layer, and empty
  queue are checked. It lets the verifier finish its own endpoint and transcript checks.
* [orbit.cpp](orbit.cpp) uses neither implementation. Beginning at the orbit of
  $f$, it closes under deletions and exchanges until saturation. For each next layer,
  take one insertion from every eligible orbit and close a fresh set. There is no
  lower cutoff on positive odd lengths in the search. The prescribed row sizes are
  checked afterwards. There are no random samples.

## Why the quotient works

Record the cyclic height increments along the word in $\mathbb Z/n$.
Choosing a starting strand shifts them cyclically. Adding a constant height
does nothing. Reversing both orders reverses the increments, up to a cyclic
shift. Conversely the list of increments and the initial height determine
the word. The key is obtained by integrating the lexicographically first
rotation of the increments or their reversal, starting at zero. A height-only
reflection is **not** an allowed identification.

If the increment sequence has least period $d$, it has $d$ distinct rotations.
The reversed sequence either belongs to this class or gives $d$ further sequences.
As an independent check the program starts at each of the $n$ strands in each
direction and relabels that strand zero. It checks the cardinality and each
resulting key. These are the actual zero-initial cyclic words used for comparison.

For each basepoint, take the consecutive pairs starting just after it. An
exchange on the two height edges $(a,a+1),(b,b+1)$ requires disjoint edges,
the two pairs $\{a,b+1\},\{a+1,b\}$ and no remaining pair connecting the two
open arcs. Both height edges can be tested modulo $n$. The two arcs interchange
on swapping the roles of $a,b$. An unmatched basepoint on either arc is harmless.
The permutation of the four heights leaves the pairing unchanged, so the same
witness undoes the exchange. For a deletion across the height seam remove the
two endpoints and rank the remaining heights in order. An insertion at the
upper end of the height order differs from the corresponding lower insertion
by a height translation. All circular witnesses can thus be realized with a
choice of cut. Conversely every ordinary witness is included in the circular
enumeration. The quotient graph therefore lifts to actual paths when height
rotations and simultaneous reflections cost no insertions.

## Independent checks of multiplicity

For a source orbit $A$ of size $k$ and length $n$, count circular witnesses to
one specified target orbit on one representative. Write $d,x,i$ for deletion,
exchange (with a specified basepoint and an unordered pair of edges) and
insertion (with a specified order of the two new heights). Over the entire
zero-initial source orbit, the ordinary counts equal

$$ k d (n-1)/n,\qquad k x (n-2)/n,\qquad k i (n+1)/n. $$

Indeed, for the $n$ height cuts, a deletion excludes one cut, an exchange
excludes two, and one insertion gap is represented by both linear end gaps.
The same counts hold for the reflected representative. Each member of the
orbit occurs equally often among the $2n$ choices by orbit–stabilizer.
The two enumerations inside the C++ program share the matching, key, deletion and swap functions. The code tests all three formulas target by target on the expanded words,
including multiplicities and loops. It counts the $n$ **cyclic** traversal
gaps once each. In particular the two ends of the traversal list are one gap.

If $B$ is obtained from $A$ by insertion, write $i_{AB}$ and $d_{BA}$ for
the circular multiplicities. Ordinary witnesses pair up by marking the
inserted adjacent pair, or deleting it and remembering its position,
lower height and order. Cancelling the factor $n+1$ gives

$$ (n+2)\#A\,i_{AB}=n\#B\,d_{BA}. $$

For exchange the corresponding equality is $\#A\,x_{AB}=\#B\,x_{BA}$.
The program checks all reverse deletions, all exchange edges, and all forward
insertions from layers 0 through 3. On a self-loop the involution has no
fixed point since four labels change and at least one is fixed, forcing any
cyclic shift that would identify the two words to be trivial. The expansion
therefore has even circular witness count. The synthetic example
$(0,3,4,6,1,2,5)$ has two circular self-loop witnesses on the representative
and ten ordinary self-loop witnesses across the seven zero-initial words.

The last column in [the C++ log](../../logs/orbit3) counts ordinary insertion
witnesses at lengths at most eleven, including those available in layer four.
No $S_5$ is generated. Repeated words in different layers retain their
layer numbers. Comparison uses equality of complete sorted byte sequences.
Hashes are provided for later identification. No argument here removes the
three native decisions or asserts that the implementations have identical
lists of intermediate edges.
