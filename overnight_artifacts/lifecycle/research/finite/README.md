# Finite probability bounds in Theorem 5.1

[FiniteTheorem.lean](FiniteTheorem.lean) proves all three finite inequalities on the article's cyclic sample space. It uses the same predicate for a rigid word as [PetalumaBridge](../../../../lean/HardPetalProofs/PetalumaBridge.lean). The only numerical hypothesis is $m\ge2$ for $N=2m+5$. In the notation of the paper the intermediate bound for $|\Pr(A_N)-e^{-2}|$ is $61/(28N)$.

## Matching calculation

[Partners](Partners.lean) works with a finite family of involutions on a set of heights. The family has the same number of members after any transposition of two of those heights, with the involutions conjugated. Restricting to members with a specified pair leaves the same property on the other heights.

[Moments](Moments.lean) treats the number of matched neighbors on an interval of length $n$ contained in the set of $r$ heights. In the binomial moment of order $j+1$, omit the last path edge or require it and use the moment of order $j$ on the first $n-2$ heights. The resulting numerator is $\binom{n-j}{j}$. Outside the packing range it vanishes. The truncated natural-number factors used for the denominator stay positive even there. [Bonferroni](Bonferroni.lean) uses the fourth-order inequality with **all** $r$ heights, including $r=4,6$. The counting form also handles empty fibres.

[SlotMatch](SlotMatch.lean) and [FreeLabels](FreeLabels.lean) construct the involutions on the original assigned deals. The height interval contains no basepoint. Each pair of free slots stays together. Relabelling is done before filtering out neighbors. [EvenSide](EvenSide.lean) chooses $[2,a+2)$ if the basepoint lies outside the short interval and $[a+4,N)$ otherwise. The latter includes $t=0$ and any additional odd-length case included by the coarse layer bound. The code uses the existing elimination of $t=1$. The two disjoint unions at fixed $t$ use uniqueness of the base height and occupied slots. For different $t$ only an upper bound on the union is needed. [CyclicLoss](CyclicLoss.lean) uses the marking count and sharp tail estimate on these restricted sets.

## The switch

[SteinSeries](SteinSeries.lean) gives a series proof of the Poisson equation. Put $z=2N/(N-1)$, $f(0)=f(1)$ and, for $k\ge1$,

$$
f(k)=e^{-z}\sum_{j\ge0}\frac{z^j(k-1)!}{(k+j)!}.
$$

In [SteinGradient](SteinGradient.lean) the terms of $kz(f(k)-f(k+1))$ are $e^{-z}z^{j+1}(j+1)k!/(k+j+1)!$. They are nonnegative and decrease in $k\ge1$. Hence $0\le kz(f(k)-f(k+1))\le 1-f(1)\le13/21$.

For a linear permutation $p$, let $d$ be the position of the height immediately above $p_0$, modulo $N$. [ArcFlip](ArcFlip.lean) and [EdgeCount](EdgeCount.lean) reverse positions $1,\ldots,d$ and compare the two changed boundary edges. For $d=1,N-1$ the number of common edges is unchanged. [SplitSlot](SplitSlot.lean) and [SizeBias](SizeBias.lean) map each sector bijectively to the forward sector $d=1$. This deterministic output is uniform on the forward sector. The reverse sector has the same distribution of counts by full reversal. These facts suffice for the size-bias identity.

[Exposure](Exposure.lean) and [ChangedPairs](ChangedPairs.lean) interchange free positions. Each possible lost adjacency costs at most $1/(N-2)$ off the two end sectors. The possible new adjacency costs at most $2/(N-3)$, with one additional position held fixed. [ErrorSum](ErrorSum.lean) bounds the two signs separately. The endpoints contribute a nonpositive error. The absolute bound before changing the exponential is $3(13/21)/N$. [ErrorProbability](ErrorProbability.lean) adds $9/(28N)$ and passes to the cyclic quotient.

## Reproduction and scope

The [additional proof runner](../../checks/extra_proofs.py) checks these 18 modules and the fixed-cut proofs using the original project dependencies, including `Mathlib.Analysis.SpecificLimits.Normed`. See the [verification log](../../../03_VERIFICATION_LOG.md) for the complete command. The [finite diagnostics](../../checks/extra_examples.py) enumerate all linear permutations at sizes 5, 7 and 9 and check moments by a separate matching recursion. The asymptotic expansions and the covering probability remain written arguments.
