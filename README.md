# Rigidity Obstructions, the Hard-Unknot Spectrum, and Asymptotic Rigidity of Petal Diagrams of Knots

This repository accompanies the manuscript **"Rigidity Obstructions, the Hard-Unknot Spectrum, and Asymptotic Rigidity of Petal Diagrams of Knots"**, which develops a unified parity-locking theory of combinatorial complexity barriers in single-multi-crossing petal projections of unoriented tame knots in oriented $S^3$, addressing structural and asymptotic aspects of Questions 7.1, 7.3, and 7.4 from Alexei Vernitski's *"Some petal diagrams of the unknot are hard"* (`arXiv:2610.01596`, Sections 6–7; Question 7.2 on local move formulations is outside the scope of the paper) and building on the petal-number framework of Adams et al. (`arXiv:1208.5742`).

## Main Results

1. **Rigidity and 1-Step Super-Rigidity Obstructions (Theorem 1.1):**
   - For a nonminimal diagram $p$, rigidity of its dihedral orbit $S_0$ gives $e_{\mathcal{M}}(p)\ge2$. If in addition $S_1=\mathsf{T}^+(S_0)$ admits no crossing exchange, the insertion–deletion collapse and the height-cut argument give $e_{\mathcal{M}}(p)\ge4$. For $\gamma$, the paper checks $2{,}916$ words in $S_1$ in place of the $3{,}168$ words in its dihedral closure. Lean proves bounded unreachability from the unshifted hypothesis in `super_rigid_locks_auto`, used for $L_9$ and $L_{13}$. The Lean certificate for $\gamma$ uses dedicated finite checks on the shifted layer.
2. **Hard Torus-Knot Families and Modulo-4 Dichotomy (Theorem 1.2):**
   - $L_N(j) \equiv 2j \pmod N$ has a dihedral orbit consisting of one cyclic class, is universally $\mathcal{M}$-rigid for all odd $N \ge 5$, and represents $T(2, +(2k+1))$ ($N = 4k+1$) and $T(2, -(2k+1))$ ($N = 4k+3$).
   - Combining $p(T(2, \pm(2k+1))) = 2k+3$ with universal rigidity proves that **$L_N$ is $\mathcal{M}$-hard ($e_{\mathcal{M}}(L_N) \ge 2$) for every odd $N \ge 7$** (starting strictly below the unknot threshold $N = 9$, while $L_5$ is minimal with $e_{\mathcal{M}}(L_5) = 0$).
   - **Modulo-4 dichotomy:** Every $L_{4k+1}$ ($k \ge 2$) is 1-step super-rigid with $e_{\mathcal{M}}(L_{4k+1}) \ge 4$ across infinitely many prime torus knots (with exact equality $e_{\mathcal{M}}(L_9) = e_{\mathcal{M}}(L_{13}) = 4$), whereas every $L_{4k+3}$ ($k \ge 1$) peels two petals in four $\mathcal{M}_0$-moves within $N+2$ petals (with exact equality $e_{\mathcal{M}}(L_7) = e_{\mathcal{M}}(L_{11}) = e_{\mathcal{M}}(L_{15}) = 2$). For $k\ge2$, mirror symmetry gives both types of diagrams for each chirality of $T(2,2k+1)$.
   - Perturbing $L_{4k+1}$ into $\alpha_{2k}$ ($N = 4k+1$) breaks super-rigidity to give an $(N+2)$-petal descent $\alpha_{2k} \to L_{4k-7}$ ($k \ge 3$) and exact excess $e_{\mathcal{M}}(\alpha_{2k}) = 2$ for $k \in \{2, 3, 4, 5\}$.
   - The $9$-petal word $(0,4,8,1,5,7,2,6,3)$ is a certified hyperbolic $4_1$ diagram with $e_{\mathcal{M}}=4$, supported by an explicit $13$-petal reduction transcript and the published minimal representative of $4_1$.
3. **Hard Unknot Diagrams in the Odd-Petal Model (Theorem 1.3):**
   - For odd $N$, hard unknot petal diagrams exist exactly for $N\ge9$. The explicit family $\Omega_N$ has excess two at each such $N$. Adams et al.'s 11-petal unknot diagram also has excess two.
4. **Asymptotic Rigidity in the Petaluma Model (Theorem 1.4, cf. Question 7.3):**
   - Both rigidity probabilities tend to $e^{-2}$ as odd $N\to\infty$. Classical round-table adjacency avoidance gives $\mathbb{P}_N(A_N)=e^{-2}+O(N^{-1})$. The exchange estimate $\mathbb{P}_N(A_N\cap B_N)\le 3N/((N-2)(N-6))$ implies $\mathbb{P}_N(B_N\mid A_N)=O(N^{-1})$.
   - Explicitly separates combinatorial **rigidity** from topological **hardness** (which additionally requires $p(K) < N$): exhaustive counts at $N = 5, 7, 9$ show that minimal diagrams account for $2/2 = 100\%$ ($N = 5$), $44/46 \approx 95.65\%$ ($N = 7$), and at least $2{,}060/2{,}530 \approx 81.42\%$ ($N = 9$) of all $\mathcal{M}$-rigid diagrams.

## Repository Layout

- `paper/` — LaTeX manuscript (`main.tex`), bibliography (`references.bib`), compiled `main.bbl` / `main.pdf`, and arXiv submission tarball (`arxiv_bundle.tar.gz`).
- `lean/` — Zero-`sorry`, zero-`native_decide`, zero-external-dependency Lean 4 (`v4.36.0`) formalization. `HardPetal/Main.lean` audits a **selected set of 29 declarations** (not every theorem in the source tree) solely against `[propext, Classical.choice, Quot.sound]`; Lemma 3.1(3), the forced even-arc criterion, is not formalized:
  - `HardPetal/Basic.lean` & `HardPetal/Moves.lean`: Petal words, dihedral symmetries, formal $\mathcal{M}$-moves, bounded reachability, and sound transcript checker.
  - `HardPetal/Obstruction.lean`: General obstruction theory (`closed_set_unreachable`, `rigid_orbit_locks`, `rigid_orbit_locks_canon`, `super_rigid_locks`, `super_rigid_locks_auto`).
  - `HardPetal/LinearFamily.lean`: Universal bounded unreachability of shorter words from $L_{2n+1}$ at bound $2n+1$, and finite excess certificates for $L_7,L_9,L_{11},L_{13},L_{15}$. The knot types and minimal target lengths follow from the paper.
  - `HardPetal/GammaData.lean`, `HardPetal/GammaSuperRigid.lean`, & `HardPetal/UnknotSpectrum.lean`: Certified reductions and lower bounds for $\gamma$, $\Omega_N$ at $N=9,11,13,15$, Adams et al.'s 11-petal unknot, and $\alpha_4,\alpha_6,\alpha_8,\alpha_{10}$. The all-parameter $\alpha_{2k}$ descent is proved in the paper.
- `scripts/verify_all.py` — Ancillary Python verification suite checking finite instances of the analytic arguments and explicit reduction formulas, including the exchange-edge census for $\Omega_N$, and reproducing the 50,000-sample Petaluma Monte Carlo table.
- `scripts/verify_small_n.py` — Exact small-$N$ reproduction for Remark 6.3: canonical-word and rigidity counts at $N=5,7,9$, Jones-exclusion minimality counts, the winding-matrix Alexander check, and the certified $4_1$ transcript.

## Verification Commands

The Python verifiers require Python 3.9 or newer and should be run without `-O`.

### From the repository root

```bash
# 1. Lean 4 formal verification (Lean 4 v4.36.0)
(cd lean && lake build && lake env lean HardPetal/Main.lean)

# 2. Ancillary Python checks & Monte Carlo reproduction
python3 -I scripts/verify_all.py && python3 -I scripts/verify_small_n.py

# 3. Compile manuscript PDF
(cd paper && pdflatex -interaction=nonstopmode main.tex \
  && bibtex main \
  && pdflatex -interaction=nonstopmode main.tex \
  && pdflatex -interaction=nonstopmode main.tex)

```

### From the root of the extracted arXiv archive

```bash
shasum -a 256 -c anc/SHA256SUMS
(cd anc/lean && lake build && lake env lean HardPetal/Main.lean)
python3 -I anc/scripts/verify_all.py && python3 -I anc/scripts/verify_small_n.py
pdflatex -interaction=nonstopmode main.tex \
  && bibtex main \
  && pdflatex -interaction=nonstopmode main.tex \
  && pdflatex -interaction=nonstopmode main.tex
```

The archive includes the release build and verification output in
`anc/verification.log`, with the exact Lean and Python versions used.
