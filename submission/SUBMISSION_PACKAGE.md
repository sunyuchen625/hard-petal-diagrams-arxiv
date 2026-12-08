# Submission Package: *Mediterranean Journal of Mathematics* (`journalId=9`)

**Detected axes:** `task=submission-package`, `paper_type=research`, `language=zh-to-en`, `journal=Mediterranean Journal of Mathematics (Springer/Birkhäuser, journalId=9)`

**Official sources verified (2026-12-06):**
- Journal home: <https://link.springer.com/journal/9>
- Pre-submission checklist (8 modules): <https://link.springer.com/pre-submission?journalId=9>
- Submission guidelines: <https://link.springer.com/journal/9/submission-guidelines>
- Aims and scope: <https://link.springer.com/journal/9/aims-and-scope>
- Ethics & disclosures: <https://link.springer.com/journal/9/ethics-and-disclosures>
- Springer Nature Data Availability guidance: <https://www.springernature.com/gp/authors/research-data-policy/data-availability-statements>
- Springer Nature AI Policies (2026): <https://www.springernature.com/gp/policies/editorial-policies/using-ai-in-research> & <https://www.springernature.com/gp/policies/editorial-policies/ai-manuscript-preparation>
- Birkhäuser LaTeX class package (`birkjour.cls` v6.0): <https://media.springer.com/full/springer-instructions-for-authors-assets/zip/814998_birkjour.zip>
- Submission portal: <https://submission.nature.com/new-submission/9/3>

---

## 1. Submission readiness

**Status:** `blocked` (pending author confirmation of administrative facts and manuscript metadata alignment)

**Blocking items before uploading on `submission.nature.com/new-submission/9/3`:**
1. **Second author metadata missing from `paper/main.tex`:** Only `Yuchen Sun` is currently listed in `paper/main.tex`. Second author's full English name, institutional affiliation, email address, and ORCID must be added consistently to both the manuscript and the submission portal.
2. **Corresponding / Contact Author designation & emails missing:** `paper/main.tex` contains no email addresses or ORCIDs. One author must be clearly marked as Corresponding Author with an active email address.
3. **Code/Data persistent archive URL or DOI not yet created/recorded:** `paper/main.tex` and `README.md` currently reference local paths (`lean/`, `scripts/verify_all.py`, `scripts/verify_small_n.py`) and `paper/arxiv_bundle.tar.gz`, with no public repository URL, Zenodo DOI, or arXiv identifier.
4. **Funding, Competing Interests, and AI disclosure choices unconfirmed:** No funding statement, competing-interests confirmation, or AI-use status appears in the repository.
5. **Manuscript format & length mismatches against *MedJM* guidelines (see Section 5):**
   - Abstract length (`268` LaTeX tokens / `299` rendered whitespace tokens vs. **150–250 words** guideline).
   - Keyword count (`7` keywords vs. **4–6 keywords** guideline).
   - No `Statements and Declarations` section yet in `paper/main.tex`.
   - Page length (`33` pages in `amsart` vs. `aims-and-scope` general expectation of **"no more than 20 printed pages"**).
   - `birkjour.cls` compatibility (`\subjclass[2020]` syntax incompatibility in `birkjour.cls` v6.0) and color vs. grayscale figures (`Preparation of Manuscripts` asks for non-color pictures).

---

## 2. Deliverable matrix

| Item | Status (for *MedJM*) | Source or missing input | Draft / Output |
|---|---|---|---|
| Main manuscript (LaTeX + PDF) | **Required** (editable `.tex`/`.bib` source mandatory) | `paper/main.tex` (needs co-author info, `Statements and Declarations`, abstract/keyword check, optional `birkjour.cls` conversion) | `paper/main.tex`, `submission/declarations-snippet.tex` |
| Anonymous manuscript | **Not required** (*MedJM* uses **single-anonymous** peer review) | Verified on `ethics-and-disclosures` | N/A |
| Title page & metadata | **Required** (separate or frontmatter + portal) | Missing 2nd author, emails, ORCIDs, corresponding author | `submission/title-page-and-declarations.tex` |
| Initial cover letter | **Recommended** (editors check cover letter, abstract, conclusion, references per `what-editors-look-for`) | Missing corresponding author contact, arXiv ID, length rationale | `submission/initial-cover-letter.tex` |
| Data & Code Availability | **Required** (mandatory Data Availability under Springer policy; code needed for computational claims) | `lean/`, `scripts/verify_all.py`, `scripts/verify_small_n.py`, missing DOI/URL/license | Section 3.1 below + `中文核对` |
| Funding & Competing Interests | **Required** (both in portal UI and `Statements and Declarations` before References) | `[AUTHOR_INPUT_NEEDED]` | Section 3.2 below |
| Author Contributions | **Required in portal UI** & recommended on title page / `Statements and Declarations` | 2nd author requested drafting/writing & figures (`Screenshot 3`); exact full role split needs confirmation | Section 3.3 below |
| AI Use Declaration | **Required if generative AI shaped content/code/text** (copy-editing alone exempt per *MedJM*, transparent disclosure encouraged by 2026 Springer policy) | `[AUTHOR_INPUT_NEEDED]` | Section 3.4 below |
| Ethics / Consent Statements | **Required heading (`Not applicable`)** when listed in `Statements and Declarations` | Pure math/computational study | Section 3.5 below |
| Suggested / Opposed Reviewers | **Optional** | `[AUTHOR_INPUT_NEEDED]` (requires institutional emails) | Section 3.6 below |
| Highlights / Graphical Abstract | **Not requested** by *MedJM* | N/A | N/A |
| Ready-to-send summary for 2nd author | Requested (`"你把补充完的信息发给我，我来提交"`) | Built from Sections 3–5 | Section 3.7 below |

---

## 3. Draft materials

> **Important *MedJM* Portal Rule (`Submitting Declarations`):**
> *"Author Contribution information and Competing Interest information must be provided at submission via the submission interface. Only the information submitted via the interface will be used in the final published version."*
> Funding information must also be entered in the submission interface (for CrossMark) **and** placed in the manuscript's `Statements and Declarations` section before the references.

### 3.1 Data and Code Availability Statements (with `中文核对`)

#### Inventory & Access Route Classification
| Supporting material | Location in repo | Access route | Notes |
|---|---|---|---|
| Proofs, constructions, transcripts, Tables 1–4, 6–10 | `paper/main.tex` | `within paper or supplement` | Directly contained in manuscript & Appendices A–C |
| Lean 4 formalization (`v4.36.0`, 8 modules in `lean/HardPetal/`, 29 audited declarations in `Main.lean`, zero `sorry`/`native_decide`, zero external dependencies) | `lean/` | `public repository` (target) or `within paper or supplement` (ESM) | Needs persistent DOI/URL (e.g., Zenodo or arXiv `anc/`) |
| Python verification & Monte Carlo scripts (`verify_all.py`, `verify_small_n.py`, Python stdlib only, deterministic PRNG seed `20261126`) | `scripts/` | `public repository` (target) or `within paper or supplement` (ESM) | Reproduces Table 5, Figure 3, Remark 6.3, Appendix B/C checks |
| Build & checksum logs | `paper/verification.log`, `paper/SHA256SUMS` | `public repository` / `within paper or supplement` | Documents exact Lean `v4.36.0` & Python `3.14.6` verification run |
| Prior published examples ($\alpha,\beta,\gamma$, $N\le 9$ unknots; Adams 11-petal unknot & minimal $4_1$) | Literature | `reused public source` | Cited in `references.bib` (`Vernitski2026Hard`, `Adams2015Petal`) |
| Empirical / human / animal / third-party restricted datasets | None | `not applicable` | Purely theoretical & deterministic/seeded computational study |

#### Option A — Recommended (once deposited in Zenodo / GitHub + Zenodo DOI and/or arXiv ancillary files)

**Data Availability** (ready to paste):
```text
This theoretical and computational study did not generate or analyse empirical datasets. All mathematical proofs, explicit constructions, finite enumerative counts, and reduction transcripts supporting the findings are included within the article and its appendices. All computational tables and figure data (including the 50,000-sample Petaluma Monte Carlo estimates generated with deterministic seed 20261126 and exact enumerations for N = 5, 7, 9) are fully reproducible from the accompanying formalization and verification code deposited in [AUTHOR_INPUT_NEEDED: repository name, e.g., Zenodo] at [AUTHOR_INPUT_NEEDED: persistent DOI or URL, e.g., https://doi.org/10.5281/zenodo.XXXXXXX] (and in the arXiv ancillary files at [AUTHOR_INPUT_NEEDED: arXiv URL if applicable]).
```

**Code Availability** (ready to paste, or append to Data Availability if the portal provides a single box):
```text
The complete Lean 4 formalization (Lean v4.36.0, zero external dependencies; modules under lean/HardPetal/ verifying 29 selected declarations in HardPetal/Main.lean against [propext, Classical.choice, Quot.sound] without sorry or native_decide) and the standard-library Python verification scripts (scripts/verify_all.py and scripts/verify_small_n.py, Python >= 3.9), together with the verification log and SHA-256 manifest, are publicly available at [AUTHOR_INPUT_NEEDED: GitHub URL / Zenodo DOI / arXiv ancillary archive] under [AUTHOR_INPUT_NEEDED: open-source license, e.g., MIT License].
```

#### Option B — Temporary (if attaching code as Electronic Supplementary Material at initial submission before minting a Zenodo DOI)
```text
Data sharing is not applicable to this article as no empirical datasets were generated or analysed during the current study; all mathematical proofs, explicit families, enumerations, and reduction transcripts are included within the manuscript and its appendices. The Lean 4 formalization (v4.36.0, zero external dependencies) and Python verification scripts (scripts/verify_all.py and scripts/verify_small_n.py, reproducing all finite checks and the seeded Monte Carlo results with seed 20261126) are provided as supplementary files with this submission for peer review and will be archived in a public repository with a persistent identifier upon publication [AUTHOR_INPUT_NEEDED: confirm if depositing to Zenodo/arXiv prior to submission instead—prefer Option A].
```

**Repository and citation actions:**
- **Strongly recommended before submitting:** Upload `lean/`, `scripts/`, `README.md`, `paper/verification.log`, and `paper/SHA256SUMS` (or `paper/arxiv_bundle.tar.gz`) to Zenodo (or GitHub tagged release linked to Zenodo) to obtain a persistent DOI, and choose an explicit license (`MIT` or `Apache-2.0` for code, `CC BY 4.0` for documentation).
- Because *MedJM* uses **single-anonymous** peer review, repository authorship does **not** need to be anonymized.

**Missing information / risk flags:**
- `GitHub / Zenodo / arXiv` persistent identifier and software license are currently absent from the workspace.
- Avoid citing a mutable GitHub branch alone without a release tag or Zenodo DOI, and avoid `"available upon request"` since all code is self-contained and ready to share.

**中文核对：**
- **核心含义**：本研究属于纯数学与形式化/计算验证研究，不涉及实验或实证数据集；所有证明、构造与归约路径均在正文和附录中给出，Lean 4（v4.36.0，无外部依赖）形式化代码与 Python 验证脚本（含固定随机种子 `20261126` 的 50,000 次 Monte Carlo 模拟）可完全复现全部计算结果。
- **需要作者确认**：
  1. 是否已有或准备先上传 **arXiv** / **GitHub + Zenodo** 获取永久链接或 DOI？（强烈建议先获取 Zenodo DOI 或 arXiv 编号再填进 Option A；若暂未上传，可先选 Option B 并将 `lean/` + `scripts/` 作为投稿补充材料随稿件上传供审稿人核验。）
  2. 代码开源协议选哪一种（如 MIT License / Apache-2.0）？

---

### 3.2 Funding & Competing Interests (`经费与利益冲突声明`)

#### Funding (select one)
- **If no grant/funding support (official Springer wording):**
```text
No funds, grants, or other support was received.
```
  *(Alternative official wording: `The authors did not receive support from any organization for the submitted work.`)*
- **If funded:**
```text
This work was supported by [AUTHOR_INPUT_NEEDED: Funding agency full name, e.g., National Natural Science Foundation of China] (Grant numbers [AUTHOR_INPUT_NEEDED: Grant number(s)]).
```
  *(Note: enter the exact same funding agency and grant number in the Snapp submission portal's Funding step so CrossMark matches the manuscript.)*

#### Competing Interests (official Springer wording)
- **If no financial or non-financial conflicts exist (and neither author is a *MedJM* Editorial Board Member):**
```text
The authors have no relevant financial or non-financial interests to disclose.
```
  *(Alternative official wording: `The authors have no competing interests to declare that are relevant to the content of this article.`)*
- **Mandatory check per *MedJM* `Submitting Declarations`:**
  - Disclose any financial or non-financial interests within the past 3 years (or earlier if reasonably perceived as influencing the work).
  - If either author is an Editorial Board Member or Editor of *Mediterranean Journal of Mathematics*, you **must** declare that status in the Competing Interest field of the submission interface and in the manuscript.

---

### 3.3 Author Contributions (`作者贡献`)

Reflecting the second author's explicit request (*"在写 author contribution 的时候，你把我的贡献写成论文的起草和撰写，以及配图的制作之类的吧"*) alongside the verified work in the repository (`paper/main.tex`, `lean/`, `scripts/`):

#### Format 1 — CRediT Taxonomy (for Snapp submission interface & structured declarations)
```text
Conceptualization: Yuchen Sun;
Methodology: Yuchen Sun;
Formal analysis: Yuchen Sun [AUTHOR_INPUT_NEEDED: add Second Author if they also verified/contributed to proofs];
Software and Formal Verification: Yuchen Sun;
Writing – original draft: [AUTHOR_INPUT_NEEDED: Second Author Full Name] [AUTHOR_INPUT_NEEDED: confirm whether Yuchen Sun co-drafted technical/proof sections];
Visualization: [AUTHOR_INPUT_NEEDED: Second Author Full Name];
Writing – review & editing: Yuchen Sun, [AUTHOR_INPUT_NEEDED: Second Author Full Name].
```
*(Note for Snapp UI: standard CRediT lists 14 fixed roles—`Software` covers the Lean 4 formalization and Python verification scripts; `Visualization` covers figure preparation; `Writing – original draft` covers drafting and writing the manuscript; `Writing – review & editing` covers critical revision. Both authors should confirm that each listed author meets Springer/ICMJE authorship criteria: substantial contribution + drafting/critical revision + final approval + accountability.)*

#### Format 2 — Free Text (for `Statements and Declarations` / Title Page)
```text
Yuchen Sun conceived the study, developed the mathematical proofs, and implemented the Lean 4 formalization and Python verification scripts. [AUTHOR_INPUT_NEEDED: Second Author Full Name] drafted and wrote the manuscript and prepared the figures. Both authors critically revised the manuscript, read and approved the final version, and agree to be accountable for all aspects of the work.
```
*(中文提示：如果正文数学推导部分也由一作初稿撰写、二作负责引言/综述/整体起草整理与配图，可微调为 `...contributed to drafting the technical sections, while [Second Author] drafted and wrote the manuscript and prepared the figures...`，请两位作者确认实际分工表述准确无误。)*

---

### 3.4 AI Use Declaration (`AI使用声明`)

Per *MedJM* `Submission guidelines -> Title Page` and Springer Nature's 2026 risk-assessment policy:
- LLMs cannot be listed as authors.
- *MedJM* explicitly states: *"Use of an LLM should be properly documented in the Methods section (and if a Methods section is not available, in a suitable alternative part) of the manuscript. The use of an LLM (or other AI-tool) for 'AI assisted copy editing' purposes does not need to be declared."*
- Springer Nature's 2026 policy (`AI use in manuscript preparation` & `AI use in research practice`) distinguishes **Green** (assistive language/formatting/summarizing/code scaffolding) and **Amber** (drafting from author input, structuring, code/analytical support under strict human verification), encouraging clear declaration of tool, purpose, and human verification whenever AI went beyond simple copy-editing.
- Note on figures: All 3 figures in `paper/main.tex` (`fig:L7-petal`, `fig:braid-returns`, `fig:petaluma`) are generated directly from deterministic TikZ vector source code inside `main.tex`, not AI-generated raster images.

**Select the single option that accurately describes how this paper was created (do not use an inaccurate template):**

- **Option A — No AI used in research/writing, or solely AI-assisted copy editing:**
```text
No generative artificial intelligence (AI) or large language model (LLM) tools were used to generate mathematical results, proofs, formalizations, code, or figures in this study. (If AI-assisted copy editing was used solely for English grammar, spelling, and readability checks, no formal declaration is required under Mediterranean Journal of Mathematics guidelines; all text was reviewed and verified by the authors, who take full responsibility for the manuscript.)
```

- **Option B — AI used for manuscript drafting support, language refinement, or Lean 4 / Python coding assistance (with full human & formal verification):**
```text
During the preparation of this work, the authors used [AUTHOR_INPUT_NEEDED: AI tool/model name(s) and version(s)] to assist with [AUTHOR_INPUT_NEEDED: e.g., English phrasing and structural organization of the manuscript, and/or Lean 4 and Python script scaffolding]. All mathematical claims, proofs, definitions, citations, TikZ figures, and final text were critically reviewed and verified by the authors. Moreover, all formal certificates in Lean 4 (v4.36.0) pass deterministic kernel type-checking without sorry or native_decide, and all finite checks and seeded Monte Carlo computations execute independently without AI dependencies. The authors take full responsibility for the originality, accuracy, and integrity of the published work.
```

---

### 3.5 Ethics Approval / Consent (`伦理与知情同意声明`)
```text
Ethics Approval: Not applicable.
Consent to Participate: Not applicable.
Consent to Publish: Not applicable.
```
*(Per Springer policy: when including a `Statements and Declarations` checklist, irrelevant biomedical sections should retain the heading and state `Not applicable`.)*

---

### 3.6 Initial Cover Letter (`投稿信` — Ready to Customize)

See editable LaTeX source in `submission/initial-cover-letter.tex`. Plain-text summary for Snapp / PDF upload:

```text
Dear Professor Altomare and Editors,

Please consider our manuscript entitled "Rigidity Obstructions, the Hard-Unknot Spectrum, and Asymptotic Rigidity of Petal Diagrams of Knots" for publication as an Original Research Paper in Mediterranean Journal of Mathematics.

In the odd-petal diagram model of knots under Vernitski's move system M = {T+, T-, X, R, S}, we develop a parity-locking obstruction theory that reduces 1-step super-rigidity (e_M(p) >= 4) to checking the unshifted single-insertion layer T+(S_0) via insertion-deletion collapse and a forced even-arc parity criterion. Applying this mechanism yields: (i) universal M-hardness of the doubling family L_N(j) = 2j mod N for all odd N >= 7 together with a sharp modulo-4 super-rigidity dichotomy across the torus knots T(2, +-(2k+1)); (ii) a complete odd-petal existence characterization for hard unknot diagrams (N >= 9) realized with excess 2 by the explicit family Omega_N, alongside a certified excess-4 nine-petal diagram of the figure-eight knot 4_1; and (iii) a proof that the limiting combinatorial rigidity probability in the uniform Petaluma model is e^{-2}, both with and without dihedral symmetries.

All combinatorial bounded-reachability obstructions and selected finite path certificates are verified without sorry or native_decide in Lean 4 (v4.36.0), and independent Python scripts reproduce all finite enumerations, knot-invariant cross-checks, and Monte Carlo estimates. By bridging low-dimensional topology, enumerative combinatorics, asymptotic probability, and machine-checked formal verification, the paper addresses open questions posed by Vernitski (arXiv:2610.01596) in a self-contained treatment aimed at a broad mathematical readership.

We confirm that this work is original, has not been published previously, and is not under simultaneous consideration elsewhere. Both authors have read and approved the final version of the manuscript.
[AUTHOR_INPUT_NEEDED: Add preprint disclosure if posted on arXiv, e.g.: "A preprint of this manuscript is posted on arXiv (arXiv:XXXX.XXXXX) under [license], and the accompanying Lean 4 and Python verification artifacts are archived at [DOI/URL]."]
[AUTHOR_INPUT_NEEDED: Add brief note if submitting at >20 pages (see Section 5 audit on MedJM's general 20-page guideline).]
The authors declare [AUTHOR_INPUT_NEEDED: no relevant financial or non-financial competing interests to disclose].

Thank you for your consideration.

Sincerely,
[AUTHOR_INPUT_NEEDED: Corresponding Author Name, Affiliation, Email, ORCID]
on behalf of all authors
```

---

### 3.7 Compliant Abstract & Keywords Candidates (for `submission-guidelines` limits)

1. **Abstract (official limit: 150–250 words; no undefined abbreviations or unspecified references):**
   - Current `paper/main.tex` abstract: **268 LaTeX tokens / 299 rendered whitespace tokens** (exceeds 250 words).
   - Ready-to-use trimmed candidate (**218 LaTeX tokens / 219 plain words; strictly < 250 words**):
```latex
\begin{abstract}
A petal diagram is \emph{hard} if every path to a minimal diagram of the same knot visits a longer word; its petal excess is the minimum such length increase. Under the move system $\Msys$ of petal additions, deletions, crossing exchanges, and dihedral symmetries, orbit rigidity implies excess at least two for any nonminimal diagram. We prove that if, moreover, the unshifted single-insertion layer admits no crossing exchange, then the excess is at least four. For Vernitski's excess-four unknot diagram $\gamma$, this reduces the exchange check from $3{,}168$ words in the dihedral closure to $2{,}916$ in the unshifted layer.

The doubling word $L_N(j)=2j\bmod N$ represents $T(2,+(2k+1))$ when $N=4k+1$ and $T(2,-(2k+1))$ when $N=4k+3$. Every $L_N$ with odd $N\ge7$ is hard: $L_{4k+1}$ ($k\ge2$) has excess at least four, while $L_{4k+3}$ ($k\ge1$) reduces by two petals within $N+2$ petals. Perturbations $\alpha_{2k}$ yield an explicit shorter target, and a nine-petal diagram of $4_1$ has excess four. In the odd-petal model, hard unknot diagrams exist exactly for $N\ge9$, realized with excess two by an explicit family $\Omega_N$.

In the uniform Petaluma model, the probability of having no modular deletion adjacency while admitting a dihedral crossing exchange is $O(N^{-1})$. Combined with round-table adjacency avoidance, this yields limiting rigidity probability $e^{-2}$ with or without dihedral symmetries. Lean~4 verifies the combinatorial obstructions and selected finite path certificates.
\end{abstract}
```

2. **Keywords (official limit: 4–6 keywords):**
   - Current `paper/main.tex` has **7** keywords.
   - Trimmed 6-keyword candidate:
```text
Petal diagrams, hard unknot diagrams, Reidemeister moves, Petaluma model, monotonic simplification, Lean 4 formal verification
```

---

### 3.8 Suggested Reviewers Template (Optional per *MedJM*)

Per *MedJM* guidelines: suggest independent researchers (different countries/institutions, no recent collaborations, same institution, or conflict) and provide **institutional email addresses** (or homepage/ORCID/publication-record links).

| Name | Institution | Institutional Email | Expertise fit | Conflict check | Rationale |
|---|---|---|---|---|---|
| `[AUTHOR_INPUT_NEEDED]` | `[Institution]` | `[email@univ.edu]` | Petal diagrams / knot combinatorics | Author confirmation needed (no coauthorship/same inst.) | `[1-sentence rationale]` |
| `[AUTHOR_INPUT_NEEDED]` | `[Institution]` | `[email@univ.edu]` | Grid/braid monotonic simplification or random knots | Author confirmation needed | `[1-sentence rationale]` |
| `[AUTHOR_INPUT_NEEDED]` | `[Institution]` | `[email@univ.edu]` | Formal verification of combinatorics in Lean 4 | Author confirmation needed | `[1-sentence rationale]` |

---

### 3.9 Ready-to-Send Summary for Second Author (`发给二作的投稿填报整理稿`)

以下内容可在补全方括号 `[待确认]` 后直接发给二作用于 `https://submission.nature.com/new-submission/9/3` 提交与更新论文源文件：

```text
我根据 Mediterranean Journal of Mathematics 官网指南（link.springer.com/journal/9/submission-guidelines 及 pre-submission?journalId=9）整理好了本次投稿所需的全部声明与信息，确认下面几项即可直接填报：

【1. 基本信息（需先在正文 .tex 和投稿系统中补充完整）】
- 论文标题：Rigidity Obstructions, the Hard-Unknot Spectrum, and Asymptotic Rigidity of Petal Diagrams of Knots
- 审稿模式：官网确认该刊为单盲审稿（single-anonymous），无需匿名处理稿件和代码库。
- 通讯作者与作者列表：
  1) Yuchen Sun — [学院/系], Ocean University of China, Qingdao, China | Email: [待填] | ORCID: [待填]
  2) [二作英文全名] — [二作单位与城市国家] | Email: [待填] | ORCID: [待填]
  （请明确谁担任 Corresponding Author，谁担任 Submitting/Contact Author；目前 main.tex 中只有一作信息，提交前需将二作加上并补齐邮箱/ORCID。）

【2. 数据与代码可用性声明（Data and Code Availability）】
- 建议先将 lean/、scripts/、verification.log、SHA256SUMS 上传至 Zenodo / GitHub（获取 DOI）或随 arXiv 附属文件发布后填入链接；若暂未生成公开链接，可将代码作为补充材料随投稿系统一并上传：
  Data Availability: This theoretical and computational study did not generate or analyse empirical datasets. All mathematical proofs, explicit constructions, finite enumerative counts, and reduction transcripts supporting the findings are included within the article and its appendices. All computational tables and figure data (including the 50,000-sample Petaluma Monte Carlo estimates generated with deterministic seed 20261126 and exact enumerations for N = 5, 7, 9) are fully reproducible from the accompanying formalization and verification code deposited at [待填：Zenodo DOI / arXiv ancillary 链接，或改为 provided as supplementary files with this submission].
  Code Availability: The complete Lean 4 formalization (Lean v4.36.0, zero external dependencies; modules under lean/HardPetal/ verifying 29 selected declarations in HardPetal/Main.lean against [propext, Classical.choice, Quot.sound] without sorry or native_decide) and the standard-library Python verification scripts (scripts/verify_all.py and scripts/verify_small_n.py, Python >= 3.9) are available at [待填：仓库 URL / Zenodo DOI / supplementary files] under [待填：开源协议，如 MIT License].

【3. 经费与利益冲突声明（Funding & Competing Interests）】
- 注意：官网要求 Funding 和 Competing Interests 既要在投稿系统界面填写，也要放在正文参考文献前的 Statements and Declarations 小节。
- Funding（二选一）：
  无资助：No funds, grants, or other support was received.
  有资助：This work was supported by [基金名称] (Grant numbers [资助编号]).
- Competing Interests（确认无财务/非财务利益冲突，且均非该刊编委）：
  The authors have no relevant financial or non-financial interests to disclose.

【4. 作者贡献（Author Contributions，按你的要求已写入起草撰写与配图制作）】
- 官网提醒：Author Contribution 必须通过投稿界面提交（最终出版以界面提交内容为准）。
- CRediT 格式（系统勾选/填写用）：
  Conceptualization: Yuchen Sun; Methodology: Yuchen Sun; Formal analysis: Yuchen Sun [如二作有参与请补充]; Software and Formal Verification: Yuchen Sun; Writing – original draft: [二作英文全名]; Visualization: [二作英文全名]; Writing – review & editing: Yuchen Sun, [二作英文全名].
- 文本格式（正文 Statements and Declarations 用）：
  Yuchen Sun conceived the study, developed the mathematical proofs, and implemented the Lean 4 formalization and Python verification scripts. [二作英文全名] drafted and wrote the manuscript and prepared the figures. Both authors critically revised the manuscript, read and approved the final version, and agree to be accountable for all aspects of the work.

【5. AI 使用声明（AI Use Declaration）】
- 官网规定：LLM 不能作为作者；若仅用于“AI 辅助文字润色（copy editing）”官网明确无需强制声明；若用于辅助起草、结构整理或代码脚手架，建议按实际情况如实声明工具名称、用途与人工核验过程（目前文中 3 张图均为 TikZ 矢量源码绘制，非 AI 生成图片）。
- 请二选一确认：
  [若未用生成式 AI / 仅简单润色]：No generative artificial intelligence (AI) or large language model (LLM) tools were used to generate mathematical results, proofs, formalizations, code, or figures in this study.
  [若有使用 AI 辅助写作或代码]：During the preparation of this work, the authors used [工具与版本] to assist with [具体用途，如 language refinement / drafting assistance / code scaffolding]. All mathematical claims, proofs, citations, TikZ figures, and final text were independently verified by the authors, and all Lean 4 (v4.36.0) certificates and Python verification scripts pass deterministically without AI dependencies. The authors take full responsibility for the accuracy, originality, and integrity of the manuscript.

【6. 正文提交前还需顺手处理几处官网格式细节】
1. 摘要字数：官网要求 150–250 词，当前 main.tex 摘要约 268–299 词，建议采用已压缩至 ~219 词的版本。
2. 关键词数量：官网要求 4–6 个，当前 main.tex 有 7 个，建议合并为 6 个（把 formal verification 和 Lean 4 合并为 Lean 4 formal verification）。
3. 篇幅提醒：官网 Aims and Scope 写明一般不超过 20 个印刷页，目前 amsart 版为 33 页（改用 birkjour.cls 版心更小会更多），建议评估是否精简附录/表格或与编辑部说明。
4. 模板与插图：官网在 Preparation of Manuscripts 提到使用 `\documentclass{birkjour}`（接收后也强制要求转换）且插图建议非彩色（若线上彩图免费、印刷彩图收费，注意 Fig. 2 目前仅靠蓝/橙色区分曲线，灰度下可能不易分辨，建议加虚线/实线区分）。
```

---

## 4. `AUTHOR_INPUT_NEEDED:` Consolidated Checklist

1. **Second author (`金铖所至`) details:** Full English name (e.g., `Jincheng ...` or actual legal/academic name), affiliation (department, university, city, country), email address, and 16-digit ORCID.
2. **Yuchen Sun details:** Department/School at Ocean University of China, active email address, and 16-digit ORCID.
3. **Corresponding vs. Submitting Author assignment:** Confirm who is Corresponding Author (`paper/main.tex` + portal) and confirm that the second author acts as Submitting/Contact Author if uploading on behalf of both authors.
4. **Repository / Archive PID & License:** Confirm whether `lean/` + `scripts/` + `verification.log` + `SHA256SUMS` will be archived to Zenodo / arXiv ancillary files before submission (supply DOI/URL and open-source license, e.g., MIT) or uploaded directly as supplementary files with the submission.
5. **Preprint disclosure:** Confirm whether `paper/arxiv_bundle.tar.gz` has been (or is being) submitted to arXiv and record its arXiv ID + license once assigned.
6. **Funding:** Confirm "No funds, grants, or other support was received" or supply exact funder name(s) and grant number(s).
7. **Competing Interests:** Confirm "no relevant financial or non-financial interests to disclose" and verify neither author is an Editorial Board Member of *MedJM*.
8. **Author Contributions confirmation:** Confirm exact CRediT mapping (specifically whether Yuchen Sun also shares `Writing – original draft` for technical sections, and whether the second author shares `Writing – review & editing` / `Formal analysis`).
9. **AI Use choice:** Confirm Option A (no AI / copy-editing only) or Option B (specify exact tool/model, version, and scope).
10. **Manuscript pre-submission adjustments:** Confirm (a) adopting the trimmed `<=250`-word abstract and `6`-keyword list, (b) adding `Statements and Declarations` to `paper/main.tex`, (c) whether to convert `\documentclass{amsart}` to `\documentclass{birkjour}` now or after acceptance, (d) how to handle the 33-page length vs. *MedJM*'s 20-page guideline, and (e) adding grayscale-safe line dashing to Fig. 2 (`fig:braid-returns`).
11. **Suggested reviewers (optional):** Supply 2–3 independent experts with institutional emails if desired.

---

## 5. Cross-file consistency checks & *MedJM* Official Guideline Audit

| Check | Official *MedJM* (`journalId=9`) rule | Current state in `paper/main.tex` / repo | Action needed |
|---|---|---|---|
| **Peer review mode** | **Single-anonymous** (`ethics-and-disclosures`) | `main.tex` is non-anonymous | **Pass** — do NOT anonymize manuscript or code |
| **Author metadata** | All author names, affiliations, active email of corresponding author, ORCID, full end-of-paper addresses | Only `Yuchen Sun` + `Ocean University of China, Qingdao, China`; no email, no ORCID, no 2nd author | **Fix required** before submission |
| **Abstract length** | **150 to 250 words**; no undefined abbreviations or unspecified references | `268` LaTeX tokens (`299` `pdftotext` tokens in `main.pdf`) | **Fix recommended** — use trimmed ~219-word candidate in Section 3.7 |
| **Keywords** | **4 to 6 keywords** | **7** keywords in `main.tex` line 60 | **Fix required** — trim to 6 keywords |
| **MSC codes** | `2000 MSC` mentioned on guidelines page; `birkjour.cls` (v6.0) defines `\subjclass#1` (no `[year]` arg) and prints `Mathematics Subject Classification (2010)` | `\subjclass[2020]{Primary 57K10; Secondary 68R05, 68V20, 57K14}` | **Technical warning** — if switching to `birkjour.cls`, remove `[2020]` or update macro; check 2010/2020 code compatibility |
| **LaTeX class & source files** | Editable `.tex` source mandatory at submission; `birkjour.cls` required for final layout after acceptance (and requested under Preparation of Manuscripts) | Uses `\documentclass[11pt]{amsart}` (`birkjour.cls` not installed in local TeX Live; downloadable via `814998_birkjour.zip`) | Decide whether to convert to `birkjour.cls` at initial submission or keep `amsart` until acceptance |
| **Page length** | *MedJM* `aims-and-scope`: *"medium length (generally, no more than 20 printed pages)"* | **33 pages** in `amsart` (`11pt`, `1.05in` margin); `birkjour.cls` (`125mm x 185mm`) will yield ~40+ pages | **Editorial risk** — evaluate condensing/moving exhaustive census tables (App. B) to ESM or explaining in cover letter |
| **Figures & color** | *"Pictures should not be in color, their resolution should be at least 300 dpi, and all used fonts must be embedded."* Online color free; print color incurs author charges | 3 inline TikZ figures (vector PDF, fonts embedded) using blue/red/orange/green; Fig. 2 distinguishes strands only by `blue` vs `orange` | **Recommended fix** — make Fig. 2 curves distinguishable in grayscale (e.g., solid vs dashed/thick-thin) |
| **Declarations** | `Statements and Declarations` before References + portal entry for Author Contributions, Competing Interests, Funding | Not yet present in `paper/main.tex` | **Fix required** — insert `submission/declarations-snippet.tex` after filling placeholders |
| **Open access vs Subscription** | Hybrid journal (no APC under Subscription model; APC applies only if choosing Open Access) | Not specified | Confirm **Subscription** vs **Open Access** at acceptance (or check institutional agreement) |

---

## 6. Next actions (ordered by blocking priority)

1. **[Blocking]** Collect all missing factual fields in Section 4 (`AUTHOR_INPUT_NEEDED`) from both authors (2nd author full name/affiliation/email/ORCID, Yuchen Sun email/ORCID, corresponding author choice, funding, competing interests, AI disclosure choice, and Zenodo/arXiv plan).
2. **[Blocking]** Decide whether to deposit `lean/`, `scripts/`, `README.md`, `paper/verification.log`, and `paper/SHA256SUMS` to Zenodo (for a persistent DOI) and/or submit the arXiv bundle first; insert the real identifier/URL and license into the Data & Code Availability statements.
3. **[Blocking]** Update `paper/main.tex` (and keep `paper/SHA256SUMS` / `paper/arxiv_bundle.tar.gz` synced if re-bundling for arXiv) to add the second author, emails/ORCIDs, `Statements and Declarations` before `\bibliographystyle{amsplain}`, trim keywords to 6, and adopt the `<=250`-word abstract.
4. **[High Priority]** Decide on page length (33 pages vs. 20-page guideline), `birkjour.cls` conversion timing, and grayscale legibility of Figure 2 (`fig:braid-returns`).
5. **[Final]** Send Section 3.9 + updated manuscript source/PDF + compiled `initial-cover-letter.pdf` to the second author to upload via `https://submission.nature.com/new-submission/9/3`, ensuring **Author Contributions**, **Competing Interests**, and **Funding** entered in the web interface match the manuscript verbatim.
