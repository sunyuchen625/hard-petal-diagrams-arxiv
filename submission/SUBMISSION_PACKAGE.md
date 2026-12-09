# Submission Package: *Mediterranean Journal of Mathematics* (`journalId=9`)

**Detected axes:** `task=submission-package`, `paper_type=research`, `language=zh-to-en`, `journal=Mediterranean Journal of Mathematics (Springer/Birkhäuser, journalId=9)`

**Official sources verified:**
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

**Status:** `ready`

All required author metadata, ORCIDs, corresponding-author designation, declarations, public repository release (`https://github.com/sunyuchen625/hard-petal-diagrams-arxiv`, tag `v1.0.0`), and manuscript formatting checks are finalized and synced across `paper/main.tex`, `paper/main.pdf`, and `submission/`.

- **Peer review model:** Single-anonymous (verified on `ethics-and-disclosures` — no manuscript or repository anonymization required).
- **Authors:**
  1. **Yuchen Sun** *(Corresponding Author)* — Ocean University of China, Qingdao, China; Email: `yuchensun@stu.ouc.edu.cn` (alt. `sunyuchen625@gmail.com`); ORCID: `0009-0000-5839-061X`
  2. **Cheng Chen** *(Submitting / Contact Author)* — Ocean University of China, Qingdao, China; Email: `chencheng5999@stu.ouc.edu.cn`; ORCID: `0009-0006-0696-5948`

---

## 2. Deliverable matrix

| Item | Status (for *MedJM*) | Source / Readiness | File |
|---|---|---|---|
| Main manuscript (LaTeX + PDF) | **Required** (editable `.tex`/`.bib` source mandatory) | Complete & compiled | `paper/main.tex`, `paper/main.pdf` |
| Anonymous manuscript | **Not required** (single-anonymous peer review) | Verified on `ethics-and-disclosures` | N/A |
| Title page & metadata | **Required** | Complete & compiled | `submission/title-page-and-declarations.tex` / `.pdf` |
| Initial cover letter | **Recommended** | Complete & compiled | `submission/initial-cover-letter.tex` / `.pdf` |
| Data & Code Availability | **Required** | Complete (public repo `v1.0.0`) | Section 3.1 & `paper/main.tex` |
| Funding & Competing Interests | **Required** (portal UI + manuscript) | Complete (`No funds...`; no conflicts) | Section 3.2 & `paper/main.tex` |
| Author Contributions | **Required in portal UI** + manuscript | Complete (CRediT & free text) | Section 3.3 & `paper/main.tex` |
| AI Use Declaration | **Required** | Complete (`GPT 6.2 Astra` & `Gemini 4 Neon&Carbon`) | Section 3.4 & `paper/main.tex` |
| Ethics / Consent Statements | **Included (`Not applicable`)** | Complete | Section 3.5 & `paper/main.tex` |
| Ready-to-send summary for Cheng Chen | Ready to copy & submit | Complete | Section 3.7 |

---

## 3. Ready-to-Paste Submission Materials

> **Important *MedJM* Portal Rule (`Submitting Declarations`):**
> *"Author Contribution information and Competing Interest information must be provided at submission via the submission interface. Only the information submitted via the interface will be used in the final published version."*
> Funding information must also be entered in the submission interface (for CrossMark) **and** match the manuscript's `Statements and Declarations` section.

### 3.1 Data and Code Availability Statements (with `中文核对`)

#### Inventory & Access Route Classification
| Supporting material | Location | Access route | Status |
|---|---|---|---|
| Proofs, constructions, transcripts, Tables 1–4, 6–10 | `paper/main.tex` | `within paper or supplement` | Complete |
| Lean 4 formalization (`v4.36.0`, 8 modules in `lean/HardPetal/`, 29 audited declarations in `Main.lean`, zero `sorry`/`native_decide`, zero external dependencies) | `lean/` | `public repository` | Public & archived (`v1.0.0`) |
| Python verification & Monte Carlo scripts (`verify_all.py`, `verify_small_n.py`, Python stdlib only, deterministic PRNG seed `20261126`) | `scripts/` | `public repository` | Reproduces Table 5, Figure 3, Remark 6.3, Appendix B/C |
| Build & verification log | `paper/verification.log` | `public repository` | Complete |
| Prior published examples ($\alpha,\beta,\gamma$, $N\le 9$ unknots; Adams 11-petal unknot & minimal $4_1$) | Literature | `reused public source` | Cited in `references.bib` (`Vernitski2026Hard`, `Adams2015Petal`) |
| Empirical / human / animal / third-party restricted datasets | None | `not applicable` | Purely theoretical & computational |

#### Ready-to-Paste Statements (synced with `paper/main.tex`)

**Data Availability:**
```text
This theoretical and computational study did not generate or analyse empirical datasets. All mathematical proofs, explicit constructions, finite enumerative counts, and reduction transcripts supporting the findings are included within the article and its appendices. All computational outputs (including the 50,000-sample Petaluma Monte Carlo estimates generated with deterministic seed 20261126, exact enumerations for N = 5, 7, 9, and Lean 4 axiom-audit logs) are reproducible from the accompanying formalization and verification code.
```

**Code Availability:**
```text
The complete Lean 4 formalization (v4.36.0, zero external dependencies, verifying 29 selected declarations in HardPetal/Main.lean without sorry or native_decide) and the standard-library Python verification scripts (verify_all.py and verify_small_n.py in scripts/, Python >= 3.9) are publicly available and archived at https://github.com/sunyuchen625/hard-petal-diagrams-arxiv (release v1.0.0).
```

**中文核对：**
- **核心含义**：本研究不涉及实证数据集；全部数学证明、显式构造、枚举计数与归约序列均已包含在正文与附录中；所有计算输出（含固定种子 `20261126` 的 50,000 次 Monte Carlo 模拟、`N=5,7,9` 穷举及 Lean 4 公理审计日志）均可由已公开并归档至 GitHub（`v1.0.0`）的 Lean 4 与 Python 脚本完全复现。
- **需要作者确认**：无（若后续需额外生成 Zenodo DOI，可在 GitHub 开启 Zenodo 集成后自动绑定 `v1.0.0` 发布）。

---

### 3.2 Funding & Competing Interests (`经费与利益冲突声明`)

**Funding:**
```text
No funds, grants, or other support was received.
```

**Competing Interests:**
```text
The authors have no relevant financial or non-financial interests to disclose.
```

---

### 3.3 Author Contributions (`作者贡献`)

#### Format 1 — CRediT Taxonomy (for Snapp submission portal)
```text
Conceptualization: Yuchen Sun;
Methodology: Yuchen Sun;
Formal analysis: Yuchen Sun;
Software: Yuchen Sun;
Writing – original draft: Cheng Chen;
Visualization: Cheng Chen;
Writing – review & editing: Yuchen Sun, Cheng Chen.
```

#### Format 2 — Free Text (synced in `paper/main.tex`)
```text
Yuchen Sun conceived the study, developed the mathematical proofs, and implemented the Lean 4 formalization and Python verification scripts. Cheng Chen drafted and wrote the manuscript and prepared the figures. Both authors reviewed, revised, and approved the final version of the manuscript.
```

---

### 3.4 AI Use Declaration (`AI使用声明`)

```text
During the preparation of this work, the authors used GPT 6.2 Astra for proof assistance and Gemini 4 Neon & Carbon for manuscript writing assistance. All mathematical claims, proofs, definitions, citations, TikZ figures, and final text were critically reviewed and verified by the authors. Moreover, all formal certificates in Lean 4 (v4.36.0) pass deterministic kernel type-checking without sorry or native_decide, and all finite checks and seeded Monte Carlo computations execute independently without AI dependencies. The authors take full responsibility for the originality, accuracy, and integrity of the published work.
```

---

### 3.5 Ethics Approval and Consent
```text
Not applicable.
```

---

### 3.6 Initial Cover Letter & Title Page

- Cover letter: `submission/initial-cover-letter.tex` & `submission/initial-cover-letter.pdf`
- Title page & declarations: `submission/title-page-and-declarations.tex` & `submission/title-page-and-declarations.pdf`

---

### 3.7 Ready-to-Send Summary for Cheng Chen (`可直接发给二作陈铖的最终投稿清单`)

```text
投稿材料已全部定稿并同步更新到 GitHub 公开仓库（https://github.com/sunyuchen625/hard-petal-diagrams-arxiv ，release v1.0.0），你可以在 https://submission.nature.com/new-submission/9/3 直接提交：

【1. 作者与投稿分工（该刊为单盲审稿，无需匿名）】
- 论文标题：Rigidity Obstructions, the Hard-Unknot Spectrum, and Asymptotic Rigidity of Petal Diagrams of Knots
- 作者 1（Corresponding Author 通讯作者）：Yuchen Sun
  单位：Ocean University of China, Qingdao, China
  邮箱：yuchensun@stu.ouc.edu.cn（备用 sunyuchen625@gmail.com）
  ORCID：0009-0000-5839-061X
- 作者 2（Submitting / Contact Author 代理提交）：Cheng Chen
  单位：Ocean University of China, Qingdao, China
  邮箱：chencheng5999@stu.ouc.edu.cn
  ORCID：0009-0006-0696-5948
- 关键词（6个）：Petal diagrams, hard unknot diagrams, Reidemeister moves, Petaluma model, monotonic simplification, Lean 4 formal verification
- MSC 2020：Primary 57K10; Secondary 68R05, 68V20, 57K14

【2. 上传文件】
- 稿件源文件（必须全部上传）：paper/main.tex、paper/references.bib、paper/main.bbl（及 paper/main.pdf）
- 独立 Title Page（若系统单独索取）：submission/title-page-and-declarations.pdf
- 投稿信（Cover Letter）：submission/initial-cover-letter.pdf（或直接复制文中英文文本）

【3. 数据与代码可用性声明（Data & Code Availability）】
- Data Availability：
  This theoretical and computational study did not generate or analyse empirical datasets. All mathematical proofs, explicit constructions, finite enumerative counts, and reduction transcripts supporting the findings are included within the article and its appendices. All computational outputs (including the 50,000-sample Petaluma Monte Carlo estimates generated with deterministic seed 20261126, exact enumerations for N = 5, 7, 9, and Lean 4 axiom-audit logs) are reproducible from the accompanying formalization and verification code.
- Code Availability：
  The complete Lean 4 formalization (v4.36.0, zero external dependencies, verifying 29 selected declarations in HardPetal/Main.lean without sorry or native_decide) and the standard-library Python verification scripts (verify_all.py and verify_small_n.py in scripts/, Python >= 3.9) are publicly available and archived at https://github.com/sunyuchen625/hard-petal-diagrams-arxiv (release v1.0.0).

【4. 经费与利益冲突声明（Funding & Competing Interests，需在系统界面填报）】
- Funding：No funds, grants, or other support was received.
- Competing Interests：The authors have no relevant financial or non-financial interests to disclose.

【5. 作者贡献（Author Contributions，需在系统界面填报）】
- CRediT 勾选：
  Conceptualization: Yuchen Sun; Methodology: Yuchen Sun; Formal analysis: Yuchen Sun; Software: Yuchen Sun; Writing – original draft: Cheng Chen; Visualization: Cheng Chen; Writing – review & editing: Yuchen Sun, Cheng Chen.
- 文本补充（正文一致版本）：
  Yuchen Sun conceived the study, developed the mathematical proofs, and implemented the Lean 4 formalization and Python verification scripts. Cheng Chen drafted and wrote the manuscript and prepared the figures. Both authors reviewed, revised, and approved the final version of the manuscript.

【6. AI 使用声明】
During the preparation of this work, the authors used GPT 6.2 Astra for proof assistance and Gemini 4 Neon & Carbon for manuscript writing assistance. All mathematical claims, proofs, definitions, citations, TikZ figures, and final text were critically reviewed and verified by the authors. Moreover, all formal certificates in Lean 4 (v4.36.0) pass deterministic kernel type-checking without sorry or native_decide, and all finite checks and seeded Monte Carlo computations execute independently without AI dependencies. The authors take full responsibility for the originality, accuracy, and integrity of the published work.
```

---

## 4. `AUTHOR_INPUT_NEEDED:` Remaining Checklist

None — all required administrative metadata and statements are complete.

---

## 5. Cross-file consistency checks & *MedJM* Official Guideline Audit

| Check | Official *MedJM* (`journalId=9`) rule | Current state | Status |
|---|---|---|---|
| **Peer review mode** | Single-anonymous (`ethics-and-disclosures`) | Identified manuscript & public repository | **Pass** |
| **Author metadata & ORCIDs** | All authors, affiliations, active emails, Corresponding Author clearly indicated, 16-digit ORCIDs | `Yuchen Sun` (Corresponding, ORCID `0009-0000-5839-061X`) & `Cheng Chen` (Submitting, ORCID `0009-0006-0696-5948`) | **Pass** |
| **Abstract length** | **150 to 250 words**; no undefined abbreviations or unspecified references | **226 rendered words** | **Pass** |
| **Keywords** | **4 to 6 keywords** | **6 keywords** | **Pass** |
| **Figures & grayscale** | Non-color pictures / grayscale print readability; free online color | Fig. 1 dashed wrap arrow; Fig. 2 dotted/solid/dashed curves; Fig. 3 distinct line styles + circle/square markers | **Pass** |
| **Statements & Declarations** | `Statements and Declarations` before References + portal entry | All 7 subsections complete and synced across `paper/main.tex` & `submission/` | **Pass** |
| **Public Code Archive** | Reviewer & reader access to supporting code | Public GitHub repo `https://github.com/sunyuchen625/hard-petal-diagrams-arxiv` + release `v1.0.0` | **Pass** |
| **MSC codes & `birkjour.cls`** | `birkjour.cls` v6.0 required after acceptance; defines `\subjclass#1` (no `[2020]` arg) | Currently `amsart` with `\subjclass[2020]{...}` (convert to `birkjour.cls` upon acceptance or if requested) | **Note** |
| **Page length** | *MedJM* `aims-and-scope`: *"generally, no more than 20 printed pages"* | **33 pages** in `amsart` (includes Appendices A–C and verification tables) | **Advisory note** |
