# Mediterranean Journal of Mathematics 投稿材料

**Obstructions to simplifying petal diagrams of knots**

Yuchen Sun and Cheng Chen · Ocean University of China, Qingdao, China

**本地候审稿。** 供两位作者逐项复核。作者贡献与 AI 说明沿用原文，尚未据本次工作签认。不要直接提交。确需修改的候选文字及依据见[作者核准清单](../overnight_artifacts/BLOCKERS_FOR_HUMAN.md)及[投稿策略](../overnight_artifacts/05_MEDJM_ACCEPTANCE_STRATEGY.md)。

| 系统字段 | 填写内容 |
|---|---|
| Corresponding author | Yuchen Sun · yuchensun@stu.ouc.edu.cn · ORCID 0009-0000-5839-061X |
| Submitting author | Cheng Chen · chencheng5999@stu.ouc.edu.cn · ORCID 0009-0006-0696-5948 |
| Keywords | Petal diagrams, unknot diagrams, torus knots, Petaluma model, monotonic simplification |
| MSC 2000 | Primary 57M25, Secondary 05A16, 68R05 |
| MSC 2020（若系统指定） | Primary 57K10, Secondary 05A16, 68R05 |

## 系统摘要

Every knot has petal diagrams that must grow before they can be shortened. Fix a minimal petal word of length p(K) for a knot K. At every odd size N ≥ p(K)+8 we construct a diagram of K for which the least peak on a path to the given word is N+2. One insertion suffices. At every odd N ≥ 5p(K)+4 we also realize the least peak N+4. In each case even the first decrease costs the full increase. Thus both costs occur for the unknot at every odd size from nine on. The constructions replace strands by blocks consecutive in two cyclic orders. The stronger obstruction holds when every chord meets another in each induced matching on the height circle. For the doubling permutation j ↦ 2j mod N, N ≥ 7, the least peak for a first decrease is N+4 or N+2 according as N is 1 or 3 modulo four. In the Petaluma model the chord obstruction has limiting probability e⁻³, while the probability that no shorter word is reachable within the original size tends to e⁻².

## 投稿文件

[投稿入口](https://submission.nature.com/new-submission/9/3)目前使用 Snapp。先核对系统显示的期刊和上传栏位。请在两位作者完成[签认](../overnight_artifacts/BLOCKERS_FOR_HUMAN.md)后重新生成文件。

- 将 [MedJM 主稿源包](packages/medjm-main.zip) 作为可由 pdfLaTeX 编译的 ZIP 放入主稿栏，待系统自动生成 PDF。主稿是一个可编辑的 `main.tex`，内嵌 TikZ 和由 BibTeX 生成的参考文献。将系统返还的审稿 PDF 与[英文定稿样张](../paper/main.pdf)逐页比对。原始 [TeX](../paper/main.tex)、[文献库](../paper/references.bib)和 [BBL](../paper/main.bbl) 保留供编辑使用。
- **Online Resource 1** 选带结构标签和 MathML 的 [ESM_1.pdf](ESM_1.pdf)，按[出版社无障碍要求](https://www.springernature.com/gp/policies/accessibility-figures-images)核准。常规 [supplement.pdf](../paper/supplement.pdf) 供与可编辑源包核对。按实际补充栏提供 [pdfLaTeX 可编辑源包](packages/medjm-supplement.zip)。若需重建带标签版，另有 [LuaLaTeX 源文件](accessible/supplement.tex)及 [BBL](accessible/supplement.bbl)，勿混入主稿 ZIP。若需说明，可填 *Explicit reductions, cyclic edge lists, geometric details and finite counts.* 原 [TeX](../paper/supplement.tex) 和 [BBL](../paper/supplement.bbl) 共用主稿文献库。
- 单独上传图件时，使用 600 dpi 无压缩灰度 TIFF [图 1](Fig1.tif) 和 [图 2](Fig2.tif)。请逐图核准[替代文字](figure-alt-text.md)，尤其是交叉顺序及图 2(c) 的两个固定点。[投稿信草稿](initial-cover-letter.pdf)与[标题页及声明](title-page-and-declarations.pdf)供相应栏位使用。投稿信需另补经核准的全体作者同意和正式未发表确认，说明公开早稿并重编日期。
- 期刊要求各轮提交可编辑源文件。经费、作者贡献和利益冲突须在系统内填写，后两项的出版文字取自系统。初投稿可用 AMS-LaTeX，录用后转 Birkhäuser 版式。常规篇幅为不超过 20 个印刷页。[投稿指南](https://link.springer.com/journal/9/submission-guidelines) · [办刊说明](https://link.springer.com/journal/9/aims-and-scope) · [Snapp](https://www.springernature.com/gp/snapp/submitting/how-to-submit) · [LaTeX 支持](https://www.springernature.com/gp/authors/campaigns/latex-author-support)

## 代码附件

本轮 [Lean 纯源码包](../overnight_artifacts/medjm-lean/medjm-lean.zip) 可独立解压使用，顶层 `README.md` 给出准备依赖和运行核验的命令。[13 条命题](../lean/MedJM/Article.lean)与[证明指南](../lean/MedJM/README.md)列明前提及外引边界。核对附件时以[本轮哈希](../overnight_artifacts/medjm-lean/packaging.log)为准。原有 `petal-review.zip` 保留作历史记录，arXiv 工作已暂停。

两位作者批准发布后，请让文中给出的仓库能取得与压缩包一致的版本。如果先向编辑提供快照，请据实说明获取方式及公开状态。代码包与期刊的主文、补件可编辑源包分开提供。本轮未向期刊提交，也未推送到公开仓库。

## 系统声明

无经费、无利益冲突已经确认。系统填写沿用下列原文。

**Funding**

The authors received no funding for this work.

**Competing interests**

The authors declare no competing interests.

**Author contributions**

Yuchen Sun conceived the study, developed the proofs, and wrote the Lean and Python code. Cheng Chen wrote the first draft and prepared the figures. Both authors revised the manuscript.

原稿提供以下 CRediT 映射，须由两位作者逐项确认。如系统使用 CRediT，Yuchen Sun 填 Conceptualization、Methodology、Formal analysis、Investigation、Software、Validation，Cheng Chen 填 Writing – original draft、Visualization，两位作者均填 Writing – review & editing。

**Data and code availability**

The supplement gives explicit paths, tables and geometric details. The project repository is <https://github.com/sunyuchen625/hard-petal-diagrams-arxiv>. The Lean 4 proofs cover the obstructions and constructions of Theorems 1.1–1.5, the paths and counts in Sections S1, S2 and S4, and all four asymptotic formulas and three finite bounds in Theorem 5.1. They realize petal words as polygonal knots and prove invariance under the moves by PL ambient isotopy. For Lemma 3.2 the formal proof returns from the displaced diagram to the grid and moves its strands into braid position, avoiding the extension across complementary disks in Section S3. The cited general results on the existence of petal presentations, completeness of the moves and petal numbers of torus knots are external to the formalization. The script lean/check-medjm.py checks the proofs.

**Use of artificial intelligence**

The authors used Codex (GPT 6.3 Astra) during preparation and revision to assist with proof development and checking, computations, Lean formalization, figure coordinate and crossing checks, and editing, and Gemini 4 Neon and Carbon to assist with drafting. Both authors reviewed and verified all mathematical arguments, code, and text, and take full responsibility for the paper.

系统若单列 Ethics approval 或 Consent，请由作者根据实际研究对象核实 *Not applicable* 是否适用。

投稿信只在两位作者确认原创、未在其他期刊发表或审理及同意本次提交后使用。核对稿内通讯地址、两位作者 ORCID、联系邮箱、署名顺序、分工及 AI 使用说明，并将与投稿稿件对应的源文件和验证脚本同步至文中链接的[公开仓库](https://github.com/sunyuchen625/hard-petal-diagrams-arxiv)。
