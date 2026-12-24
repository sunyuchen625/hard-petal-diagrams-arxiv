# Mediterranean Journal of Mathematics 投稿材料

**Obstructions to simplifying petal diagrams of knots**

Yuchen Sun and Cheng Chen · Haide College, Ocean University of China, Qingdao 266100, China

**R3 作者确认版。** 通讯与递交分工、作者贡献、研究决定、图表来源、原创、在审状态及本次投稿批准已按作者反馈更新。请使用本页对应的最新源包和 PDF。本文尚未递交。

| 系统字段 | 填写内容 |
|---|---|
| Corresponding author | Yuchen Sun · yuchensun@stu.ouc.edu.cn · ORCID 0009-0000-5839-061X |
| Submitting author | Cheng Chen · chencheng5999@stu.ouc.edu.cn · ORCID 0009-0006-0696-5948 |
| Keywords | Petal diagrams, unknot diagrams, torus knots, Petaluma model, monotonic simplification |
| 期刊稿 MSC 2000 | Primary 57M25, Secondary 05A16, 68R05 |
| 若在线系统只收 MSC 2020 | Primary 57K10, Secondary 05A16, 68R05 |

## 系统摘要

Every knot has petal diagrams that must grow before they can be shortened. Fix a minimal petal word of length p(K) for a knot K. At every odd size N ≥ p(K)+8 we construct a diagram of K for which the least peak on a path to the given word is N+2. One insertion suffices. At every odd N ≥ 5p(K)+4 we also realize the least peak N+4. In each case even the first decrease costs the full increase. Thus both costs occur for the unknot at every odd size from nine on. The constructions replace strands by blocks consecutive in two cyclic orders. The stronger obstruction holds when every chord meets another in each induced matching on the height circle. For the doubling permutation j ↦ 2j mod N, N ≥ 7, the least peak for a first decrease is N+4 or N+2 according as N is 1 or 3 modulo four. In the Petaluma model the chord obstruction has limiting probability e⁻³, while the probability that no shorter word is reachable within the original size tends to e⁻².

## 投稿文件

[期刊准备说明](https://link.springer.com/journal/9/submission-guidelines)的 Preparation of Manuscripts 明示 MSC 2000。[办刊说明](https://link.springer.com/journal/9/aims-and-scope)将 20 个印刷页作为一般篇幅。主文在本地 AMS 与期刊模板下均为 20 页，另有一份补件，普通样张 17 页，带标签的送审版 18 页。递交时请确保主文和带标签补件同时送审。

[投稿入口](https://submission.nature.com/new-submission/9/3)目前使用 Snapp。先核对系统显示的期刊和上传栏位，核对系统回编及附件对审稿人的可见性。

- 将 [MedJM 主稿源包](packages/medjm-main.zip) 作为可由 pdfLaTeX 编译的 ZIP 放入主稿栏，待系统自动生成 PDF。主稿是一个可编辑的 `main.tex`，内嵌 TikZ 和由 BibTeX 生成的参考文献。将系统返还的审稿 PDF 与[英文定稿样张](../paper/main.pdf)逐页比对。原始 [TeX](../paper/main.tex)、[文献库](../paper/references.bib)和 [BBL](../paper/main.bbl) 保留供编辑使用。
- **Online Resource 1** 使用带标签及 MathML 的 [ESM_1.pdf](ESM_1.pdf)。本版由[带标签补件源包](packages/medjm-esm-source.zip)中的 [LuaLaTeX 源](accessible/supplement.tex)和 [BBL](accessible/supplement.bbl) 用 LuaLaTeX 编译，自动检查通过，见 [PDF/UA-2 检验结果](../overnight_artifacts/medjm-lean/publication/ua2.xml)。读屏表现另需实测。[补件样张](../paper/supplement.pdf)与 [pdfLaTeX 补件源包](packages/medjm-supplement.zip) 供编辑核对。两种版式属于同一份补件，只列一次。推荐说明为 *Cyclic reductions, edge classifications, PL isotopies and local probability estimates used in the proofs.* 不要把两套引擎的源文件混入主稿 ZIP。
- 单独上传图件时，使用 600 dpi 无压缩灰度 TIFF [图 1](Fig1.tif) 和 [图 2](Fig2.tif)。请逐图核对[替代文字](figure-alt-text.md)，尤其是交叉顺序及图 2(c) 的两个固定点。[投稿信](initial-cover-letter.pdf)与[标题页及声明](title-page-and-declarations.pdf)供相应栏位使用。投稿信已列全体同意、未发表、未并投与公开早稿。如有变化须先按事实更新。实际递交日用 latexmk -g -pdf initial-cover-letter.tex 重编。
- 期刊要求各轮提交可编辑源文件。经费、作者贡献和利益冲突须在系统内填写，后两项的出版文字取自系统。初投稿可用 AMS-LaTeX，录用后转 Birkhäuser 版式。常规篇幅为不超过 20 个印刷页。[投稿指南](https://link.springer.com/journal/9/submission-guidelines) · [办刊说明](https://link.springer.com/journal/9/aims-and-scope) · [Snapp](https://www.springernature.com/gp/snapp/submitting/how-to-submit) · [LaTeX 支持](https://www.springernature.com/gp/authors/campaigns/latex-author-support)

## 代码附件

本轮 [Lean 纯源码包](../overnight_artifacts/medjm-lean/medjm-lean.zip) 可独立解压使用，顶层 `README.md` 给出准备依赖和运行核验的命令。[13 条命题](../lean/MedJM/Article.lean)与[证明指南](../lean/MedJM/README.md)列明前提及外引边界。[本轮核验](../overnight_artifacts/medjm-lean/publication/revision.md)对照 R2 全量重放记录。859 项验证输入中 855 项逐字节相同。其余四项为两种语言的主文与补件。相对刚发布的 R3，改动限于主文声明与 S1 方法段，数学内容保持不变。全部 Lean 模块、核验器和证书与全量重放时相同。请按[本轮哈希](../overnight_artifacts/medjm-lean/packaging.log)复核附件。

文内 Lean 链接固定到 [R3 的证明及核验器](https://github.com/sunyuchen625/hard-petal-diagrams-arxiv/tree/fa85b6b6e37568dc4b4515466a310c73dfc08b58/lean)。核对含本轮声明的完整稿件请用随稿源码包。两个 pdfLaTeX 期刊源包都保留 amsplain 标签格式并内嵌参考文献。若系统不收代码附件，须先确定可访问的替代渠道并同步改正可用性声明。

## 图表来源与核对

两幅图的最终文件由 TikZ 排版。AI 工具参与生成图表初稿，两位作者负责修改和优化。此过程已在正文、S1、标题页和投稿信中说明。按[出版方关于图像的指引](https://group.springernature.com/gp/group/ai/ai-guidance-for-researchers-editors-reviewers)，科学示意图和纯数值表格的适用范围不同。图 1、图 2 的归类尚无编辑部个案意见。可同时提供两图及 TikZ 源码，向编辑部说明生成与作者优化过程，请其确认可接受性。

## 系统声明

下列字段与标题页一致。无经费、无利益冲突的声明保持不变。

**Funding**

The authors received no funding for this work.

**Competing interests**

The authors declare no competing interests.

**Author contributions**

Yuchen Sun conceived the study and developed the proofs. Cheng Chen wrote the first draft. Both authors made the key research decisions, refined the figures and tables, and revised the manuscript.

若系统使用 CRediT，按实际分工将 Conceptualization、Methodology、Formal analysis 分配给 Yuchen Sun，Writing – original draft 分配给 Cheng Chen。两人均参与 Visualization、Validation 和 Writing – review & editing。代码生成在 AI 声明中说明，不将生成工具列为作者或给个人分配未经确认的 Software 角色。

**Data and code availability**

Section 4.5 gives the fixed-cut paths. Online Resource 1 gives cyclic paths and counts. Use the accompanying source archive to check this version of the text. The repository <https://github.com/sunyuchen625/hard-petal-diagrams-arxiv> provides the [Lean 4 proofs](https://github.com/sunyuchen625/hard-petal-diagrams-arxiv/tree/fa85b6b6e37568dc4b4515466a310c73dfc08b58/lean) and checker lean/check-medjm.py. These cover the constructions and obstructions in Theorems 1.1–1.5, the PL moves, the grid proof of Lemma 3.2 and all estimates in Theorem 5.1. General existence of petal presentations, move completeness and the cited torus-knot petal numbers remain external.

**Use of artificial intelligence**

We used Codex (GPT 6.3 Astra) to generate program code. Codex (Astra and GPT-6) also assisted with proofs, computations, Lean formalization and editing (Section S1). Gemini 4 Neon and Carbon assisted with drafting. AI tools helped generate initial versions of the figures and tables. Both authors reviewed and verified all mathematical arguments, code and text and take full responsibility for the paper.

方法说明和声明记录了 Astra 生成程序代码、其他工具用途以及人工作出的关键决定。历史工具的完整版本及逐次提示以实际记录为准。[披露指引](https://group.springernature.com/gp/group/ai/ai-guidance-for-researchers-editors-reviewers)列明的工具版本、日期与提示应据实核对。S1 当前提供月份与任务概要。

系统若单列 Ethics approval 或 Consent，请由作者根据实际研究对象核实 *Not applicable* 是否适用。

已按作者确认由 Cheng Chen 递交，Yuchen Sun 代表双方署投稿信并负责通讯。递交时核对门户自动填入的姓名、单位、邮箱及 ORCID，确认没有沿用旧的程序作者信息。
