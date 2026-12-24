# Mediterranean Journal of Mathematics 投稿材料

**Obstructions to simplifying petal diagrams of knots**

Yuchen Sun and Cheng Chen · Haide College, Ocean University of China, Qingdao 266100, China

**小修版 R3，待两位作者核准。** 证明与代码可复核。投稿信中全体批准、未发表与未并投，以及文末人工复核声明须两位作者据实签认。AI 说明已补入 S1 和文末，历史工具型号、具体提示及研究形成时的人工判断尚待核实。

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

[投稿入口](https://submission.nature.com/new-submission/9/3)目前使用 Snapp。先核对系统显示的期刊和上传栏位，确认两位作者审定无误后提交。

- 将 [MedJM 主稿源包](packages/medjm-main.zip) 作为可由 pdfLaTeX 编译的 ZIP 放入主稿栏，待系统自动生成 PDF。主稿是一个可编辑的 `main.tex`，内嵌 TikZ 和由 BibTeX 生成的参考文献。将系统返还的审稿 PDF 与[英文定稿样张](../paper/main.pdf)逐页比对。原始 [TeX](../paper/main.tex)、[文献库](../paper/references.bib)和 [BBL](../paper/main.bbl) 保留供编辑使用。
- **Online Resource 1** 使用带标签及 MathML 的 [ESM_1.pdf](ESM_1.pdf)。本版由[带标签补件源包](packages/medjm-esm-source.zip)中的 [LuaLaTeX 源](accessible/supplement.tex)和 [BBL](accessible/supplement.bbl) 用 LuaLaTeX 编译，自动检查通过，见 [PDF/UA-2 检验结果](../overnight_artifacts/medjm-lean/publication/ua2.xml)。读屏表现另需实测。[补件样张](../paper/supplement.pdf)与 [pdfLaTeX 补件源包](packages/medjm-supplement.zip) 供编辑核对。两种版式属于同一份补件，只列一次。推荐说明为 *Cyclic reductions, edge classifications, PL isotopies and local probability estimates used in the proofs.* 不要把两套引擎的源文件混入主稿 ZIP。
- 单独上传图件时，使用 600 dpi 无压缩灰度 TIFF [图 1](Fig1.tif) 和 [图 2](Fig2.tif)。请逐图核准[替代文字](figure-alt-text.md)，尤其是交叉顺序及图 2(c) 的两个固定点。[投稿信草稿](initial-cover-letter.pdf)与[标题页及声明](title-page-and-declarations.pdf)供相应栏位使用。投稿信已列全体同意、未发表、未并投与公开早稿。仅在属实时使用，并于实际递交日用 latexmk -g -pdf initial-cover-letter.tex 重编。
- 期刊要求各轮提交可编辑源文件。经费、作者贡献和利益冲突须在系统内填写，后两项的出版文字取自系统。初投稿可用 AMS-LaTeX，录用后转 Birkhäuser 版式。常规篇幅为不超过 20 个印刷页。[投稿指南](https://link.springer.com/journal/9/submission-guidelines) · [办刊说明](https://link.springer.com/journal/9/aims-and-scope) · [Snapp](https://www.springernature.com/gp/snapp/submitting/how-to-submit) · [LaTeX 支持](https://www.springernature.com/gp/authors/campaigns/latex-author-support)

## 代码附件

本轮 [Lean 纯源码包](../overnight_artifacts/medjm-lean/medjm-lean.zip) 可独立解压使用，顶层 `README.md` 给出准备依赖和运行核验的命令。[13 条命题](../lean/MedJM/Article.lean)与[证明指南](../lean/MedJM/README.md)列明前提及外引边界。[本轮核验](../overnight_artifacts/medjm-lean/publication/revision.md)对照 R2 全量重放记录。859 项输入中仅两份主文的概率证明文字及记号有变，全部 Lean 源文件、核验器和证书均未变。R3 已重新运行文本检查并核对存档证明依赖。请按[本轮哈希](../overnight_artifacts/medjm-lean/packaging.log)复核附件。

文内 Lean 链接固定到 [f9daf34 的证明源文件](https://github.com/sunyuchen625/hard-petal-diagrams-arxiv/tree/f9daf346e78314a6c0c3680465db23784cae6606/lean)。本版 Lean 的数学陈述和证明体保持不变。相对该公开版本，四处文件头注释、两份文章比对脚本和四份 TeX 已更新。旧版核验器按旧版排布读取材料。中英文稿件和声明已指定随稿源码包。请随附本版 Lean ZIP。若系统不收此附件，须先确定可访问的替代渠道，并同步改正可用性声明。勿使用旧标签 v1.0.0 复验。两个 pdfLaTeX 单文件期刊 ZIP 都保留 amsplain 标签格式，并内嵌参考文献，无需另外运行 BibTeX。

## 系统声明

沿用已确认的无经费、无利益冲突信息。其余为待作者核准的拟填文字。

**Funding**

The authors received no funding for this work.

**Competing interests**

The authors declare no competing interests.

**Author contributions**

Yuchen Sun conceived the study, developed the proofs, and wrote the Lean and Python code. Cheng Chen wrote the first draft and prepared the figures. Both authors revised the manuscript.

原稿提供以下 CRediT 映射，须由两位作者逐项确认。如系统使用 CRediT，Yuchen Sun 填 Conceptualization、Methodology、Formal analysis、Investigation、Software、Validation，Cheng Chen 填 Writing – original draft、Visualization，两位作者均填 Writing – review & editing。

**Data and code availability**

Section 4.5 gives the fixed-cut paths. Online Resource 1 gives cyclic paths and counts. Use the accompanying source archive to check this version of the text. The repository <https://github.com/sunyuchen625/hard-petal-diagrams-arxiv> provides the [Lean 4 proofs](https://github.com/sunyuchen625/hard-petal-diagrams-arxiv/tree/f9daf346e78314a6c0c3680465db23784cae6606/lean) and checker lean/check-medjm.py. These cover the constructions and obstructions in Theorems 1.1–1.5, the PL moves, the grid proof of Lemma 3.2 and all estimates in Theorem 5.1. General existence of petal presentations, move completeness and the cited torus-knot petal numbers remain external.

**Use of artificial intelligence**

Section S1 describes how Codex (GPT 6.3 Astra and GPT-6) assisted with proofs, computations and Lean formalization. Codex also assisted with editing and diagram checks. Gemini 4 Neon and Carbon assisted with drafting. Both authors reviewed and verified all mathematical arguments, code and text and take full responsibility for the paper.

系统若单列 Ethics approval 或 Consent，请由作者根据实际研究对象核实 *Not applicable* 是否适用。

投稿信只在两位作者确认原创、未在其他期刊发表或审理及同意本次提交后使用。核对稿内通讯地址、两位作者 ORCID、联系邮箱、署名顺序、分工及 AI 使用说明，按上文选用与候审稿对应的代码包。
