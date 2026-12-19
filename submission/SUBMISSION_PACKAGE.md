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

Every knot admits hard petal diagrams. Given a minimal petal word of length p(K) for a knot K and any odd N ≥ p(K)+8, we construct an N-petal diagram of K that cannot be shortened without first increasing its size. A single insertion suffices to reach the prescribed word, so the least possible peak is N+2. The construction replaces one strand of a rigid unknot diagram by the given word. Before the first insertion, every exchange acts entirely within this block. A second obstruction comes from drawing matchings as chords on the height circle. If every chord meets another in each matching, any path to a shorter word reaches at least N+4 petals. For the doubling permutation j ↦ 2j mod N, the least peak for a first decrease is N+4 or N+2 according as N ≥ 7 is 1 or 3 modulo four. In the Petaluma model the probability of the chord obstruction tends to e⁻³, while the probability that no shorter word is reachable within the original size tends to e⁻².

## 上传文件

- 主稿使用 [main.pdf](../paper/main.pdf)，可编辑源文件为 [main.tex](../paper/main.tex)、[references.bib](../paper/references.bib) 和 [main.bbl](../paper/main.bbl)。主文件保留 TikZ 源码。单独上传图件时用 600 dpi 无压缩灰度 TIFF，图 1 为[双圆](Fig1.tif)，图 2 为[返回弧](Fig2.tif)。
- 补充材料文内标为 **Online Resource 1**，按门户实际的补充材料栏上传 [supplement.pdf](../paper/supplement.pdf)。相应源文件为 [supplement.tex](../paper/supplement.tex)、[supplement.bbl](../paper/supplement.bbl)，与主稿共用参考文献库。
- 投稿信使用 [initial-cover-letter.pdf](initial-cover-letter.pdf)。系统单列标题页时使用 [title-page-and-declarations.pdf](title-page-and-declarations.pdf)。

期刊要求各轮提交可编辑源文件。经费、作者贡献和利益冲突须在系统内填写，后两项的出版文字取自系统。初投稿可用 AMS-LaTeX，录用后转为期刊提供的 Birkhäuser 版式。期刊通常接收不超过 20 个印刷页的论文。 [投稿指南](https://link.springer.com/journal/9/submission-guidelines) · [办刊说明](https://link.springer.com/journal/9/aims-and-scope) · [投稿入口](https://submission.nature.com/new-submission/9/3)

## 系统声明

**Funding**

The authors received no funding for this work.

**Competing interests**

The authors declare no competing interests.

**Author contributions**

Yuchen Sun conceived the study, developed the proofs, and wrote the Lean and Python code. Cheng Chen wrote the first draft and prepared the figures. Both authors revised the manuscript.

原稿提供以下 CRediT 映射，须由两位作者逐项确认。如系统使用 CRediT，Yuchen Sun 填 Conceptualization、Methodology、Formal analysis、Investigation、Software、Validation，Cheng Chen 填 Writing – original draft、Visualization，两位作者均填 Writing – review & editing。

**Data and code availability**

Explicit reductions, exchange-pair lists, and the local geometry used in the proofs appear in the online supplement. The project repository for the Lean 4 proofs and independent computations is <https://github.com/sunyuchen625/hard-petal-diagrams-arxiv>. The Lean proofs cover the move system, Lemmas 2.1–2.3, the peak bound for larger steps, bounded reductions, the finite layers in Section S1, the two sharp first peaks for doubling words, the unknot construction including the residue calculations of Section S2, and the small rigidity counts. They also cover the relative PL moves of Lemma 3.1, the chord replacement and rounding in Section S3, the signed visits, cyclic orders, triangle side pairings and face cycles in Lemma 3.2, and the cone and collar formulas in square coordinates. For Section 5 they give the exact probability of $E_x$ and the weaker bounds $F_N,75/N,84/N$ of Section S4. The global sphere extension and matching of lifts, external results, the larger-step braid computation, the block argument, and the sharper and asymptotic probability estimates use written proofs.

**Use of artificial intelligence**

The authors used Codex (GPT 6.3 Astra) during preparation and revision to assist with proof development and checking, computations, Lean formalization, figure coordinate and crossing checks, and editing, and Gemini 4 Neon and Carbon to assist with drafting. Both authors reviewed and verified all mathematical arguments, code, and text, and take full responsibility for the paper.

系统若单列 Ethics approval 或 Consent，请由作者根据实际研究对象核实 *Not applicable* 是否适用。

投稿信只在两位作者确认原创、未在其他期刊发表或审理及同意本次提交后使用。核对稿内通讯地址、两位作者 ORCID、联系邮箱、署名顺序、分工及 AI 使用说明，并将与投稿稿件对应的源文件和验证脚本同步至文中链接的[公开仓库](https://github.com/sunyuchen625/hard-petal-diagrams-arxiv)。
