# Mediterranean Journal of Mathematics 投稿材料

**Obstructions to simplifying petal diagrams of knots**

Yuchen Sun and Cheng Chen · Ocean University of China, Qingdao, China

| 系统字段 | 填写内容 |
|---|---|
| Corresponding author | Yuchen Sun · yuchensun@stu.ouc.edu.cn · ORCID 0009-0000-5839-061X |
| Submitting author | Cheng Chen · chencheng5999@stu.ouc.edu.cn · ORCID 0009-0006-0696-5948 |
| Keywords | Petal diagrams, unknot diagrams, torus knots, Petaluma model, monotonic simplification |
| MSC 2000 | Primary 57M25, Secondary 05A16, 68R05 |
| MSC 2020（若系统指定） | Primary 57K10, Secondary 05A16, 68R05 |

## 系统摘要

We give a criterion ensuring that every simplification path from an N-petal knot diagram to a shorter diagram passes through at least N + 4 petals. For the doubling word L_N(j) = 2j mod N, the cost of a first decrease depends on N mod 4: when N = 4k + 1 with k ≥ 2, every path to a shorter word reaches at least N + 4 petals, whereas when N = 4k + 3 with k ≥ 1, the least peak is N + 2. For each k ≥ 1, these two words represent the torus knot T(2, 2k + 1) and its mirror. Rigidity gives the N + 2 bound. For N = 4k + 1, k ≥ 2, one insertion allows no exchange and every deletion returns to the original orbit, giving the N + 4 bound. For the unknot, every odd N ≥ 9 admits an N-petal diagram whose excess to one petal is two and whose optimal peak is attained using a single insertion. Finally, for a uniform cyclic word of odd length N ≥ 9, the probability that its dihedral orbit admits neither a deletion nor a crossing exchange lies within 84/N of e⁻², while words whose orbit admits an exchange without a deletion occur with probability at most N(N + 2)/((N − 2)(N − 4)(N − 6)).

## 上传文件

- 主稿使用 [main.pdf](../paper/main.pdf)，可编辑源文件为 [main.tex](../paper/main.tex)、[references.bib](../paper/references.bib) 和 [main.bbl](../paper/main.bbl)。主文件保留 TikZ 源码。单独上传图件时用 600 dpi 无压缩灰度 TIFF，图 1 为[双圆](Fig1.tif)，图 2 为[返回弧](Fig2.tif)。
- 补充材料选为 **Online Resource 1**，上传 [supplement.pdf](../paper/supplement.pdf)。相应源文件为 [supplement.tex](../paper/supplement.tex)、[supplement.bbl](../paper/supplement.bbl)，与主稿共用参考文献库。
- 投稿信使用 [initial-cover-letter.pdf](initial-cover-letter.pdf)。系统单列标题页时使用 [title-page-and-declarations.pdf](title-page-and-declarations.pdf)。

期刊要求各轮提交可编辑源文件。经费、作者贡献和利益冲突须在系统内填写，后两项的出版文字取自系统。初投稿可用 AMS-LaTeX，录用后转为期刊提供的 Birkhäuser 版式。期刊通常接收不超过 20 个印刷页的论文。 [投稿指南](https://link.springer.com/journal/9/submission-guidelines) · [办刊说明](https://link.springer.com/journal/9/aims-and-scope) · [投稿入口](https://submission.nature.com/new-submission/9/3)

## 系统声明

**Funding**

The authors received no funding for this work.

**Competing interests**

The authors declare no competing interests.

**Author contributions**

Yuchen Sun conceived the study, developed the proofs, and wrote the Lean and Python code. Cheng Chen wrote the first draft and prepared the figures. Both authors revised the manuscript.

如系统使用 CRediT，Yuchen Sun 填 Conceptualization、Methodology、Formal analysis、Investigation、Software、Validation，Cheng Chen 填 Writing – original draft、Visualization，两位作者均填 Writing – review & editing。

**Data and code availability**

Explicit reductions, exchange-pair lists, and the local geometry used in the proofs appear in the online supplement. A Lean 4 formalization and independent Python cross-checks are archived at <https://github.com/sunyuchen625/hard-petal-diagrams-arxiv>. The `lean/HardPetal` library checks the move system, Lemma 2.1, mirror height complementation, bounded reductions, Table S1 reachability and insertion-layer counts, rigidity and five explicit reductions for the doubling words, and rigidity and reductions for the unknot family. The `lean/HardPetalProofs` library checks the general first-decrease bounds for the doubling words, the relative PL isotopy of Lemma 3.1, the global polygonal chord replacement, boundary-relative planar chord-to-rounding isotopy and spatial rounding isotopy of Section S3, the signed crossing data and cyclic orders of Lemma 3.2, the small-size rigidity counts, and Theorem 5.1 on cyclic words. The standard two- and three-dimensional PL sphere extension in Lemma 3.2, the cited external knot-theoretic results, and expository intermediate tables or inequalities whose conclusions are proved directly in Lean (the modular-sum columns of Section S2 and two auxiliary prose estimates in Section 5) are not formalized in Lean.

**Use of artificial intelligence**

The authors used Codex (GPT 6.3 Astra) during preparation and revision to assist with proof development and checking, computations, Lean formalization, figure coordinate and crossing checks, and editing, and Gemini 4 Neon and Carbon to assist with drafting. Both authors reviewed and verified all mathematical arguments, code, and text, and take full responsibility for the paper.

系统若单列 Ethics approval 或 Consent，均填 *Not applicable*。

提交前由两位作者核准本次修订稿、分工及工具使用说明，并将与投稿稿件对应的源文件和验证脚本同步至文中链接的[公开仓库](https://github.com/sunyuchen625/hard-petal-diagrams-arxiv)。
