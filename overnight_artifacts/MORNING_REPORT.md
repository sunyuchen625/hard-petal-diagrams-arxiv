# MedJM 候审稿　形式化进度与作者复核

[英文主文](../paper/main.pdf) · [Online Resource 1](../submission/ESM_1.pdf) · [中文正文](../paper/zh/main.pdf) · [中文补件](../paper/zh/supplement.pdf) · [Lean 源码包](medjm-lean/medjm-lean.zip) · [核验报告](medjm-lean/REPORT.md)

**本轮形式化验收通过，可以进入 MedJM 的作者定稿环节。** 六条定理和七条引理按原顺序集中在 [Article.lean](../lean/MedJM/Article.lean)。可逐条查看[实际类型和公理](medjm-lean/verification/Statements.log#L2329-L2569)。保持论文所有核心结果和数学范围。分支 `codex/medjm-lean-20261220`，未合并、未推送、未投稿。arXiv 暂停。

| 项目 | 本轮结论 |
|---|---|
| 计算信任 | 剩余三处 `native_decide` 全部消除。Lean 核对了五层哈希集合与证书的成员逐层相同，合计 934,491 条带层号记录。新构建中的项目公理为零。[公理输出](medjm-lean/verification/main.log) |
| 几何 | 用平面补集无界连通区域定义无嵌套，从实际折线图恢复花瓣词，证明同词画法与逐步移动的 PL 环境同痕。瓣数在同一球面结型的全部画法中取最小。引理 3.2 有独立构造证明。[读图](../lean/MedJM/OutsideRead.lean) · [路径](../lean/MedJM/OutsideRoute.lean) · [闭辫](../lean/MedJM/WarpS3.lean) |
| 边界 | 定理 1.2 对一般倍增词，通往全局最小图的路径存在性用到外引的 [Connection](../lean/MedJM/TrailConnection.lean)。两族首降和五个精确超额值各有[独立证明](medjm-lean/verification/crosscheck.log)。任意结有花瓣表示、一般环面结瓣数等仍用文献。切勿宣称整篇逐行无前提形式化。 |
| 重放 | [完整命令](../LEAN_CHECKS.md)从纯源码包构建 823 个模块。[退出码](medjm-lean/verification/exit-code.txt)为 0。[重放结果](medjm-lean/verification/success.txt)与[证明调用路径](medjm-lean/verification/routes.log)可对读。定理 5.1 的四个渐近式、三个有限界和表 S4 全部 25 个事件计数在 Lean 内。 |
| 版面 | 主文与补件各 20 页，中文版各 15 页。投稿信与标题页各一页。官方类的[主文实测](medjm-lean/publication/budget.tsv)为 20 页。 |

**投稿前只处理实际待办。** 无经费、无利益冲突已经确认。请两位作者读完本轮修改，核准实际贡献与 AI 使用陈述、终稿及投稿授权，按事实确认原创、发表与在审状态。按[投稿材料清单](../submission/SUBMISSION_PACKAGE.md)核对递交文件。文末仓库地址要能提供本轮证明，或向编辑明确提供当前源码快照。请听读带标签补件并核对图像说明。

## 15 分钟抽检

1. **0–3 分钟**　看 `git diff d8f8c30 HEAD -- paper/main.tex paper/supplement.tex submission/initial-cover-letter.tex`。对照[中英定位表](medjm-lean/verification/claims.log)，确认数学陈述未改。
2. **3–6 分钟**　看 [1.2 的真实前提](../lean/MedJM/Article.lean#L40-L67)与[外引接口](../lean/MedJM/TrailConnection.lean#L11-L18)，查[文献中的定理 1](https://doi.org/10.1016/j.topol.2019.106896)。对照 [1.4、1.5](../lean/MedJM/Article.lean#L79-L94) 何处使用最小性。
3. **6–9 分钟**　看 [层证书](../lean/HardPetal/FigureEightLayers.lean#L305-L348)与[小型查询输出](medjm-lean/verification/query.log)，对照[前轮淘汰方案 R29、R30](REJECTED_PROPOSALS.md#L47-L48)。核对 `Layers.record_count` 和定理 1.2 的公理列表。
4. **9–12 分钟**　看[几何输入](../lean/MedJM/OutsideDiagram.lean)、[双向读图](../lean/MedJM/OutsideRead.lean)、[图 2 原样](lifecycle/visual/plates1/en-fig2.png)、[臂高](../lean/MedJM/ReturnArms.lean)和[实际证明调用](medjm-lean/verification/links.tsv)。
5. **12–15 分钟**　看[有意改错](medjm-lean/verification/numbered.log)与[表格改错](medjm-lean/verification/mutations.log)，再看[主文和补件文件指纹](medjm-lean/publication/files.sha256)。已备好 Mathlib 时本轮全程约 65 分钟。保留编译对象后，[查询](medjm-lean/verification/Query.lean)约 9 秒。

[上一轮晨报](MORNING_REPORT_PRE_LEAN.md)与[当时的打印版](MORNING_REPORT.pdf)保留旧版历史。旧版三处原生求值、169 个模块和部分几何未覆盖的说明已由本轮记录更新。
