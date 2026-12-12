# 晨报　花瓣图化简障碍

## 一页摘要

**[最终门禁](logs/gate-final.log)退出码 0。八个阶段全部执行，所有环境依赖就绪，跳过 0 项。**

[英文主文](../paper/main.pdf) · [英文补充材料](../paper/supplement.pdf) · [中文主文](../paper/zh/main.pdf) · [中文补充材料](../paper/zh/supplement.pdf) · [投稿清单](../submission/SUBMISSION_PACKAGE.md)

**建议先读[主稿差异版](diff/diff_main.pdf)第 11–12 页和第 16–18 页。** 前一处补全几何证明，后一处给出新的概率定理。基线未见推翻主结论的错误。两处 Major 都在第 3 节，已修订。详见[分级审计](01_AUDIT_REPORT.md)和[多轨核验](02_VERIFICATION_LOG.md)。

1. **D · 几何证明已补全。** 引理 3.2 原有的逐时锥化没有解释时空联合 PL 性，也缺少从实际网格提升到同一投影的论证。修订按访问次序匹配带面，逐盘延拓，以盘柱锥化和两侧领给出环境同痕，再用三角形移动匹配各顶点高度。原竖段排除只适用于上行弧，现已单独检查两个短接头。球面延拓、结型及极小瓣数由论文论证。
2. **A · 显式上界与精确首项均成立。** 记 $A_N$ 为相邻高度均不差 $\pm1\pmod N$ 的事件，$B_N$ 为轨道中存在交换的事件。在 $A_N$ 上，$a=2$ 不可能，$a=3$ 总能改配出 $a=1$ 见证。对奇数 $N\ge9$，Lean 证明的有限排列上界为

   $$
   \Pr(A_N\cap B_N)\le \frac{N(N+2)}{(N-2)(N-4)(N-6)}.
   $$

   该界与旧界的比值为 $(N+2)/(3(N-4))<1$，首项从 $3/N$ 降为 $1/N$。短事件的条件计数和二阶容斥给出实际损失 $\Pr(A_N\cap B_N)=e^{-2}/N+O(N^{-2})$。轨道刚性率为 $e^{-2}(1-5/N)+O(N^{-2})$，所取词本身既不能删除也不能交换的概率为 $e^{-2}(1-3/N)+O(N^{-2})$。三个渐近式均为手证。
3. **D · 计数与索引已对齐。** $f$ 所在轨道的 1,458 个普通插入词再取二面体闭包得到 1,584 个十一瓣词，新增的 126 个词只有高度缝 $\{10,0\}$ 这一模单位对。$\gamma$ 对应 2,916 + 252 = 3,168。补出了 $\Omega_N$ 减十后的跨对重组及空段。两种语言的表 S4 连同表题和标签逐字节保持原样。
4. **C · 两图通过。** 新图 1 用同一个合法例子说明强制配对与混合删除。图 2 补了方向箭头，分离交叉断口与标号。两份 600 dpi 无压缩灰度 TIFF 从 TikZ 直接导出，见[图 1](../submission/Fig1.tif)和[图 2](../submission/Fig2.tif)。
5. **B · 全族仍开放。** 完成三轮后停止。通用步序在 $k=1,2,3$ 均验至极小瓣数，在 $4\le k\le40$ 只验证到所列前缀。[独立重放](logs/B-replay.log)还验证了 $4k+3$ 支至 $k=6$、$4k+1$ 支至 $k=7$ 的有限路径。反例针对试用的递推，无法据此判定全族猜想。

### 隔离分支的提交

分支 `astra-overnight-20261213-0129`，标签 `baseline-pre-astra-20261213-0129` 仍指向 `0bee5a7`。启动提交 `a4a82a4` 已在本轮之前存在。本轮共 8 个提交。

| 提交 | 内容 |
|---|---|
| `c55cfee` | 基线逐项审计 |
| `0dcf205` | 倍增族三轮搜索和失败边界 |
| `d665847` | 显式界、几何、图与计数的独立核验 |
| `22f3eee` | 定理 5.1、Lean 证明、双语与投稿摘要 |
| `b23c1b0` | 双圆、返回弧和图形验证 |
| `62b3d48` | PL 提升、印刷表与路径复核、双语及投稿件 |
| `ca25566` | 中文首页显示 MSC 版本，与英文和投稿页同步 |
| `HEAD` | 本报告所在提交，`handoff: deliver verified manuscripts, comparison PDFs and morning report` |

## 核验总表

| 状态 | 核验项 | 实测结果 |
|---|---|---|
| 🟢 | 原门禁 | [A](logs/gate-A.log)、[C](logs/gate-C.log)、[D](logs/gate-D.log)、[独立复跑](logs/gate-D-review.log)以及[最后一轮](logs/gate-final.log)均返回 0。 |
| 🟢 | Lean 4.36.0 | [基础项目冷构建](logs/fresh-word.log) 60 项通过，单独检查 Main。独立目录 57 模块全部重编。[概率模块独立 Lake 构建](logs/final-lake-probability.log) 3,428 项通过，25 条新增证明逐个打印公理。 |
| 🟢 | 声明和信任 | [类型](logs/D-types.log)及[公理](logs/final-axioms.log)比对原 1,213 条非内部定理通过。87 个 Lean 文件，零 `sorry`、`admit`、手写 `axiom`。 |
| 🟢 | Python 版本 | [3.9.6](logs/final-python39.log) 和 [3.14.6](logs/gate-final.log) 各自以 `-I` 运行全部六个脚本。除时间和版本字段，376 行计算结果相同。 |
| 🟢 | `verify_all.py` | 400 例快速与直接交换判据比对，1,980 个参数例，倍增格图、刚性、化简、有限概率与随机表通过。 |
| 🟢 | `verify_small_n.py` | 5、7、9 瓣分别有 24、720、40,320 个循环词，刚性词分别有 2、46、2,530 个。[完整输出](../paper/verification.log)含表 S1 及五层。 |
| 🟢 | `verify_overnight_petaluma.py` | [有理数界](logs/D-probability.log)逐奇数 9 至 1,005。逐词比对 7、9 瓣的全部交换见证，损失分别为 $0/720$、$576/40320=1/70$。种子 20261126，8 × 50,000 次，双语 S4 四列吻合。另有[条件计数](logs/A-conditional.log)和[圆桌递推](logs/D-circles.log)。 |
| 🟢 | `verify_overnight_manuscript.py` | [中英各 13 条路径](logs/D-manuscript.log)，表 1 和 S1–S3、五层 20 格、奇数至 201 的消去。九瓣 186 个轨道加权得 470 个短词库匹配、2,060 个排除。后者由此证极小，前者只说明多项式与短词吻合。 |
| 🟢 | `verify_overnight_figures.py` | [两版同坐标](logs/D-figures.log)。九瓣五个正交叉，七瓣三个负交叉。已目检[17 张图表整页、两张分图及中文首页](visual_checks/README.md)。 |
| 🟡 | `verify_overnight_doubling.py` | [合法步及 160 个 Fox 余子式](logs/B-replay.log)通过。另行重放 $4k+3$ 支 $k=3,\dots,6$ 和 $4k+1$ 支 $k=3,\dots,7$ 的完整有限见证。全称归纳未通过。 |
| 🟢 | LaTeX 与投稿包 | [空目录重编](logs/final-source-only.log)英文 18+12 页，中文 14+10 页，投稿信和标题声明各 1 页。[终审](logs/final-review.log)含差异稿 19+12 页，八份 PDF 的字体全部嵌入，末轮无未定义引用、缺字或排版框警告。三份首页[分类版本一致](logs/D-msc.log)。[双语对照](logs/final-bilingual.log)涵盖 40 组行间公式。 |

[最终渲染检查](logs/final-bbox.log)覆盖八份 PDF 的全部 87 页。44,583 个文字框及各页印刷内容均在纸面内。交付的 18 张 300 dpi 整页图均与正式稿[重新渲染结果](logs/final-png.log)逐字节相同。

**Lean 边界。** 全部 86 个模块直接执行 1,241 次 `#print axioms`，覆盖 1,231 个不同名称。连同内部项核查 10,860 条 theorem 记录，其中 503 条无公理，10,332 条仅用 `propext`、`Classical.choice`、`Quot.sound` 的子集。其余 25 条与基线同名，依赖原有六次 `native_decide`，即 **`Lean.ofReduceBool` 所指的编译器与原生求值信任边界**。4.36.0 实际显示逐项生成的 `._native.native_decide.ax_1_1`。新增 25 条手写证明全部仅用标准公理。定理 5.1 的 Lean 终点为 [exchangeLoss](../lean/HardPetalProofs/Petaluma.lean#L248)，循环代表和反射的转换见论文。四条旧定理的六个未用形参名加了下划线前缀，按名称传参时需使用新名。

**运行说明。** 三份原验证脚本、独立 Lean 验证入口及文献库经哈希核对一致。临时 Lake 工程提示可采用 mathlib 的新模块格式。原门禁的 latexdiff 因两次作者命令提示按行比较导言区。门禁完成后用[整公式标色脚本](checks/diff.sh)重新生成交付差异稿并[独立编译](logs/final-diff.log)。[只用 .bbl 预编书目](logs/final-bbl.log)也可复现。完全禁用外部命令的[附加试编](logs/final-bbl-noshell.log)仅提示 epstopdf 转换不可用，排版文字相同。

## 🔴 淘汰记录

详见[失败路径与反例](REJECTED_PROPOSALS.md)。B 的单块重复在 $W_4$ 的 13 瓣层停止。放宽为平台搜索后仍无统一尾段。第三轮 810 条仿射规则筛得 14 个局部目标，限定步型内均未命中。A 的短见证直接相加会把九瓣的 576 算成 720。C 的概率折线图会掩盖末档仅 66 个事件的抽样误差。D 中的逐时锥化不足以保证联合 PL 性。直接改用 MSC 2020 与期刊指南指定的版本不符。

## 作者待定事项

1. **核对数学。** [主稿差异版](diff/diff_main.pdf)红为旧文，蓝为新文。两份差异稿共 31 页均已目检。优先看 11–12 页的带面、补盘与两提升，16–18 页的短事件、相交项及直接删除和交换。其次看第 5、10 页两图及第 9 页的短接头，第 13–15 页的减十、重组与强制边，第 19 页的声明。[补充差异版](diff/diff_supplement.pdf)第 2 页为计数口径，第 5–7 页为临界值和边表，第 8–9 页为随机数流和括号约定，第 12 页为交叉图号。
2. **文献。** 原十条文献的对应结论及链接见[审计第 4 节](01_AUDIT_REPORT.md)。建议作者重读 [Tauraso 命题 1](https://doi.org/10.5281/zenodo.8273285) 的圆桌归一化。若希望给引理 3.2 加背景出处，可人工核对 [J. L. Bryant, *Piecewise Linear Topology*](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/pltop.pdf#page=12) 推论 3.10 和命题 3.11–3.12。文献库原样保留。
3. **核准投稿信息。** 按 [MedJM 指南](https://link.springer.com/journal/9/submission-guidelines)保留 MSC 2000 的 57M25、05A16、68R05。系统若指定 [MSC 2020](https://msc2020.org/MSC_2020.pdf)，首项改用 57K10。请两位作者确认完整通信地址、贡献、工具名称与实际使用范围。GPT 6.3 Astra 按本次审查任务名称记载，执行工具写为 Codex。投稿信随编译取当日日期。
4. **发布。** [投稿清单](../submission/SUBMISSION_PACKAGE.md)已同步。提交前确认文中公开仓库对应版本，按 [arXiv 源文件要求](https://info.arxiv.org/help/submit_tex.html)选用英文源文件与同名 .bbl 或共用 .bib。此次仅在本机隔离分支交付。
