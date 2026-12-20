# 晨报　同一个结，两种精确峰值

[打印一页 A4](MORNING_REPORT.pdf) · [英文主稿](../paper/main.pdf#page=3) · [必需补件](../paper/supplement.pdf) · [中文合卷](lifecycle/visual/zh-combined.pdf) · [主稿红线](diff/diff_main.pdf) · [补件红线](diff/diff_supplement.pdf)

**建议首投 MedJM，先完成作者核实。** 固定一个结，任选一个 $n$ 瓣最小词作终点。对**每个奇数 $N\ge 5n+4$**，都有两幅 $N$ 瓣起始图，最低峰值分别为 $N+2$ 和 $N+4$。允许二面体对称时，峰值下界仍约束任何通往较短词的路径。只用插入、交换和删除即可在此峰值内到达指定终点。定理 1.4 从 $N\ge n+8$ 即成立，全程只插入一次，8 是最小统一偶偏移。定理 1.5 的目标可为任意 $n$ 瓣词，$5n+4$ 只证充分。见 [Vernitski 问题 7.4](https://arxiv.org/pdf/2610.01596#page=12)。

|状态|关键结果与边界|
|---|---|
|绿　数学|倍增族两支首降峰精确。主稿列五例精确超额，连同[档案复算](lifecycle/logs/archive2)覆盖 7–29 的十二个奇数。$L_{13}$ 有七步路径到 11 瓣，S1 另给同峰 17 的十九步路径到最小的 9 瓣。全族超额尚未闭合。$\Pr(A_N\cap B_N)$ 首项为 $e^{-2}/N$，刚性偏差界从 $84/N$ 收紧为 $3/N$。[逐项重证](01_LIFECYCLE_AUDIT.md) · [优先权与取舍](02_INNOVATION_AND_OPEN_PROBLEMS.md)|
|绿　复算|`60f547d` [完整门禁](lifecycle/logs/gatev3)耗时 185 分 47 秒，[退出 0](lifecycle/logs/gatev3.exit)。Lean 由 92 到 126、137、140，另加 29，共 169 个项目模块。16 套 Python，38 次基础突变。三路逐条比对 934,491 条带层号的词。[原始记录和重放入口](03_VERIFICATION_LOG.md)|
|绿　版面|英文各 20 页，中文各 15 页，信和标题页各一页。官方类主文 20 页，三张候选图各自加入均到 21 页。[图表与文风](04_VISUAL_AND_PROSE_PLAN.md)|
|黄　证明|原生求值由 6 处降到 3 处，影响 21 个定理名。空间延拓、提升匹配、外引、大步长的辫词和渐近估计仍须读书证。刚性还须非最小才能推出难图。|
|红　递交|未推送，未投稿。贡献与 AI 声明保持原文，须按本轮实际工作重审。[签认单 A2](BLOCKERS_FOR_HUMAN.md) · [编辑模拟和八问](05_MEDJM_ACCEPTANCE_STRATEGY.md)|

**先后顺序**　① 必须核实推导形成时谁监督、作判断和修订。事后重跑或签字不足以证明这一事实。逐项审定贡献、披露、权属、未并投与授权，再发布获准的固定版本。② 强烈建议试读 §4.4 的幸存股、S1 的计数和 S4 的二阶项，确认期刊接受分拆且能把两份同时送审。存疑先询编辑，再核门户回编和人工听读。③ 可选另审四份稿外附记，分别为[有限界](lifecycle/research/dinner/finite-note.pdf)、[交换判据](lifecycle/research/exchanges/isolation.pdf)、[覆盖分布](lifecycle/research/cover/distribution.pdf)和[禁插入时的首删距离](lifecycle/research/descent/distance.pdf)。

**已淘汰**　交换必能删除、两插后仍无交换、首降自动到最小、从有限例归纳全族超额、用内核重放宣称消除原生信任。见[反证簿](REJECTED_PROPOSALS.md)与[独立复核簿](lifecycle/REVIEW_LEDGER.md)。

## 15 分钟人工防骗抽检清单

- **0–3 分**　在仓库运行 `git diff 39faee4 HEAD -- paper/main.tex submission/initial-cover-letter.tex`，核 `thm:all-knots`、`thm:four` 的量词。分支 `codex/medjm-lifecycle-20261220`。
- **3–6 分**　看[反证簿 R86](REJECTED_PROPOSALS.md#L109)和 [Vernitski 第 11 页](https://arxiv.org/pdf/2610.01596#page=11)。离开 $025381746$ 的对称轨道须先插入。核[中间词](lifecycle/logs/descent/vbeta2) $024681735$ 的第 8 号位置（从 0 计）高度为 5。按[补件记法](../paper/supplement.tex#L55)，做 $X_{5,3,6}$ 后可删 2、3。
- **6–10 分**　对照[原生依赖表](lifecycle/logs/gate3/decls/native.tsv)和[公理日志](lifecycle/logs/gate3/decls/axioms.log)，查 `third_checked`。从[逐词对照](lifecycle/logs/gate3/layers.log#L34)读出[补件第 4 页](../paper/supplement.pdf#page=4)的[五层数组](lifecycle/visual/arrays/en-supplement-1.png)七瓣列 $0,0,0,7,14$，缺键按零计。
- **10–15 分**　看[图 2](lifecycle/visual/plates1/en-fig2.png)的过欠关系与[表 S1](lifecycle/visual/plates1/en-tabS1.png)的七个轨道。将 [A2](BLOCKERS_FOR_HUMAN.md#L21)、[主稿第 19 页](../paper/main.pdf#page=19)与[研究政策](https://www.springernature.com/gp/policies/editorial-policies/using-ai-in-research)对照。另核[期刊范围](https://link.springer.com/journal/9/aims-and-scope)和[投稿指南](https://link.springer.com/journal/9/submission-guidelines)。
