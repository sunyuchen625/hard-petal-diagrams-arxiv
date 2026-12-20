# 晨报　先看定理 1.4 与 1.5

**建议两位作者复核后首投 MedJM。** 固定任意结的任一最小词，设长度为 $n$。每个奇数 $N\ge n+8$ 都有必须先增二瓣、且一次插入就能到指定终点的图。每个奇数 $N\ge5n+4$ 都可在同一规模另造必须先增四瓣的图。首个统一偶偏移最优。第二个起点只证充分。这给 [Vernitski 问题 7.4](https://arxiv.org/pdf/2610.01596#page=12) 一个定量回答。[主稿](../paper/main.pdf) · [补件](../paper/supplement.pdf) · [中文合卷](lifecycle/visual/zh-combined.pdf) · [主稿红线](diff/diff_main.pdf) · [补件红线](diff/diff_supplement.pdf)

|状态|关键证据及边界|
|---|---|
|绿　书证及复算|倍增词两支首降峰精确。无公共边且可交换的概率 $\Pr(A_N\cap B_N)$ 首项为 $e^{-2}/N$，刚性偏差界从 $84/N$ 收紧为 $3/N$。三类局部事件分别计数。[证明](01_LIFECYCLE_AUDIT.md) · [优先权](02_INNOVATION_AND_OPEN_PROBLEMS.md)|
|绿　版面|英文 20+20 页，中文 15+15 页，信和标题页各一页。官方类试排主文 20 页，已无整页余量。[图表与取舍](04_VISUAL_AND_PROSE_PLAN.md)|
|黄　机器边界|92→126→137→140，另加 29，共 169 模块。原生求值 6→3。含固定切口及三项有限界。空间延拓、外引、较大步长的辫词与渐近仍需书证。16 套 Python、38 个基础负例等正在冷复验。[证据](03_VERIFICATION_LOG.md)|
|红　对外递交|作者审定、披露与权属、公开代码版本、门户回编和辅助阅读仍待确认。未推送、未投稿、未关机。[签认单](BLOCKERS_FOR_HUMAN.md) · [策略及八问](05_MEDJM_ACCEPTANCE_STRATEGY.md)|

**优先次序**　① 必须逐条核准新增定理、贡献、AI 使用和未并投等事实，再将批准的源码固定到读者可取得的版本。② 强烈建议先读 S1 两个计数口径、§4 的切口和 S4 二阶系数，预演投稿系统里的主稿与补件配对。③ 三份内部附记另审，分别给[更紧的 $7/(8N)$ 界](lifecycle/research/dinner/finite-note.pdf)、[快速交换判据](lifecycle/research/exchanges/isolation.pdf)和[覆盖数二阶分布](lifecycle/research/cover/distribution.pdf)。正文不加页。

**已淘汰**　每一次交换都能删除、两插后仍无交换、首降自动到最小、用有限程序声称无限族精确超额、以内核回放冒充消除原生信任。反例见[反证簿](REJECTED_PROPOSALS.md)，任务 ID 与依据见[独立复核簿](lifecycle/REVIEW_LEDGER.md)。

## 15 分钟人工防骗抽检清单

- **0–3 分**　在本仓库运行 `git diff 39faee4 HEAD -- paper/main.tex submission/initial-cover-letter.tex`。重点核读 `thm:all-knots`、`thm:four` 和 `thm:petaluma`。隔离分支为 `codex/medjm-lifecycle-20261220`。
- **3–6 分**　对照 [Vernitski 第 12 页](https://arxiv.org/pdf/2610.01596#page=12)、[期刊范围](https://link.springer.com/journal/9/aims-and-scope)与[投稿指南](https://link.springer.com/journal/9/submission-guidelines)，抽一条[反例](REJECTED_PROPOSALS.md)手算。
- **6–10 分**　在 AutoDL 的 `knot-audit` 目录按 [03](03_VERIFICATION_LOG.md) 载入 CPU 环境。查 `logs/gatev3.exit`、`logs/gateoutv3/decls/native.tsv` 和 `logs/gateoutv3/decls/axioms.log`。抽查 `third_checked` 的传递依赖，勿只搜禁止词。
- **10–15 分**　对照[图 1](lifecycle/visual/plates1/en-fig1.png)、[图 2](lifecycle/visual/plates1/en-fig2.png)、[表 S1](lifecycle/visual/plates1/en-tabS1.png)和[S4](lifecycle/visual/plates1/en-tabS4.png)。解出[审稿包](lifecycle/reviewer/petal-review.zip)，在远端执行 `bash check.sh short`。
