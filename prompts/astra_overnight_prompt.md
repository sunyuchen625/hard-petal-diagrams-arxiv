本机 `MATHLIB4_DIR=/private/tmp/hard-petal-PL.shV8K6yi/mathlib4`
当前隔离分支：`astra-overnight-20261213-0129`
不可变基线标签：`baseline-pre-astra-20261213-0129`

# 任务总览：GPT-6.3 Astra Persistent Mode 通宵全自动科研审计、交叉核验与升级

你现在运行在 **Persistent Mode**，需要在我休息期间对本仓库的纯数学纽结理论论文《*Obstructions to simplifying petal diagrams of knots*》（目标投稿 **Mediterranean Journal of Mathematics (MedJM)** 与 arXiv）及其配套 **Lean 4 形式化代码、Python 枚举脚本、补充材料与中文版** 进行从头到尾、最高严苛度的审查，并在**严格通过多轨交叉核验**的前提下提出并落地真正有价值的数学、形式化与可视化升级。

## 工作区地图与环境约定
- 英文主文与补充材料：`paper/main.tex`、`paper/supplement.tex`、`paper/references.bib`
- 中文版：`paper/zh/main.tex`、`paper/zh/supplement.tex`（`xelatex`）
- 投稿包：`submission/SUBMISSION_PACKAGE.md`、`submission/initial-cover-letter.tex`、`submission/title-page-and-declarations.tex`
- Lean 4.36.0 形式化：`lean/HardPetal/`、`lean/HardPetalProofs/`（本机 `MATHLIB4_DIR=/private/tmp/hard-petal-PL.shV8K6yi/mathlib4`，可用 `./lean/HardPetalProofs/verify.sh "$MATHLIB4_DIR"` 校验）
- Python 校验脚本：`scripts/verify_all.py`、`scripts/verify_small_n.py`（仅用标准库，`python3 -I`）
- 硬性总门禁脚本：`scripts/verify_overnight_gate.sh`
- 交付产物目录：`overnight_artifacts/`（所有中间审查报告、验证日志、被毙方案、晨起总结和渲染自检图均放入此处）

---

## 绝对红线（Hard Guardrails —— 触碰任意一条即判定任务失败）
1. **零容忍假证明与假公理**：Lean 中严禁出现任何 `sorry`、`admit` 或新增自定义 `axiom`；任何新增的定理/引理必须通过 `lake build` 及 `#print axioms` 核查（若使用 `native_decide`，必须在报告中显式标注其信任边界 `Lean.ofReduceBool`）。
2. **严禁弱化或绕过验证**：严禁删除/放宽 `scripts/verify_all.py`、`scripts/verify_small_n.py` 或 `scripts/verify_overnight_gate.sh` 中的任何断言、校验项或编译报错检查。
3. **严禁编造文献或篡改数据**：严禁凭空编造任何不在 `paper/references.bib` 中且无法验证的参考文献（如需建议补充文献，只能记录在 `overnight_artifacts/MORNING_REPORT.md` 供我人工核对，严禁强行写入 `.bib`）；严禁篡改 `Table S4`（seed `20261126`）的固定随机抽样复现结果。
4. **保护原稿与原子化提交**：严禁覆盖/变基 `baseline-pre-astra-*` 标签或切回 `main` 分支；每完成一个独立阶段或通过核验的改动，必须做一个清晰的 `git commit`。
5. **诚实受阻机制（Anti-Over-Persistence）**：如果某个探索性猜想（如无限族推广）在最多 3 轮系统尝试后仍存在无法闭合的逻辑缺口或反例，**立刻停止强行凑证明**，把反例、失败路径和障碍记录进 `overnight_artifacts/REJECTED_PROPOSALS.md` 或 `overnight_artifacts/BLOCKERS_FOR_HUMAN.md`，绝不将未证透的结论写进正文。
6. **文风约束**：对 `paper/main.tex` 和 `paper/supplement.tex` 的一切英文修改，必须严格延续原文**极度精炼、克制、标准的 AMS 纯数学文风**（禁止加入 AI 腔的空洞赞美词、冗余过渡句或过度拔高）。

---

## 四阶段全自动执行与交叉核验流水线

### 阶段一：地毯式交叉审计（Full Cross-Audit）
请通读 `paper/main.tex`、`paper/supplement.tex`、`lean/` 全部 `.lean` 文件、`scripts/` 全部 `.py` 文件以及 `submission/`，逐项核查并输出 **`overnight_artifacts/01_AUDIT_REPORT.md`**（按 Critical / Major / Minor 分级，精确到文件与行号）：
1. **纯数学证明逐行体检**：
   - 检查 Theorem 1.1–1.3、Lemma 2.1–2.2、Lemma 3.1–3.2、Lemma 4.1、Theorem 5.1 以及 Supplement S1–S5 中的每一处边界情形（如 $k=1,2,3,4,5$ 临界值、空和范围 $d<0$、跨越位置切口与高度切口 `{N+1,0}`、平凡纽结/不交并退化、定向与左右手定则符号）。
   - 重点复核：
     - Section 3.2 `Lemma 3.2`（曲面正则邻域、Jordan-Schoenflies 延拓到 $S^2$ 与锥化到 $S^3$ 的拓扑论述，这是 Lean 未形式化的核心几何桥接，请以 *Geometry & Topology* / *MedJM* 顶刊审稿人标准抠字眼挑毛病）。
     - Section 4.2 中 $\Omega_N$ 消去后对 $P,Q,R$ 减 10 重新配对为 $U_t, V_t$ 的下标与边界情况（$N=13, 17, 19, 21, 23$ 等）。
     - Section 4.3 `Table 1` 与 Supplement `Table S2/S3` 的每一行逐一交叉比对。
     - `paper/main.tex`（2.1 节提到 $f$ 有 `1,458` 个普通插入词 $\Tp(S)$）与 `paper/supplement.tex`（S1 提到 $S_1$ 有 `1,584` 个 11 瓣词）口径差异是否容易引发审稿人困惑。
2. **Code–Lean–LaTeX 三角一致性审计**：
   - 逐条对照 `main.tex` / `supplement.tex` 的定理陈述与 `lean/HardPetal`、`lean/HardPetalProofs` 的定理类型签名，排查是否存在“Lean 证明了更弱假设/不同索引约定，但论文写成了更强陈述”的隐性偏差。
   - 对所有核心 Lean 定理运行 `#print axioms`，核查是否仅有标准公理（`propext`, `Classical.choice`, `Quot.sound`）以及明确记录的 `Lean.ofReduceBool`（`native_decide`）。
   - 核查 `scripts/verify_all.py` 和 `verify_small_n.py` 是否完整覆盖了正文与补充材料中的每一个有限数字（如 `1,458`, `2,916`, `2,530`, `3,106`, `470`, `2,060`, `Table S1`, `S_0..S_4` 计数矩阵）。
3. **MedJM 投稿规范与同步审计**：
   - 核查 `\subjclass[2000]` 是否应更新为 `\subjclass[2020]`（核实 MSC2020 中纽结理论分类号 `57K10` 及相应二级分类）。
   - 核查 `paper/zh/` 中文版、`README.md`、`submission/` 与英文最新稿的一致性。
- 完成后提交一次 `git commit -m "audit: complete full cross-audit report"`。

---

### 阶段二：高价值改进提案与“多轨交叉核验”关卡（Propose & Cross-Verify Gate）
基于阶段一的审计结果，请系统调研并评估以下 **4 个重点候选升级方向**（加上你自己在审计中发现的其他真正有价值的改进），总提案数不超过 6 个。每个提案必须经过**多轨独立交叉核验**并将全部推理与运行证据写入 **`overnight_artifacts/02_VERIFICATION_LOG.md`**；任何未能通过核验或性价比低的提案，必须明确写入 **`overnight_artifacts/REJECTED_PROPOSALS.md`** 并严禁合入正文。

#### 重点调研与核验候选列表：
- **候选 A（定理 5.1 概率界实质性收紧与精确首项）**：
  - 核查 Theorem 5.1 证明中 $a=2$ 的情形：在事件 $A_N$（无模 1 相邻高度差）下，$J=\{x+2,x+3\}$ 若必须构成 $P_b$ 中的一个整对（whole pair），其两高度恰好相邻且差为 $1\bmod N$，这在 $A_N$ 上是否**严格不可能**？
  - 进一步核查 $a=3$（基点必须为 $x+3$ 才不触发模 1 邻点，贡献 $O(N^{-2})$）以及 $a\ge 4$（$t\ge 2$ 的 $f(t)$ 求和经精细界定是否为 $O(N^{-2})$）。
  - **核验关卡**：
    1. 用严格初等不等式验证是否能把 Theorem 5.1 的显式上界从 $\frac{3N}{(N-2)(N-6)}$ 显著收紧（例如首项系数从 $3$ 降至 $1$，如 $\frac{N}{(N-2)(N-4)} + O(N^{-2})$），并检查能否在 `lean/HardPetalProofs` 中同步完成 Lean 形式化证明；
    2. 进一步验证精确渐近 $\Prob(A_N \cap B_N) = e^{-2}N^{-1} + O(N^{-2})$ 能否用简短严密的方法（如结合 Tauraso 或容斥）给出无漏洞证明，并在 `scripts/verify_overnight_petaluma.py` 中与 $N=7,9$ 精确计数及大 $N$ 蒙特卡洛（Table S4）交叉对照。若精确渐近的证明过于冗长或有缺口，则只保留**完全严密且 Lean 可证的显式上界收紧**，把精确首项退回 `REJECTED_PROPOSALS.md` 或保留为简短注释。
- **候选 B（冲击 Theorem 1.2 的文末 Open Problem：$L_{4k+3}$ 与 $L_{4k+1}$ 的全族超额量）**：
  - 分析 Supplement S1 中 $L_7, L_{11}, L_{15}$ 的化简路径（注意 $L_{11}, L_{15}$ 共享相同的初始 5 步与后续降阶块），探索是否存在对**所有 $k\ge 1$** 将 $L_{4k+3}$（或 $W_k$）在峰值 $\le 4k+5$ 内一路化简到最小 $2k+3$ 瓣的显式归纳构造；同理探索 $L_{4k+1}$ 在峰值 $\le 4k+5$ 内化简到最小 $2k+3$ 瓣的显式构造。
  - **核验关卡（极严）**：
    1. 先编写独立的 `scripts/verify_overnight_doubling.py`，对 $k=1,2,\dots,40$ 逐一实际执行全部移动，校验每一步的移动合法性、峰值上界、以及最终产物确实为 $2k+3$ 瓣（并核验其纽结类型/有效降阶）；
    2. 对归纳步给出逐项双射与移动合法性的完整代数证明，且优先在 `lean/HardPetal` 中完成该无限族归纳步的 Lean 4 形式化！
    3. **如探索失败**（找不到简洁可控的归纳模式，或 Lean/代数证明有缺口）：立刻诚实放弃并写入 `REJECTED_PROPOSALS.md`，切忌硬凑特例表去破坏正文优雅性！
- **候选 C（可视化与几何直观跃迁 —— 含 6.3 Astra 强制视觉自检）**：
  - 审查现有唯一插图 `fig:returns`：将其编译渲染为高清 PNG 并**亲自看图审查**，检查：(1) 是否应添加简洁的遍历定向箭头以直接支撑紧随其后的交叉符号（determinant）计算；(2) 图注是否需说明纵轴采用示意性间距以提升清晰度；(3) 是否有任何文字/交叉口重叠或拥挤。
  - 评估在 `paper/main.tex` 中增补 1–2 张高信息密度、纯黑白/灰度印刷友好（符合 *MedJM* 规范）的 TikZ 图：
    - 例如 Fig. 2：**双圆表示与混合删去/交换区间剖分示意图**（直观展示 Lemma 2.1 的偶弧强迫配对与 Lemma 2.2 的 $(a,c)$ 混合删去为什么把 $b$ 留在 $c$ 的槽位上）；
    - 和/或 Fig. 3：**Petaluma 刚性概率收敛图**（将 Table S4 的 $\Prob(A_N), \Prob(R_N)$ 趋近 $e^{-2}$ 及 $\Prob(A_N \cap B_N)$ 对比理论界直观画成干净的小图，或放入 Supplement）。
  - **核验关卡**：每一张修改或新增的图，必须先由脚本核验坐标/交叉拓扑与文本一致，再渲染 PDF 页面为高分辨率 PNG（如 `pdftoppm -png -r 300`），由你**亲自调用视觉能力逐张审查**，确认无文字裁切、无标号重叠、线条层次清晰、整体版面美观后方可定稿（把渲染 PNG 留在 `overnight_artifacts/visual_checks/`）。
- **候选 D（审稿人防御与工程严谨度加固）**：
  - 修复阶段一中所有确认的 Critical / Major / Minor 瑕疵（例如：MSC2020 分类号升级、澄清 `1,458` vs `1,584` 的口径关系、检查 `Lemma 3.2` 局部表述无懈可击、如有新增形式化则同步 Lean 测试、更新 AI 致谢中关于 GPT-6.3 Astra 的客观说明）。
  - 同步更新 `paper/zh/`（中文版）、`README.md` 与 `submission/`，保证整仓版本严格一致。

**红队对抗审查要求**：对每一个候选方案，在进入阶段三之前，必须先切换为“极度挑剔的 MedJM 审稿人”尝试挑刺和证伪（检查：是否拉低了文章的简洁度？是否引入了未经 Lean 覆盖的新风险？是否反而分散了主线？）。只有红队攻不破的方案才允许执行。

---

### 阶段三：受控执行、逐项回归与视觉闭环（Execute & Regression Test）
1. 严格按“**单提案 $\rightarrow$ 写独立核验脚本/Lean 证明 $\rightarrow$ 改论文与图表 $\rightarrow$ 渲染视觉自检 $\rightarrow$ 跑门禁 $\rightarrow$ `git commit`**”的节奏逐一落地通过核验的提案。
2. 每次涉及 `paper/main.tex` 或 `paper/supplement.tex` 实质改动后，同步更新 `paper/zh/` 与 `submission/`（若涉及 `submission/initial-cover-letter.tex` 中的主要结果摘要，同步刷新）。
3. 最终执行完整门禁检查：
   ```bash
   MATHLIB4_DIR="/private/tmp/hard-petal-PL.shV8K6yi/mathlib4" \
   BASE_TAG="$(git tag -l 'baseline-pre-astra-*' | tail -n 1)" \
   bash scripts/verify_overnight_gate.sh
   ```
   **只要该脚本返回非零退出码，禁止停止！必须读取报错、定位原因、修复并重跑，直到全部 Gate 100% PASS。**

---

### 阶段四：终极独立复审与晨起交付包（Morning Handoff）
在全部门禁通过后，跳出执行者视角，通读 `git diff` 与渲染后的 `main.pdf` / `supplement.pdf` 关键改动页，生成精炼高密度的中文汇报 **`overnight_artifacts/MORNING_REPORT.md`**，必须包含：

1. **一页纸核心摘要**：按重要性排序列出昨晚发现的真问题、最终落地的高价值升级（明确说明 Candidate A/B/C/D 的最终成败），以及总共产生的 `git commit` 列表。
2. **交叉核验红绿灯总表**：列出所有 Lean 证明（含 `#print axioms` 输出摘要）、原有及新增 Python 核验脚本、LaTeX 编译及视觉 PNG 检查的精确结果。
3. **主动淘汰的方案清单摘要**（索引 `REJECTED_PROPOSALS.md`）：坦诚列出哪些想法在核验或红队审查中暴露缺陷并被拦截。
4. **需要我早上人工拍板的事项（Action Items）**：包括待人工核对的文献、任何因环境缺失（如未配置 `MATHLIB4_DIR`）跳过的检查项、以及建议我优先查看的 `overnight_artifacts/diff/diff_main.pdf` 页码。

---

## 完成判定条件（Definition of Done）
仅当以下条件**全部成立**时方可终止 Persistent 循环：

- [ ] `scripts/verify_overnight_gate.sh` 最终运行 **Exit Code = 0**；
- [ ] `overnight_artifacts/01_AUDIT_REPORT.md`、`02_VERIFICATION_LOG.md`、`REJECTED_PROPOSALS.md`、`MORNING_REPORT.md` 均已完整落盘；
- [ ] 所有新增/修改图表均已导出 PNG 并完成视觉检查（记录于 `overnight_artifacts/visual_checks/`）；
- [ ] Lean 源码零 `sorry` / `admit`，且原有 Python/Lean 验证逻辑未被任何形式弱化；
- [ ] 工作区 `git status` 干净，所有变更均已按模块原子化提交在隔离分支上。
