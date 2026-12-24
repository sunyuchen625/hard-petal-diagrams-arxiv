# MedJM 稿件与 Lean 核验报告

**版本说明。** [Article.lean](../../lean/MedJM/Article.lean) 给出主文六条定理、七条引理。下文的完整内核重放、运行时间、行号日志和旧版排版记录来自原验证。上轮大修从 [859 项输入](publication/replay/sources.sha256)重新构建并完成[全量内核重放](publication/replay/success.txt)。小修稿 R3 重排了中英文主文的概率证明。作者确认后，另更新了中英文声明和 S1 方法段。全部 Lean 模块和证书未变。R3 的文本比对与 R2 的重放记录见[修订记录](publication/revision.md)。

## 如何读这份证据

[从源码开始](../../LEAN_CHECKS.md)　[英文证明指南](../../lean/MedJM/README.md)　[中英逐条定位](publication/current-claims.log)　[定理类型与公理](verification/Statements.log)　[定义展开](verification/Guide.log)　[少量查询](verification/query.log)

历史重放以 `82fd2db` 的输入为准，见[历史对照](publication/snapshot.log)。工具链为 Lean 4.36.0，Mathlib 为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，另有[八个依赖版本](verification/versions.tsv)。[小修版打包](packaging.log)采用新中英稿，859 个输入中有 849 个与历史清单逐字节相同。另有四份 TeX、两份文章检查脚本与四个只改了第三行注释的 Lean 文件。当前[独立源码包](medjm-lean.zip)不带编译对象。

```sh
python3 -I lean/check-medjm.py "$MATHLIB4_DIR" --article --history --fresh --jobs 5 --keep --out "$PWD/checked-report"
```

历史验证指定绝对输出路径，其他核验选项如上。先看[运行结果](verification/success.txt)、[退出码](verification/exit-code.txt)和[总日志末尾](verification/run.log)，再按需要查看分项。构建完成后可以直接加载保存的对象做 [Lean 查询](verification/Query.lean)。本次从源码包说明抽取原例，查询用时约 9 秒，返回两组公理清单和指定的定理类型。只运行 `lake build` 无法覆盖 Mathlib 扩展或全部论文接口。

## 逐条对应

这里的“已证”指主张在下述定义和原有数学假设下有通过内核的证明。与正文采用不同路线的地方单列说明。每行的“输出”直达 Lean 显示的类型和公理，其中 `⋯` 代表默认略去的证明参数。自然语言表述和模型的对应仍需作者或审稿人判断。

| 原文 | Lean 入口 | 结论与限制 |
|---|---|---|
| [1.1](../../paper/main.tex#L125-L130) | [theorem11](../../lean/MedJM/Article.lean#L30) · [输出](verification/Statements.log#L2329-L2337) | 对任意通往更短词的路径证明峰值下界。第二个下界保留一次插入后无交换的条件。 |
| [1.2](../../paper/main.tex#L142-L154) | [theorem12](../../lean/MedJM/Article.lean#L40) · [输出](verification/Statements.log#L2338-L2373) | 两个手性、刚性、非最小性、首降峰值、七步与四步实现、五个精确超额值已证。一般倍增词能走到某个最小图用到外部的路径完备性。 |
| [1.3](../../paper/main.tex#L168-L173) | [theorem13](../../lean/MedJM/Article.lean#L69) · [输出](verification/Statements.log#L2374-L2392) | 包括奇数阈值两个方向、显式平凡结词、同一路径的峰值与插入数最优。[全局无嵌套图版本](../../lean/MedJM/OutsideMinimum.lean)允许任意单瓣参考图。 |
| [1.4](../../paper/main.tex#L179-L184) | [theorem14](../../lean/MedJM/Article.lean#L79) · [输出](verification/Statements.log#L2393-L2408) | 任给最小的 $n$ 瓣目标词，奇数 $N\ge n+8$。上界路径只用普通移动，回到指定输入，恰好一次插入。下界覆盖全部较短终点。 |
| [1.5](../../paper/main.tex#L192-L197) | [theorem15](../../lean/MedJM/Article.lean#L88) · [输出](verification/Statements.log#L2409-L2422) | 任给合法的 $n$ 瓣目标词，奇数 $N\ge 5n+4$。证明刚性及首降代价，目标最小时得到精确超额四。[图形版本](../../lean/MedJM/OutsideTargets.lean)保持两条定理的不同前提。 |
| [2.1](../../paper/main.tex#L244-L254) | [lemma21](../../lean/MedJM/Article.lean#L98) · [输出](verification/Statements.log#L2423-L2472) | 包括轨道可删判据。从具体交换恢复两条指定边，处理奇偶、跨零、空弧、偶弧上配对和高度区间。 |
| [2.2](../../paper/main.tex#L275-L279) | [lemma22](../../lean/MedJM/Article.lean#L130) · [输出](verification/Statements.log#L2473-L2475) | 无单位模差与二面体闭包内所有删除均返回原轨道的充要关系。 |
| [2.3](../../paper/main.tex#L355-L360) | [lemma23](../../lean/MedJM/Article.lean#L134) · [输出](verification/Statements.log#L2476-L2483) | 孤立弦判据的双向结论，并给出从原词直接插入的见证。 |
| [3.1](../../paper/main.tex#L525-L532) | [lemma31](../../lean/MedJM/Article.lean#L146) · [输出](verification/Statements.log#L2484-L2510) | 相对 PL 环境同痕，固定静态部分。核对两根下降边的位置与端点、[四臂的实际高度](../../lean/MedJM/ReturnArms.lean)和第二根的高度零接头。 |
| [3.2](../../paper/main.tex#L620-L623) | [lemma32](../../lean/MedJM/Article.lean#L174) · [输出](verification/Statements.log#L2511-L2517) | **同一路线。** 撤销移位，回到原网格，整理成二股闭辫。 |
| [4.1](../../paper/main.tex#L756-L763) | [lemma41](../../lean/MedJM/Article.lean#L187) · [输出](verification/Statements.log#L2518-L2525) | 两支候选集合和表格索引的充要关系。模和、阻塞边与例外范围另有逐列证明。 |
| [4.2](../../paper/main.tex#L849-L853) | [lemma42](../../lean/MedJM/Article.lean#L194) · [输出](verification/Statements.log#L2526-L2534) | 分别核对最小性与刚性两种输入的结论。 |
| [5.1](../../paper/main.tex#L1017-L1033) | [theorem51](../../lean/MedJM/Article.lean#L207) · [输出](verification/Statements.log#L2535-L2569) | 在同一循环样本上证明四个渐近式与三个有限界。含二阶系数、误差阶和 $N≥9$ 的阈值。部分估计有独立证明。 |

[links.tsv](verification/links.tsv) 给每条配套结果标注角色。`direct` 表示证明项直接提及它，`transitive` 表示经其他证明体到达，`companion` 是针对同一内容的其他结果。[routes.log](verification/routes.log) 展示实际常量引用链。该检查区分声明的类型与证明体。某个常量出现在证明体中并不说明它是逻辑上唯一可用的引理。



## 几何和最小值到底覆盖到了哪里

**图形输入。** [Drawing](../../lean/MedJM/OutsideDiagram.lean) 的输入是实际空间折线、多重点处的不同高度、投影里直且横截的分支、按行进次序连接的简单外弧以及相交限制。`Unnested` 要求另一瓣除中心之外的每一点属于本瓣平面补集中的无界连通区域。没有预先给出合法词、斜率表、三角剖分或待证的同痕。

**从图读词。** [计数的局部变化](../../lean/MedJM/OutsideJump.lean)在每条线段的端点记账。[闭合时消去端点项](../../lean/MedJM/OutsideRegions.lean)，在无界连通区域上得到零。比较其他分支的两条相反射线可推出[中心扇区相邻](../../lean/MedJM/OutsideSector.lean)。所有瓣转向一致，必要时反转参数方向，空间坐标保持不变。[读图定理](../../lean/MedJM/OutsideRead.lean#L39)给出实际高度、唯一多重点、合法词、结和环境同痕。反向从任意合法词得到无嵌套画法。单瓣另用[简单折线环](../../lean/MedJM/RoofLoop.lean)。

**从词到结。** 这里取四维立方体的边界作为 PL 三维球面。[球面运动](../../lean/MedJM/SpaceLevel.lean)要求保持时间坐标，正向、逆向均联合分段线性。[扩大球面](../../lean/MedJM/SpaceCommon.lean)不影响结型比较。六类操作包含切口重读。普通路径只对插入、交换和删除计步。每一步可由相应的实际画法实现。[Realizes](../../lean/MedJM/OutsideRoute.lean)给出中间图和环境同痕，最高点由路径上的某幅图实际取得。

**两个最小值。** [petalNumber](../../lean/MedJM/SpaceNumber.lean) 在球面同痕类中取最小瓣数。[actual_minimum](../../lean/MedJM/OutsideMinimum.lean)证明这与所有合格画法中的最小值相同。[leastPeak](../../lean/MedJM/SpaceExcess.lean) 在确有路径通往最小图时取路径峰值的最小值。没有给空路径族指定一个有利的数值。刚性给出首降障碍。对本来就最小的词，长度为零的路径已使超额为零。

**小结型的下界。** [补空间上的方程](../../lean/MedJM/AngularAtlas.lean)与[有限仿射群检测](../../lean/MedJM/AffineCriterion.lean)给出排除较短代表所需的证据。[八字结识别](../../lean/MedJM/DrawingFigureKnot.lean)使用具体三股闭辫。倍增族还给出[二股闭辫的环面参数](../../lean/MedJM/TorusIdentification.lean)。匀速化的参数比较是环面内在同痕，空间 PL 结论由实际闭辫的构造承担。

## 补件与计算

| 部分 | 证据 |
|---|---|
| §4.5 | [四条固定切口路径](../../lean/HardPetalProofs/TriplePaths.lean)与[正文](../../paper/main.tex#L924-L1000)的 47 步相同。 |
| S1 | [12 条路径](../../lean/MedJM/PrintedMinimum.lean)的逐步合法性、终点和峰值。另核对[表 S1](../../lean/HardPetal/FigureEight.lean#L450-L476) 的可达性、归一化、轨道及五层集合。[一般迭代](../../lean/MedJM/RunsFinish.lean)只在证明给出的范围内断言达到最小值。 |
| S2 | [正支](../../lean/MedJM/PrintedPlus.lean)、[负支](../../lean/MedJM/PrintedMinus.lean)及[列关系](../../lean/MedJM/PrintedPairs.lean)覆盖端点、模和、候选与阻塞边。核对空范围、特殊小参数和闭合边。 |
| S3 | [相对三角移动](../../lean/HardPetalProofs/Geometry/Checked.lean)、[弦替换](../../lean/HardPetalProofs/PolygonalChord.lean)、[圆整提升](../../lean/MedJM/RoundingKnot.lean)、[访问次序](../../lean/MedJM/RoundingVisits.lean)。圆整部分给连续环境运动，PL 结论使用折线代表。[新 S3](../../paper/supplement.tex#L761-L841) 依次给出保序延拓、展开返回弧、整理股道和闭合。见[证明指南](../../lean/MedJM/README.md)。 |
| §5 与 S4 | [四个渐近式与三个有限界](../../lean/MedJM/CoverPaths.lean)，[条件交换](../../lean/MedJM/OrbitTypical.lean)，[条件覆盖率](../../lean/MedJM/CoverSize.lean)，以及[表 S4](../../lean/MedJM/FrequencyStatement.lean)的五行五列。正式模型用 $N=2m+5$，有限界从 $m\ge 2$ 开始。 |

**最后三处原生求值。** 旧版的三处位于 [FigureEightLayers](../../lean/HardPetal/FigureEightLayers.lean)。保留层定义、哈希集合、队列递推、原有命题和迭代上限。[build.cpp](../../lean/cert/build.cpp) 提供候选记录和索引。Lean 核验二进制列运算、合法后继、后继覆盖和反向来源，在同层用严格下降秩排除自我证明的环。[Worklist](../../lean/HardPetal/Lanes/Worklist.lean)将证书与原队列递推联系起来。`replay` 证明五个实际哈希集合的枚举各自与核验表互为排列。最终计数由内核归约。[表 S4](../../lean/MedJM/FrequencyStatement.lean)也用候选数据，完备性另由互斥分类和独立总数封住。

| 插入次数 | 7 瓣 | 9 瓣 | 11 瓣 | 13 瓣 |
|---:|---:|---:|---:|---:|
| 0 | 0 | 9 | 0 | 0 |
| 1 | 0 | 9 | 1,584 | 0 |
| 2 | 0 | 9 | 1,628 | 240,786 |
| 3 | 7 | 171 | 2,002 | 252,902 |
| 4 | 14 | 1,503 | 45,375 | 388,492 |

合计 934,491 条带层号记录。同一个词在不同层分别计入。从九瓣词 $f$ 出发，在峰值不超过 13 的路径中，$S_0,S_1,S_2$ 均无七瓣终点，$S_3$ 首次出现七瓣终点。至多插入两次时峰值自动不超过 $9+2\cdot2=13$，因此去掉峰值限制后，三次的下界依然成立。[Space.three_required](../../lean/MedJM/SpaceCosts.lean#L43-L46)将路径证据与球面最小性结合。[四个超额值](../../lean/MedJM/SpaceCosts.lean#L37-L41)区分了九瓣的 $f$ 和十三瓣的 $w$（Lean 中称 `start`）。前者的超额为四，后者的超额为零。到七瓣终点的最少插入次数分别为三和一。


## 外引结果和审稿边界

1. **定理 1.2。** [第 40–55 行](../../lean/MedJM/Article.lean#L40-L55)把四种断言分开。Lean 直接证明每个 $N\ge7$ 的倍增词有更短的同结型代表、任意走到较短代表的路径都要增加瓣数，以及凡能走到最小图就有正超额。要对所有这些词说“通往最小图的路径存在”，只在单独一项使用 [Trail.Connection](../../lean/MedJM/TrailConnection.lean#L11-L18)。该项对应[正文所引](../../paper/main.tex#L99-L104)的 [Colton 等的定理 1](https://doi.org/10.1016/j.topol.2019.106896)。它把结型相同变成有限移动路径，允许换一次读向，没有指定峰值、步数或终点的最小性。方向相反的蕴含已有内核证明。两个族的首降路径、$L_5$ 最小及五个具体超额值均不依赖这个输入。
2. **任意结。** [Presented](../../lean/MedJM/SpaceNumber.lean)要求至少有一种花瓣表示。有了输入词后，构造和极小性比较均在形式化范围内。任意驯服结都有花瓣图仍引用文献。定理 1.4 要求一个最小输入，1.5 的构造不要求输入最小。二股环面结的一般瓣数仍引用文献。
3. **引理 3.2。** [主文](../../paper/main.tex#L620-L644)与 Lean 都经原网格证明 PL 环境同痕。原来的带状邻域接口 [Lemma32](../../lean/MedJM/Lemma32.lean) 仍是独立的条件结果。圆整图用于读图，PL 论证以折线代表为准。
4. **公理和前提分开看。** 例如 `#print axioms HardPetal.Article.theorem12` 中没有 `Connection`。它出现在[一个蕴含式左侧](verification/Statements.log#L2353-L2357)。请与同一文件里的 `#check` 输出对照。这也是[简短复核示例](verification/Query.lean)同时使用两条命令的原因。

## 历史源码包的核验记录

| 核验 | 实测结果 |
|---|---|
| 源码和历史 | [原 859 项输入](verification/sources.sha256)记录历史重放的原始文件。全程 3927.2 秒，含一次 2263.8 秒的 [fresh 重放](verification/fresh.log)。运行在依赖已就绪、没有旧项目对象的环境，命令退出码为 0。 |
| 模块 | [统一导入](verification/MedJMComplete.lean)为 56 个独立库模块、108 个原扩展、29 个固定切口及有限估计模块、630 个 MedJM 模块。总计 823 个。 |
| 原声明 | [历史比对](verification/history.log)保留原 140 个模块的 4,140 项记录，按类别、名称、摘要、模块及出现次数核对，现有 4,170 项。另验 29 个模块的 316 项记录。核对的是历史清单记录的定理类型、定义体、私有项、构造子和归纳类型，允许以新证明建立原命题。 |
| 公理 | [逐声明输出](verification/Dependencies.log.xz)共 30,343 条，30,323 个不同名称。其中定理 24,703 条，24,683 个不同名称，含自动生成的辅助声明。没有项目公理。依赖均在 `propext`、`Classical.choice`、`Quot.sound` 内。仅以这些数字描述检查规模。 |
| 计算信任 | 本次编译的证明源码中 `native_decide`、`sorry`、`admit`、新增 `axiom` 均为零。传递依赖中没有 `sorryAx`、`ofReduceBool` 或 `trustCompiler`。当前 [native.tsv](verification/native.tsv) 为空。压缩包中旧版的同名文件用于历史比对。 |
| 交叉读取 | [二次核读](verification/crosscheck.log)对照注册表、导入、逐声明输出和 492 个指定定理的 `#print axioms`，包括 13 个编号入口。[20 个起点的 47 条引用路径](verification/routes.log)从[实际引用](verification/References.tsv.xz)生成。 |
| 中英原文 | [26 个编号陈述](verification/claims.log)的单处改动均被识别。[数据对照](verification/article.log)检查 12 条循环路径、4 条固定切口路径、5 张编号表及 8 个数组。[22 处扰动](verification/mutations.log)均被拒绝。文本摘要锁定已读版本，不能判定自然语言与 Lean 等价。 |
| 类型对照 | [编号命题](verification/numbered.log)覆盖 13 个入口、26 处改动。[独立例式](verification/countercheck.log)另有 11 处改动。先检查原项，在同样设置下逐处换数值、符号或前提，必须在预定证明项发生类型不符。这只验证原证明不能原样通过改动后的检查。 |

**如何辨认内核重放。** 本次运行的 Lean 4.36.0 在安装目录 `src/lean/LeanChecker.lean` 第 41–43 行用 `replayFromFresh` 导入指定模块，把得到的常量表交给空环境中的内核重放。入口 `MedJMComplete` 只有导入语句，包含全部项目模块。`fresh.log` 只有入口提示，需同时核对总日志的成功行和退出码。逐项公理另由 [Referee](../../lean/Referee.lean.in) 读取。

[原始记录](verification/logs.tar.xz)含 767 份逐文件构建日志、独立库构建记录、未整理的分项输出和改动样例。目录中供浏览的日志清理了行末空白。[完整运行日志](verification/run.log)给出计时及进程资源记录。最大 RSS 是单个进程的峰值，不能据此推断多进程总峰值。前轮 `gatev3`、`jformal1` 和 `petal-review.zip` 的结论限于前轮输入。本轮用上述命令覆盖当前证明，未重复构建旧的审稿包。未新开子代理。

**重放会跳过什么。** 同一安装目录的 `src/lean/Lean/Replay.lean` 第 176–189 行按 `isUnsafe` 和 `isPartial` 过滤声明。初次试验假设没有一项被过滤，在 `AffineTest.echelon._unsafe_rec` 上失败，原始记录中的 `first-scope.lean` 和 `first-scope.log` 保留了这次尝试。随后[逐项读取](verification/ReplayScope.lean)了实际标志和导入映射。20 条同名重复记录在导入后类型与证明体一致。[过滤清单](verification/ReplayScope.log)含 64 个 `._unsafe_rec` 和 23 个 `.ctorIdx._impl` 辅助定义。对应的普通定义都在重放范围内。共 30,236 个不同项目名称符合重放条件，其中包括全部 24,683 个定理名称。逐项检查后，保留项的类型或证明体中指向这 87 个辅助定义的边数为零，因而也不存在从定理间接到达它们的路径。这些执行用声明没有给定理增加公理。

**单独复核移动完备性。** [crosscheck.py](verification/crosscheck.py) 读取全部项目声明的类型与证明体引用，反向追踪 `Trail.Connection`，相同打印名称合并处理。13 个编号入口中只有 `Article.theorem12` 到达该项。`Space.doubling_positive`、`Space.doubling_values`、`Trail.plus`、`Trail.minus` 与 `Warp.CompactSphere.lemma32` 均没有到达该项的引用链。该测试只追踪这一显式输入，不能替代阅读其他前提。另见[证据文件摘要](verification/evidence.sha256)。

要在自己的重放结果上复核上述两项，可在仓库根目录执行下列命令。`r` 为刚才运行时保留的输出目录，`v` 为本报告随附的核验目录。这两个额外读取程序独立于纯源码包。

```sh
(
  set -eu
  r="$PWD/checked-report"
  v="$PWD/overnight_artifacts/medjm-lean/verification"
  . "$r/environment.sh"
  lean -j1 "$v/ReplayScope.lean" > "$r/ReplayScope.log"
  python3 -I "$v/crosscheck.py" "$r"
)
```

**源码格式。** `git diff --check d8f8c30 HEAD` 报告三处行尾空格，分别为 [StrandSteps 第 75 行](../../lean/MedJM/StrandSteps.lean#L75)、[WarpLines 第 54 行](../../lean/MedJM/WarpLines.lean#L54)和 [WarpRead 第 26 行](../../lean/MedJM/WarpRead.lean#L26)。保留已重放文件的原始字节以便核对摘要。

## 候审文件

历史[版面](publication/layout.log)、[模板](publication/budget.tsv)和[无障碍](publication/accessibility.log)记录对应先前版本。当前 PDF、源码包及声明见[本版核查](publication/revision.md)与[文件清单](publication/files.sha256)。

**给作者。** 投稿前核准[文末声明](../../paper/main.tex#L1265-L1291)和实际贡献，确认投稿授权以及原创、未发表和在审状态。无经费和无利益冲突沿用已确认信息。仓库链接须能指向同一份代码，或者明确随稿提供对应源码。详情见[文件清单](../../submission/SUBMISSION_PACKAGE.md)。
