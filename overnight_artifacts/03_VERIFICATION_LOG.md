# 验证记录　从输入锁定到读者复查

**证据边界**　时间均为 UTC。基线为 `39faee44fa77212e5dad9484d391022c863cf753`。本轮数学与排版源为 `6cc38bd6568156194ef67b044a4f28d5a6fe7868`，含检查逻辑和审稿包的门禁输入锁在 `a25f7e0e2ce88afcdef48befe6d1dca074fd5cc1`。其后单独提交证据、研究附记和报告。报告会随核查更新。脚本、论文和图表的重建不依赖研究笔记。所有 Lean、Python、C++、TeX 和 PDF 运算均在 AutoDL 的 `/root/autodl-tmp/knot-audit` 内运行，CPU 侧，无 GPU 作业。本地负责编辑、版本管理、传输和目检。见[环境与版本实测](lifecycle/logs/runtime)。历史的 [02 日志](02_VERIFICATION_LOG.md)仅对应上一轮。独立审阅索引见[复核簿](lifecycle/REVIEW_LEDGER.md)。

**冷门禁状态**　第一次运行在 `630b70d` 的 Gate 2 退出 1，子进程 Lean 返回 134。修复资源问题后第二次运行于 2026-12-20 09:03:21 开始，236 项输入清单 SHA-256 为 `8c0f05e47efefe84871d8d092b3af251beaf48601721f413e569346e8c93f2b1`。这轮对应 `b9c42c5` 的 140 模块，11:16:59 [完成](lifecycle/logs/gatev2)，[退出 0](lifecycle/logs/gatev2.exit)，用时 133 分 38.371 秒。对另 29 个模块的[独立运行](lifecycle/logs/extratest1)在 11:18:02 [退出 0](lifecycle/logs/extratest1.exit)，耗时 42 分 43.541 秒，含合并内核重放与十项对照。两轮不能合称完整新门禁。扩充后的[预检](lifecycle/logs/wpv3)记录 283 项[门禁输入](lifecycle/logs/preV3/inputs.sha256)，清单 SHA-256 为 `bbd54e95f7a188ae1628a627499f411575984fca230c1e10a3a46e2533d647be`。预检只确认输入、文献元数据及打包。下列分项成绩对应注明的独立运行。

## 1　环境和重放入口

|项目|本轮实际环境|
|---|---|
|资源|Linux x86_64，cgroup `1500000 100000`，内存 85,899,345,920 字节。工作线程上限按配额从 15 再减 4。初始构建和缓存分用 3 和 4 个线程，主门禁单独绑定 CPU 1，进程虚拟内存上限 42 GiB。独立小任务另绑核。门禁的 Java 堆上限 2 GiB，单 CPU。协作板用锁更新 KNOT_CPU。|
|Lean|4.36.0，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`，Lake 5.0.0-src+611c117。分发包[校验值](lifecycle/logs/lean-sha)。[Mathlib](lifecycle/logs/mathlib-source) 为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，独立于项目构建目录。|
|执行环境|Python 3.10.8，G++ 11.3.0，PyMuPDF 1.28.2、pdfminer.six 20260107、pypdf 7.4.1、Pillow 12.3.0。Poppler 26.12.0。单独的历史复算与绘图工具见对应源码导入。|
|排版|TeX Live 2026，pdfTeX 1.40.29、XeTeX 0.999998、LuaHBTeX 1.24.0、latexmk 4.90、latexdiff 1.4.0、BibTeX，Java 17，veraPDF 1.30.4。中文由 XeLaTeX 与 Fandol 生成，用 Adobe-GB1 映射补正实际使用的字符。标签版补件用 LuaLaTeX。|
|印刷样张|[Springer 原包](https://media.springer.com/full/springer-instructions-for-authors-assets/zip/814998_birkjour.zip) SHA-256 `64762ef1504257b35ff8b7e77aae6a3616e8e2e5dae1a378c2906a65cd4658c8`。类文件 `e257a57fe0b91434c54fe99304ef8c7fa8abef30b36c08f98d5df74a649b9e46`。在临时树中换类，英文交付源仍用 amsart。|

**抽检环境**　先 `ssh -p 13445 root@connect.cqa1.seetacloud.com`。下列命令供该实例尚保有工作区时使用。只读抽检不要另开全构建。

```sh
export CUDA_VISIBLE_DEVICES="" KROOT=/root/autodl-tmp/knot-audit
export TMPDIR="$KROOT/tmp" HOME="$KROOT"
cd "$KROOT" && . ./env
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
taskset -pc 1 $$ >/dev/null
cat logs/gatev3.exit
tail -12 logs/gatev3
grep -F 'third_checked' logs/gateoutv3/decls/native.tsv
grep -E 'sorryAx|ofReduceBool|trustCompiler' logs/gateoutv3/decls/axioms.log
```

最后一个 grep 预期找不到记录，退出码 1。先确认公理表非空。完整重建须在干净树、确认可用配额并先更新状态板后执行。用含八份报告及证据的完整交付分支（下文 `final`）并保留标签、历史。单独检出 `a25f7e0` 未包含报告，无法完成报告验收。环境文件会将 HOME 重定向至 `$KROOT/home`。已有独立审稿包另有命令。

```sh
set -euo pipefail
export VERAPDF="$KROOT/toolset/verapdf/verapdf" JAVA_HOME="$KROOT/toolset/zulu"
export PATH="$JAVA_HOME/bin:$PATH" BIRKJOUR_CLS="$KROOT/birk/birkjour.cls"
export JAVA_TOOL_OPTIONS="-XX:ActiveProcessorCount=1 -XX:+UseSerialGC -XX:-UsePerfData -Duser.home=$HOME -Djava.io.tmpdir=$TMPDIR -Xmx2g -Djava.awt.headless=true"
export MATHLIB4_DIR="$KROOT/mathlib4" BASE_TAG=baseline-pre-medjm-20261220-0104
ulimit -v 44040192
root=$(mktemp -d "$TMPDIR/replay.XXXXXXXX")
git clone --no-hardlinks "$KROOT/final" "$root/src"
cd "$root/src"
test -s overnight_artifacts/03_VERIFICATION_LOG.md
test -s overnight_artifacts/lifecycle/REVIEW_LEDGER.md
export GATE_LOG_DIR="$root/evidence"
time bash scripts/verify_overnight_gate.sh 2>&1 | tee "$root/run.log"
```

若实例已经释放，应在允许的 CPU 工作区重建上述依赖并核对类文件、Lean、Mathlib 版本。只需重演有限性论证时用[独立包说明](lifecycle/reviewer/README.md)，其范围不含 PDF 和 Git 历史。

## 2　基线与重建记录

|对象|运行证据|读法|
|---|---|---|
|旧核心|[build 与 Main](lifecycle/logs/core0)、[fresh](lifecycle/logs/checker0)|24 分 1.088 秒及 0.856 秒，重放 7 分 22.342 秒。FigureEightLayers 单模块 1,241 秒。|
|旧扩展|[verify.sh](lifecycle/logs/proofs0)、[清单](lifecycle/logs/digest0b)|十分钟 54.725 秒。31 个核心、一个伞模块和 60 个扩展合计 92。项目定理含辅助项 11,865，检查的声明签名及定义记录 3,110。|
|六套旧程序|[总检](lifecycle/logs/base-verify_all.py.log)、[小规模](lifecycle/logs/base-verify_small_n.py.log)、[倍增](lifecycle/logs/base-verify_overnight_doubling.py.log)、[图](lifecycle/logs/base-verify_overnight_figures.py.log)、[稿](lifecycle/logs/base-verify_overnight_manuscript.py.log)、[概率](lifecycle/logs/base-verify_overnight_petaluma.py.log)|每个用 `python3 -I` 单独重演。五份文件逐字保留，第六份稿件检查原行有序保留。[库存检查](lifecycle/checks/inventory.py)在开始、封存和验收时检查源。|
|独立中间轮次|[核心](lifecycle/logs/core1)、[fresh](lifecycle/logs/checker1)、[扩展](lifecycle/logs/proofs1)、[合并回放](lifecycle/logs/freshall1)|21 分 53.368 秒，7 分 22.621 秒，32 分 52.228 秒，37 分 45.201 秒。各次规模不同，不能将这四个数字合称最终 169 模块耗时。|
|扩充断面|[126](lifecycle/logs/digest6b)、[137](lifecycle/logs/digest7b)、[140](lifecycle/logs/digest8b)|记录数从 3,925 到 4,091 再到 4,140。137 在 126 上加入 11 个 Shield，140 再加三个 Triple。历史 99、106、110 的声明投影也在比较范围内。|

**失败与修正**　[第一次冷构建](lifecycle/logs/gatev1)完成耗时 1,264 秒的层模块，在 Lake 构建 HardPetal.Main 时抛出创建线程错误，耗时 31 分 24.309 秒。[设置 -s65536](lifecycle/logs/maincases65536.mem)最多采到 196 个系统线程。这些探针的峰值均为采样峰。[单独禁用异步 elaboration](lifecycle/logs/maincaseDElabasyncfalse.mem)仍出现 42 个系统线程、虚拟内存峰 43,881,176 KiB。[指定 -j1](lifecycle/logs/maincasej1.mem)降为 5 个系统线程，峰 5,089,868 KiB，常驻峰 572,848 KiB。辅助线程不等于并行作业数。[对照](lifecycle/logs/mainpinned)及 [Lake 参数](lifecycle/logs/workerprobe)支持在 `bf7a5fc` 将 -j1 明写入直接调用与 Lake 项目参数，保留环境并发限制。没有放宽内存限制，也没有跳过 Main 或重放。见 pool90。

## 3　Lean 实际证明了哪些命题

[源码地图](../lean/HardPetalProofs/README.md)给出逐模块入口。[声明审计器](lifecycle/checks/lean_audit.py)把可比较的类型、定义体、私有声明、构造器和归纳类型分别记录，检查重名、迁移与多重性。收集公理时包含辅助定理，基线枚举见[原生依赖逐对表](lifecycle/logs/base-decls/native.tsv)和[公理原文](lifecycle/logs/base-decls/axioms.log)。完整回放将审计命令去掉，只保留导入。公理传递闭包、内核重放与论文语义比对分别回答不同问题。

|对象|输入、量词和导出内容|仍需检查什么|
|---|---|---|
|1.1、2.1–2.3|[ChordLock 80](../lean/HardPetalProofs/ChordLock.lean#L80)和 [ChordOrbit](../lean/HardPetalProofs/ChordOrbit.lean)用合法词、长度下界、轨道和一插闭包。回退与循环切口的逆命题独立检查。对所有较短词限制路径峰。|只有再知道原图非极小时，才可据此称难。结型保持用文献。|
|1.2|[SevenMoves 195](../lean/HardPetalProofs/SevenMoves.lean#L195)取 $k\ge2$，[FourBounded 26](../lean/HardPetalProofs/FourBounded.lean#L26)取 $k\ge1$。两式对任意峰 B 给首降的充要条件。|不能把存在一条到较短词的路径换成到最小词。环面结和镜向的识别另证。|
|3.1、3.2 及 S3|[Checked](../lean/HardPetalProofs/Geometry/Checked.lean)、[PolygonalChord](../lean/HardPetalProofs/PolygonalChord.lean)、[RibbonFaces](../lean/HardPetalProofs/RibbonFaces.lean)、[ConeIsotopy](../lean/HardPetalProofs/ConeIsotopy.lean)分别检查相对盘移动、弦到圆整、边面置换、给定互逆边界固定映射后的时空分片及接缝。|顶点圆序如何决定整体球面延拓、统一两条提升、辫闭包与手性用书证。输入同胚的数据不能自行证明这种数据在全局存在。|
|1.3、4.1 及 S2|[OmegaSpectrum](../lean/HardPetal/OmegaSpectrum.lean)的峰、一次插入、精确超额以目标长度一为准。[Residues](../lean/HardPetalProofs/Residues.lean)与 [Exceptional](../lean/HardPetalProofs/Exceptional.lean)补模和及例外候选。|外部至七瓣分类仍须引用。表格按原文列序用另一程序逐项重建。|
|1.4 与 4.2|[BlockTheorem 94](../lean/HardPetalProofs/BlockTheorem.lean#L94)假设合法词、Safe、奇 N、$N\ge \lvert p\rvert+8$。可达性对精确输入列表成立，含单字母。Safe 只要求原峰下不能到较短词。|极小性经保结型蕴涵 Safe。原上界路径准用转高。补入 [rigid_replacement](lifecycle/research/fixedcut/RigidTransfer.lean#L26) 与 [theorem14_fixed](lifecycle/research/fixedcut/Contracted.lean#L73)，预切后只用普通步和遍历轮换。具名股的有限追踪另见[独立重演](../scripts/verify_overnight_inflation.py)。|
|1.5、合并移动|[ShieldTheorem 25–53](../lean/HardPetalProofs/ShieldTheorem.lean#L25)以 `Plain` 给普通步上界，对大移动系中任意较短终点给峰及插入次数下界。长度条件为 $N\ge \lvert p\rvert+8h$，覆盖非空。[TripleTheorem 110](../lean/HardPetalProofs/TripleTheorem.lean#L110)为扩充移动给同一见证。|未假设 p 极小，往该长度的精确代价未必就是结超额。印刷与合并证书合计 47 步，另一组独立块证书 49 步。不能混配切口。|
|S1|[FigureEightLayers](../lean/HardPetal/FigureEightLayers.lean)及 [FigureEightCounts](../lean/HardPetal/FigureEightCounts.lean)确定层、闭包、插入次数。|下表三项依赖编译器。七瓣最小及八字结识别需外证。|
|5.1 及 S4|[PetalumaBridge 675、697、715](../lean/HardPetalProofs/PetalumaBridge.lean#L675)设 $N=2m+5,m\ge2$，分母为全体循环词数。[ShortExchange 214](../lean/HardPetalProofs/ShortExchange.lean#L214)对 $N\ge5$ 奇及固定 x 给出未筛 A 的 $\Pr(E_x)=1/((N-2)(N-4))$。保留旧 $F_N,75/N,84/N$ 及 [FiniteEstimates](../lean/HardPetalProofs/FiniteEstimates.lean)。[新证书](lifecycle/research/finite/FiniteTheorem.lean#L10)从同一循环词空间证明 $3F_N/8,9/(4N),3/N$。|二阶项、覆盖率及稿外附记以书证为准。表 S4 的 11、13 两行及 5、7、9 三行的 D 和 C 列均为独立程序的枚举。小普查对前三个较小规模核总量、无公共边及刚性数量。|

**原生求值的逐项传播**　下表按“定理依赖某一个原生公理”计，同一定理可依赖多项原生公理，故各行会重叠。140 模块中的 13,988 项包括内部辅助项，不等于论文定理的数量。类型 1,899、定义体 1,344、私有 632、构造器 211、归纳类型 54。基线声明表 SHA-256 `2dcb3fbdc7cb44b57ca5f86b574634af35c68393664c9a28e9cd275d4aa42b30`，扩充后为 `f97fa5e609a5ca14c1861ec2a1a2e9b26e200f537ab4fc111b4ee53a5f77d858`。

|入口及基线行|原来依赖的定理项数|本轮|改变|
|---|---:|---:|---|
|FigureEightLayers 115，verified|18|17|减少同一条 fourth_reaches_new_rep 依赖|
|同文件 159，third_checked|8|7|同上|
|同文件 176，fourth_checked|5|4|同上|
|Proofs 364，counts5|1|0|内核规约|
|Proofs 365，counts7and9|1|0|内核规约|
|RigidCounts 63，rigidSmall|1|0|由分桶计数接回刚性|
|有序依赖对 / 定理并集|34 / 25|28 / 21|三个入口已消除|

[第一次尝试](lifecycle/logs/try-kernel-small)展开排列库遇不透明定义。[整次九瓣](lifecycle/logs/try-perm-kernel)在试验内存限额下抛出 bad_alloc。[单桶](lifecycle/logs/bucket2)及[一百二十桶](lifecycle/logs/kernel9a)分开规约成功。对层计算，[零层](lifecycle/logs/try-kernel-layer0)、[一层](lifecycle/logs/try-kernel-layer1)探针停在 HashSet.size，[第一份复合证书](lifecycle/logs/try-kernel-layer2)停在 contains。后两份未证明无法改造。`leanchecker --fresh` 接受公理声明，不能据此消去 native 信任。140 模块中标准公理 propext、Classical.choice、Quot.sound 的引用项分别为 13,338、4,238、12,095。源和传递依赖检查均未发现新增手写公理、sorry、admit、sorryAx、ofReduceBool 或 trustCompiler。无效探针的错误输出与正式库分开。

复核者为 lean07、proofaudit09、kernel16、decl24、proofbridge17、geo32、auditshield63、triple68、closure76、bound99。[基线指纹](lifecycle/checks/base-declarations.tsv)加上原定义保留检查可发现声明变化。它不自动判断自然语言与 Lean 等价，尤其不能替作者作拓扑识别。

## 4　独立枚举与突变

[历史包的分级核验记录](lifecycle/logs/package3)中 `short` 为 1 分 38.067 秒，`finite` 为 8 分 4.877 秒。下表的 16 个驱动均以 `python3 -I scripts/verify_名称.py` 运行。另有三个核验器和四个由驱动编译的 C++ 程序。终版还含一套附加 Python 例证和独立的第五个 C++ 层程序，见 §7–8。各驱动的范围由源码和命令输出共同限定，精确穷举与有限抽样分开。

|驱动|核对的量及范围|
|---|---|
|[all](../scripts/verify_all.py)、[small_n](../scripts/verify_small_n.py)|原始交换定义对快速算法、镜向、Fox 及 Jones、小规模循环词。Ω 的全部小边界 9 至 23 已包括在 9 至 61 的奇数扫描中。另验若干规模至 201。重建 S1 的分层集合。|
|[overnight_doubling](../scripts/verify_overnight_doubling.py)、[peaks](../scripts/verify_overnight_peaks.py)、[local](../scripts/verify_overnight_local.py)|两支 $k=1,\ldots,40$ 的前缀、峰与 160 个 Fox 子式。正支 k=1 的五瓣词已极小，不要求首降。验证较强的首降模板并否定一条延续。更换外部后的局部不变量不控制所有路径。|
|[overnight_chords](../scripts/verify_overnight_chords.py)、[inflation](../scripts/verify_overnight_inflation.py)、[shields](../scripts/verify_overnight_shields.py)|孤立弦与奇段、宿主收缩、块内交换和保留股、四组固定切口路径及加块后的外部。|
|[overnight_census](../scripts/verify_overnight_census.py)、[cover](../scripts/verify_overnight_cover.py)|普查分别按剪枝、对称轨道加权，覆盖分别按读词次序与高度位置生成。精确比较至十三瓣的印刷计数和覆盖分布。实现见 [census](lifecycle/checks/census.cpp)、[census_order](lifecycle/checks/census_order.cpp)、[cover](lifecycle/checks/cover.cpp)、[cover_by_height](lifecycle/checks/cover_by_height.cpp)。|
|[overnight_petaluma](../scripts/verify_overnight_petaluma.py)、[frequency](../scripts/verify_overnight_frequency.py)、[marked](../scripts/verify_overnight_marked.py)、[escape](../scripts/verify_overnight_escape.py)|尾和及 $F_N\le 9/N$ 逐奇数 $9\le N\le1005$ 用有理数，含 $m=6$ 取等。另在 85、105、201、501 以精确容斥和浮点指数检验 $75/N$ 与 $84/N$。新版另以容斥、开关、标记及接缝、逆路径计数比较。给定 $E_0$、不预筛 $A_N$，逐奇数 7 至 121 核四条附加边的槽位计数。|
|[overnight_figures](../scripts/verify_overnight_figures.py)、[manuscript](../scripts/verify_overnight_manuscript.py)|读取两语原图、箭头、交叉、S3 坐标、路径、峰、轨道及表格。S1 的 153 个状态与五层 934,491 条记录属于不同闭包。后者不得按互异全局状态解读。|

[block_colors](lifecycle/checks/block_colors.py)对至九瓣各循环词重算跨界配对的合法基点集。[contraction](lifecycle/checks/contraction.py)核验 127,680 次普通插入与 16,182 个互素步长案例，5、7 瓣取全部循环词，9 至 17 各奇数规模分别抽 24 个宿主词，词内穷尽普通插入。[extension](lifecycle/checks/extension.py)给出 134,480 个三角形及 33,390 个有理点检查，其中 2,680 个接缝点，和书证的仿射与反函数计算互证。

**突变**　[早轮实测](lifecycle/logs/mut2)拒绝 21 次有正对照的破坏。[正式套件](lifecycle/checks/mutations.py)含 23 项基本、6 项块路径、4 项表头和题注、5 项 Lean，共 38 次拒绝、37 种改动。十五瓣插入反号分别交给文本一致性检查和单字宿主还原时的块内配对检查。还故意损坏一次跨缝、幸存高度、m=6 时 t=3 的尾项、锥体、图示方向和峰。每项先显示正常对照能通过，再要求变异进程非零。Python 须报 AssertionError 和预设片段，Lean 须报 error 和预设诊断片段。在临时副本上操作。[引文检查](lifecycle/checks/citation_tests.py)另拒绝六次，包括中英同时改错、单语改错、版本混淆与错误链接，恢复后再验。[记录](lifecycle/logs/cite41)列出了六种错误。门禁不接受用缺依赖、路径失效、超时或任意非零代替指定拒绝。

## 5　论文、图件、投递包

旧中文[首次构建](lifecycle/logs/base-paper-zh-tex.log)因找不到 FandolSong-Regular 失败。在隔离的 TeX 树补齐字体后，[旧英文](lifecycle/logs/base-paper-tex.log)、[旧中文重试](lifecycle/logs/base-zh2)及[旧信件](lifecycle/logs/base-submission-tex.log)重建为 19、10、15、8、1、1 页。旧主稿[换类试印](lifecycle/logs/birk-base)19 页，表 1 超宽 2.80319 pt，另有 badness 1776。[更新机检说明后的试排](lifecycle/logs/trial42)和[逐项页数](lifecycle/logs/draft42/budget/budget.tsv)给出 24 组对照。正式两种主稿模板各 20 页，不能以末页剩余行数担保出版商排版。

[PDF 验收](lifecycle/checks/pdf_qa.py)逐份通过 pdfinfo 与 pdffonts 读取页数、嵌入和映射。拒绝 Type 3、未嵌入或无映射标记的字体，另逐码检查实际使用的 Fandol、CMEX 和 CMSY 字符。四本论文同时要求 CMEX10 与 CMSY10。Poppler、PyMuPDF、pdfminer.six、pypdf 分别提取六份文本，检测缺字、CID、私用码、替代符、未解析引用、标题、作者和一组数学符号。检查双语的内部目标、页号、超链接矩形、书签定位及外链字符串。日志以最后一次排版为准，拒绝 Overfull、Underfull、缺字符、警告和悬空引用。四套程序对公式的布局顺序可能不同，不要求字节相同。

|交付件|实测页数及验收依据|
|---|---|
|[主文](../paper/main.pdf)、[补件](../paper/supplement.pdf)|20、20。与同引擎下的独立源包重建逐页比对文本、标签和 144 dpi 像素。|
|[中译](../paper/zh/main.pdf)、[中文补件](../paper/zh/supplement.pdf)|15、15。三个 Fandol 字体的 ToUnicode 补正保留页面流、链接和各页 180 dpi 像素。|
|[信](../submission/initial-cover-letter.pdf)、[标题页](../submission/title-page-and-declarations.pdf)|各一页。[两语核对](lifecycle/logs/draft42/align.log)含 41 与 5 组文献位置、姓名、可见邮箱、作者分工和声明。ORCID 仅验录入一致性和校验位。|
|[英文合卷](lifecycle/visual/en-combined.pdf)、[中文合卷](lifecycle/visual/zh-combined.pdf)|40、30 页，各有 39 枚书签、109 个内部跳转。命名目标分别 135、125 个。URI 链接分别 12、11 个。|
|[主稿差异](diff/diff_main.pdf)、[补件差异](diff/diff_supplement.pdf)|29、21 页。对照 `39faee4` 由 [diff.sh](lifecycle/checks/diff.sh) 生成。只作审稿参考。|
|[在线补件](../submission/ESM_1.pdf)|[辅助阅读验证](lifecycle/logs/access8)中有 1,212 个公式结构、12 个数学数组及等式布局，67 个表头、161 个数据格，24 枚书签，79 个命名目标。veraPDF 的 UA-2 机器规则 1,728 条、检查 281,500 项，无失败。人工听读仍须进行。|

[两图导出](lifecycle/checks/print_art.py)和[读取记录](lifecycle/logs/render41)覆盖 600 dpi 未压缩单通道 TIFF、300 dpi 图片与重点放大、独立数组图版。逐图诊断在[报告 04](04_VISUAL_AND_PROSE_PLAN.md)。[历史环境回编](lifecycle/logs/mix42)另用 TeX Live 2021、2025 的独立发行树检查两个期刊包和一个双入口预印本包。跨版本比较标签、页数，每版内部检查书签，另在各自合卷核对跳转，不要求不同版本具有相同字节。线上预览仍须由作者核准。

## 6　独立复核包和稿外研究

[独立复核包](lifecycle/reviewer/petal-review.zip)的 [SHA-256](lifecycle/reviewer/petal-review.zip.sha256) 是 `075e19458ba866e4d559001cba23d457a0fc291e885e75159724c0482f0093d2`，223 个文件、843,199 字节。[两次打包与短测](lifecycle/logs/rpack5)的散列相同，短测 1 分 37.166 秒。在新目录解压后用 `bash check.sh short` 或 `bash check.sh finite`。`bash check.sh formal` 另需预构建的指定 Mathlib。`bash check.sh all` 从新解压目录依次执行有限和形式化入口。包内不含论文排版、旧库 38 项破坏测试、六项引文负例、Git 历史比对及本轮稿外附记。包内 `REVISION` 指向数学源 `6cc38bd`，附带的说明和 `check.sh` 取自打包时的目录。已经包含作者信息和原有声明，须在签认后使用。

- [历史程序](lifecycle/research/history.py)对 `0bee5a7` 旧稿、Jones 归一化、扰动族、连续的伪随机流做[独立复算](lifecycle/logs/hcompare1)。没有将旧 S4 和新 S4 互作证据。
- [旧路径 B2](logs/B2.log)有[原版重放输出](lifecycle/logs/older29)，此轮由[生成器](lifecycle/research/archive_paths.py)转换为[独立 Lean 见证](lifecycle/research/ArchivedPaths.lean)。[第一轮失败](lifecycle/logs/archive1)因分行拆开 `+kernel`，错误恢复项使用 sorryAx，不采信。[第二轮](lifecycle/logs/archive2)编译 5.685 秒，新内核重放 1 分 37.822 秒，17 条直接与 6 条复合上界都通过。它们单独校验，不计入正式的 169 模块。极小性与下界另核。
- [双极点程序](lifecycle/research/marked_series.py)与[输出](lifecycle/logs/mseries1)另验 $N=5,7,\ldots,65$ 的有理系数和九瓣的六个整数。证明的截断余项及历史结果取舍见 [02](02_INNOVATION_AND_OPEN_PROBLEMS.md)。独立审阅有 historic88、local95、recur96、arch97、poles98。

## 7　同一批五层词的独立逐项比较

在 169 个证明模块之外，[逐词脚本](lifecycle/research/layers/run.sh)以已构建的核心为输入。它先用 [C++17](lifecycle/research/layers/orbit.cpp) 直接在循环差分的轨道上求闭包，再拦截[原 Python 搜索](lifecycle/research/layers/read_python.py)每层空队列时的全部成员，最后用 [Lean 导出](lifecycle/research/layers/LayerDump.lean)读取五个定义本身。三路保留层号、完整词和重层，检查长度、排列与层内重复后排序逐项比较。首次拆分运行的 [C++](lifecycle/logs/orbit3)、[Python](lifecycle/logs/pydump1)、[Lean](lifecycle/logs/layerdump1) 及[直接比较](lifecycle/logs/compare1)各通过。额外六个拒绝测试含一条同层等长的合法替换。输出按完整排序记录的 SHA-256 为 `33ee8af4b64f97fa71acdc1e6885bc3ad310d3c28dc270de6c8b9de5dc63d0e8`。三方未比较每一条中间边。C++ 内的对照枚举共用若干基础函数。这项复核不消除编译器信任。见 [计数说明](lifecycle/research/layers/README.md)及 orbit104、members105、weights106。

另取保留的三个未排序导出文件做[系统排序比较](lifecycle/logs/independentSort)。各含 934,491 条。三文件原散列不同，按字节排序，不加去重选项，逐字节和散列结果相同。直接检查次序会误报差异。保留重数可查同一词多输出一次的情形。

[完整串行复跑](lifecycle/logs/replaylayers1)用时 9 分 42.687 秒，[退出码为 0](lifecycle/logs/replaylayers1.exit)。源码、原脚本及 FigureEightLayers.olean 的散列在前后比对。一条命令为 `bash overnight_artifacts/lifecycle/research/layers/run.sh`，在设定 TMPDIR 并完成核心构建后执行。脚本检查已有 olean 的存在与本次运行内的稳定性。另有同源的冷构建记录。未将这次单独复跑使用的 olean 与冷构建的产物按散列对照。

## 8　补入的 29 个证明模块

**切口与量词。** 140 个模块外加[固定切口的 11 个](lifecycle/research/fixedcut/README.md)和[概率的 18 个](lifecycle/research/finite/README.md)，共 169。`Opening` 限定顺序而 `Counts` 记录三种步数。对任意合法内词与奇数 $M\ge9$，`ordinary_path` 给上界脚本。另取奇数 $N\ge\operatorname{length}(p)+8$ 并假设 `Safe p`，`theorem14_fixed` 才把同一个起点的峰下界、普通脚本、首三步合并、刚性条件和精确代价写在一个存在量词下。内词的结型极小性需外证。[主定理调用](lifecycle/checks/extra_contracts.lean.in)只带稿件所需的组合前提。另一调用把 $A\setminus R$ 换成 $A\cap B$。奇数 $N=2m+5$ 只需 $m\ge2$。除了文中三个有限界，中间还得 $61/(28N)$。切换法中确定的翻段只在正向扇区上均匀，反向靠反序给计数同分布。不能将两者误合成原词均匀分布。

**清单和反例。** [独立清单](lifecycle/logs/extraDigest2)增加含辅助定理 546 项，投影记录 316 条，合计 14,534 个含辅助项的定理、4,456 条声明记录。投影记录类型等信息，源文件清单另核证明文本。新增投影 SHA-256 为 `3825be7eb57ae7f5aeb2798816234d938e44c858cb470eaa23554cf4bc88fecf`。新增项里 propext、Classical.choice、Quot.sound 的传递依赖各 523、204、473 项，未增加原生依赖。见[公理原文](lifecycle/logs/extraDigestOut2/axioms.log)。[最初未锁定清单](lifecycle/logs/extraDigest1)和[突变锚点不唯一](lifecycle/logs/mutextra1)均使检查非零。定位第二个边界后，[十项拒绝](lifecycle/logs/mutextra3)连同前后正对照通过。两项人为加前提 `Rigid p`、$m\ne2$ 仍能编译，且公理不变。调用和类型比对都拒绝。另四项破坏交换数、常数、剥离界及区间，四项删除、替换、重复、乱序导入。[故障输出](lifecycle/logs/mutextraOut3/rejection.log)中故意失败后 Lean 产生的恢复占位不能用于说明正式依赖。

**独立试算。** [专用脚本](lifecycle/checks/extra_examples.py)及[实测](lifecycle/logs/examples3)逐个奇 $9\le M\le203$ 用五个内词回放 490 例。同一开头可按 $IXDX$ 或 $IXXD$ 计步，在第四步同词，第五步首次低于起始长度 N。交叉验证 99 个匹配分布的 813 个正阶矩。在 5、7、9 瓣对全部线性排列检查定向扇区、两符号误差和首尾接缝。复核 matchlean110、switch111、stein112、pathcost113、addproof114、examples115、ordermoves116、contracts117、synthesis130、conjunction131、gatedocs132。

## 9　三个稿外推导及独立复查

**圆桌误差。** 在仓库根目录执行 `python3 -I overnight_artifacts/lifecycle/research/dinner/review.py`。另需 SymPy 1.14。见[五页成品](lifecycle/research/dinner/finite-note.pdf)、[排版](lifecycle/logs/dprint6)、[独立验算](lifecycle/logs/dreview6)。首次把脚本目录与仓库根分开，[清单根目录不一致](lifecycle/logs/dreview1)，随后[缺少间接脚本](lifecycle/logs/dreview2)。最后在同一目录核全五个依赖脚本和标记级数，验算两种递推、端点、反例和五行表。六个破坏样本均被拒绝。附记单独检查，不计入稿件六份 PDF、169 个 Lean 模块或主门禁。第 2 页引表及递推，第 5 页列文献。另见[原页出处](lifecycle/research/dinner/README.md)及[三份扫描的散列](lifecycle/logs/poulet5)，未将原刊拷入仓库。复核 analytical127、note128、dcheck129、poulet158、old171。

**交换识别。** [七页附记](lifecycle/research/exchanges/isolation.pdf)的[排版日志](lifecycle/logs/exchanges/fastprint3)和[计算](lifecycle/logs/exchanges/exall7)单列。逐字匹配与扫描器检查全部五、七、九瓣有向循环词。又在 5–101 的 49 个奇数规模各查七个打乱的词与两类极值族。之字词在 $N=100\,001$ 时有 99,998 个动作，2,499,950,000 个带基点的动作由压缩表示求数，没有逐项展开。极值构造检 4,094 个有序分拆，另验 2,155,270 条颜色串、六种段长下 $m=0,\ldots,99$ 的两种计算，排除 $N<5$ 的 $(c,m)=(1,0)$ 后共 599 组。十个负例覆盖端点及阻挡证书。[另查](lifecycle/research/exchanges/literal.py#L169)两个对易但不能连续执行的动作，先执行任一个都会使另一个失效。复核 nested149 至 fast152、run154 至 readfast157。

**共同基点的单独 Lean 证明。** [脚本](lifecycle/research/exchanges/check-nested.sh)核 40 个输入，重新构建所需库、四个局部依赖和两份新文件。[第一轮](lifecycle/logs/exchanges/nestedall1)错误地期待对 Cases 的一次回放逐项打印各个依赖，包装器退出 1。[第二轮](lifecycle/logs/exchanges/nestedall2)拆成六次独立请求，含五项具名用例。最后一版改用[增强后的用例文件](lifecycle/research/exchanges/Cases.lean.in)，SHA-256 为 `4e809ee9a92ee774600abe74695bda9a0c4a3a3104ee82b9f7b48b463ecba62d`。新增八字结的全改切口否定。2026-12-20 12:37:14–13:02:17 [本版运行](lifecycle/logs/exchanges/nestedall3)用时 25 分 3.476 秒，[退出 0](lifecycle/logs/exchanges/nestedall3.exit)。四个接口、六个具名测试的传递公理各只有 propext、Classical.choice、Quot.sound。另有 15 个匿名例。每个回放目标均有独立打印及日志散列。该脚本单列，未重复计入 169。复核 nestedproof159、proofcuts160、recut162、jointreview172、transcript173。

**覆盖分布。** [十一页附记](lifecycle/research/cover/distribution.pdf)与[排版](lifecycle/logs/cover/probprint4)。[两组 C++ 和 Python 程序](lifecycle/research/cover/README.md)在[完整运行](lifecycle/logs/cover/covercheck2)中逐字节重建 14 个表，7 分 12.724 秒，[退出 0](lifecycle/logs/cover/covercheck2.exit)。普通表有 766 个键，含 58 个显式零值。标记表有 11,838 个键，无零值。检 2,577 个非整圈分量多重集、112 个铺满全圈的平移类。另取 17–43 的 14 个奇数规模，比较先通分再插值所得低阶系数并留出数值检验。独立四变量核查用 625 个精确点。正向搜索与逆项链计数得到五至十五瓣 1、4、20、135、754、2,236 个正权格。十五瓣另用无单位边的词数及其短标记总数交叉比较。[版面和数值对照](lifecycle/logs/cover/proofprint1)拒绝十种损坏。有限比较无法代替余项的证明。复核 moments134 至 spectrum148、census153、momentlogs161、coeff163 至 comparisons170。

**复查命令。** 在完整仓库根目录运行，先在 §1 的 CPU 环境指定独立临时目录。需要 Python 3.10 或更高、SymPy、Poppler、PyMuPDF、GNU coreutils、支持 128 位无符号整数的 C++17 编译器和 Lean 4.36.0 与 Lake。单独的共同基点复查不依赖 Mathlib。最后的版面对照读取归档的 covercheck2、退出码与抽取文本。紧前一步重建了与归档字节一致的表，两步凭这些表衔接。阅读纸面证明时注意两份附记用 a 统计的开区间不同。见[02 的提案 2、3](02_INNOVATION_AND_OPEN_PROBLEMS.md)。

~~~sh
set -euo pipefail
d=overnight_artifacts/lifecycle/research
python3 -I "$d/dinner/review.py"
python3 -I "$d/exchanges/literal.py" 9
python3 -I "$d/exchanges/extrema.py"
python3 -I "$d/exchanges/stacks.py"
bash "$d/exchanges/check-nested.sh"
bash "$d/cover/verify.sh" all
python3 -I "$d/verify-distribution.py"
~~~
