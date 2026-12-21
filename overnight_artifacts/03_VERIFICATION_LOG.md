# 验证记录　从输入锁定到读者复查

**MedJM 本轮记录**　先读[形式化报告](medjm-lean/REPORT.md)、[核验命令](../LEAN_CHECKS.md)及[排版结果](medjm-lean/publication/snapshot.log)。下文从 `39faee4` 开始的记录保留原有输入和结论，包含旧版三处原生求值。旧版门禁及审稿包的计时只对应当时版本。

**证据边界**　时间均为 UTC。基线为 `39faee44fa77212e5dad9484d391022c863cf753`。本轮数学与排版源为 `6cc38bd6568156194ef67b044a4f28d5a6fe7868`，含检查逻辑和审稿包的门禁输入锁在 `a25f7e0e2ce88afcdef48befe6d1dca074fd5cc1`。其后单独提交证据、研究附记和报告。原始报告清单和后续更新分开记录。论文和图表的重建不依赖稿外附记。所有 Lean、Python、C++、TeX 和 PDF 运算均在 AutoDL 的 `/root/autodl-tmp/knot-audit` 内运行，CPU 侧，无 GPU 作业。本地负责编辑、版本管理、传输和目检。见[环境与版本实测](lifecycle/logs/runtime)。历史的 [02 日志](02_VERIFICATION_LOG.md)仅对应上一轮。独立审阅索引见[复核簿](lifecycle/REVIEW_LEDGER.md)。

**前两轮与增补**　第一次运行在 `630b70d` 的 Gate 2 退出 1，子进程 Lean 返回 134。修复资源问题后第二次运行于 2026-12-20 09:03:21 开始，236 项输入清单 SHA-256 为 `8c0f05e47efefe84871d8d092b3af251beaf48601721f413e569346e8c93f2b1`。这轮对应 `b9c42c5` 的 140 模块，11:16:59 [完成](lifecycle/logs/gatev2)，[退出 0](lifecycle/logs/gatev2.exit)，用时 133 分 38.371 秒。对另 29 个模块的[独立运行](lifecycle/logs/extratest1)在 11:18:02 [退出 0](lifecycle/logs/extratest1.exit)，耗时 42 分 43.541 秒，含合并内核重放与十项对照。两轮不能合称完整新门禁。扩充后的[预检](lifecycle/logs/wpv3)记录 283 项[门禁输入](lifecycle/logs/preV3/inputs.sha256)，清单 SHA-256 为 `bbd54e95f7a188ae1628a627499f411575984fca230c1e10a3a46e2533d647be`。预检只确认输入、文献元数据及打包。下列分项成绩对应注明的独立运行。

**完整门禁已通过。** 2026-12-20 11:17:29–14:23:16，从 `60f547d3a67b350c07f23136f427c6aed993ade2` 的新克隆运行 `scripts/verify_overnight_gate.sh`，用时 **185 分 47.381 秒**，[完整原始日志](lifecycle/logs/gatev3)及[退出码 0](lifecycle/logs/gatev3.exit)。开始、封存与复查三次[输入清单](lifecycle/logs/gate3/inputs.sha256)均与预检逐字节相同。原封[39 项生成文件](lifecycle/logs/gate3/generated.sha256)的清单 SHA-256 为 `7eba51deb32e646d59237f7cc10016bb7f5ca606c29d07089f312987fa1eb744`。合计[333 项](lifecycle/logs/gate3/files.sha256)含当时的[11 份文档](lifecycle/logs/gate3/reports.sha256)，即八份报告、两份历史报告与复核簿。595 次本地链接检查和 159 个去重任务名属于当时快照。后续报告复验沿用两个原锁，另存更新的文档清单。三份原生证明的信任边界仍在。

|检查|实测结果及原始记录|
|---|---|
|Lean|[核心](lifecycle/logs/gate3/core.log)和[新核](lifecycle/logs/gate3/checker.log)分别 31 分 51.699 秒、7 分 49.156 秒。[扩展](lifecycle/logs/gate3/extensions.log)、[声明](lifecycle/logs/gate3/declarations.log)和[140 个模块重放](lifecycle/logs/gate3/combined-checker.log)后再编入另外 29 个模块。Gate 3b 连同负例及[最后一次联合重放](lifecycle/logs/gate3/extras/fresh.log)共 42 分 4.107 秒。联合目标的 [170 行](lifecycle/logs/gate3/extras/CompletePetalAudit.lean)含 `import Lean` 与 169 个项目模块。|
|有限验证|16 套 Python 和四份专项程序，四个 C++ 普查，另有三路逐词对照中的 C++。38 个[正反对照](lifecycle/logs/gate3/mutations.log)覆盖 37 种修改。另拒绝[十次扩展改动](lifecycle/logs/gate3/extra-proofs.log)、[六次记录改动](lifecycle/logs/gate3/layers.log)和[六次引文改动](lifecycle/logs/gate3/citation-tests.log)。合计 60 次拒绝。两例改前提可编译，调用与声明指纹会拒绝。四例改导入由 Python 清单先拒绝。|
|版面|[六份正式 PDF](lifecycle/logs/gate3/pdf.log)与[双语字段](lifecycle/logs/gate3/alignment.log)、[两图](lifecycle/logs/gate3/print.log)、[投递包](lifecycle/logs/gate3/packages.log)、[合卷](lifecycle/logs/gate3/merge.log)、[无障碍补件](lifecycle/logs/gate3/accessible.log)和[红线](lifecycle/logs/gate3/diff.log)均通过。[24 种试排](lifecycle/logs/gate3/budget/budget.tsv)含故意超预算的备选。正式 AMS 与[官方类样张](lifecycle/logs/gate3/budget/release.pdf)主文均为 20 页。|
|最终页面复查|[逐页比较](lifecycle/logs/delivery/v3raster1)在门禁结束后另做，用 [PyMuPDF](lifecycle/logs/delivery/compare_pages.py) 以 300 dpi 比对页面尺寸、旋转和 RGB 渲染。六篇 72 页、带标签补件 20 页、两份红线 50 页、Birkhäuser 版 20 页合计 162 页，与前一隔离目录一致。两份合卷另与本次单篇比对 70 页。这 232 次对照包含重复版面。没有要求 PDF 元数据逐字节不变。|

**公理如何计数。** [独立脚本首轮](lifecycle/logs/delivery/receipts1)错误地假设不同模块不可能打印同一个名称，在 `fromZero.eq_1` 失败。原门禁脚本及封存结果均未改。修正独立复算中的错误前提，按“模块、名称”检查唯一性，再要求所有跨模块重名都在逐项核准的九组中，[打印出的类型投影与依赖](lifecycle/logs/delivery/receipts2)逐组相同。原审计器在联合环境按名称调用 `collectAxioms`。这一比对没有逐个比较重名副本的证明体。见[脚本](lifecycle/read_receipts.py)与[逐项复算](lifecycle/logs/delivery/receipts3a#L11)。有 167 个模块打印 THM，另两个模块为 `HardPetal` 和 `HardPetal.Main`。这九个 `eq_1` 中六个出现两次，两个三次，一个四次，合并少 13 条。仅 `PetalProjection.planar.eq_1` 同时依赖三项标准公理且出现两次。其余八组不依赖公理。故 169 模块按记录计 propext、Classical.choice、Quot.sound 为 13,861、4,442、12,568，按名称计为 13,860、4,441、12,567。三项原生涉及的 21 个定理名与 28 对依赖均未变化。按类别的 4,456 条声明投影为 TYPE 2,102、BODY 1,405、PRIVATE 660、CTOR 229、IND 60。合并同名后只有 TYPE 减至 2,089。无公理记录从 667 条合并为 655 个名称。见[原生转移表](lifecycle/logs/gate3/decls/native.tsv)、[主体公理](lifecycle/logs/gate3/decls/axioms.log)与[新增公理记录](lifecycle/logs/gate3/extras/axioms.log)。本节数字由 gate209、duplicates210 分别复核。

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

**原生求值的逐项传播**　下表按“定理依赖某一个原生公理”计，同一定理可依赖多项原生公理，故各行会重叠。140 模块中的 13,988 条按模块计，含辅助记录，按名称合并有 13,975 个记名项。不可当作论文的定理数量。类型 1,899、定义体 1,344、私有 632、构造器 211、归纳类型 54。基线声明表 SHA-256 `2dcb3fbdc7cb44b57ca5f86b574634af35c68393664c9a28e9cd275d4aa42b30`，扩充后为 `f97fa5e609a5ca14c1861ec2a1a2e9b26e200f537ab4fc111b4ee53a5f77d858`。

|入口及基线行|原来依赖的定理项数|本轮|改变|
|---|---:|---:|---|
|FigureEightLayers 115，verified|18|17|减少同一条 fourth_reaches_new_rep 依赖|
|同文件 159，third_checked|8|7|同上|
|同文件 176，fourth_checked|5|4|同上|
|Proofs 364，counts5|1|0|内核规约|
|Proofs 365，counts7and9|1|0|内核规约|
|RigidCounts 63，rigidSmall|1|0|由分桶计数接回刚性|
|有序依赖对 / 定理并集|34 / 25|28 / 21|三个入口已消除|

[第一次尝试](lifecycle/logs/try-kernel-small)展开排列库遇不透明定义。[整次九瓣](lifecycle/logs/try-perm-kernel)在试验内存限额下抛出 bad_alloc。[单桶](lifecycle/logs/bucket2)及[一百二十桶](lifecycle/logs/kernel9a)分开规约成功。对层计算，[零层](lifecycle/logs/try-kernel-layer0)、[一层](lifecycle/logs/try-kernel-layer1)探针停在 HashSet.size，[第一份复合证书](lifecycle/logs/try-kernel-layer2)停在 contains。后两份未证明无法改造。`leanchecker --fresh` 接受公理声明，不能据此消去 native 信任。140 模块中按模块记录的标准公理 propext、Classical.choice、Quot.sound 传递依赖数分别为 13,338、4,238、12,095。源和传递依赖检查均未发现新增手写公理、sorry、admit、sorryAx、ofReduceBool 或 trustCompiler。无效探针的错误输出与正式库分开。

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

[完整串行复跑](lifecycle/logs/replaylayers1)用时 9 分 42.687 秒，[退出码为 0](lifecycle/logs/replaylayers1.exit)。源码、原脚本及 FigureEightLayers.olean 的散列在前后比对。一条命令为 `bash overnight_artifacts/lifecycle/research/layers/run.sh`，在设定 TMPDIR 并完成核心构建后执行。脚本检查已有 olean 的存在与本次运行内的稳定性。[正式门禁内重算](lifecycle/logs/gate3/layers.log)用时 9 分 46.838 秒，图层导出和独立复跑使用的 FigureEightLayers.olean 的 SHA-256 均为 `6e752f22df2573eaa74d19ea1944e4397cb5a926d574ecd4f01cf499e390d0c5`。三份序列和前次复跑的排序结果也相同。

## 8　补入的 29 个证明模块

**切口与量词。** 140 个模块外加[固定切口的 11 个](lifecycle/research/fixedcut/README.md)和[概率的 18 个](lifecycle/research/finite/README.md)，共 169。`Opening` 限定顺序而 `Counts` 记录三种步数。对任意合法内词与奇数 $M\ge9$，`ordinary_path` 给上界脚本。另取奇数 $N\ge\operatorname{length}(p)+8$ 并假设 `Safe p`，`theorem14_fixed` 才把同一个起点的峰下界、普通脚本、首三步合并、刚性条件和精确代价写在一个存在量词下。内词的结型极小性需外证。[主定理调用](lifecycle/checks/extra_contracts.lean.in)只带稿件所需的组合前提。另一调用把 $A\setminus R$ 换成 $A\cap B$。奇数 $N=2m+5$ 只需 $m\ge2$。除了文中三个有限界，中间还得 $61/(28N)$。切换法中确定的翻段只在正向扇区上均匀，反向靠反序给计数同分布。不能将两者误合成原词均匀分布。

**清单和反例。** [独立清单](lifecycle/logs/extraDigest2)增加含辅助定理 546 项，投影记录 316 条，合计 14,534 条按模块输出的定理记录、4,456 条声明投影记录。按名称合并各为 14,521 和 4,443。投影记录类型等信息，源文件清单另核证明文本。新增投影 SHA-256 为 `3825be7eb57ae7f5aeb2798816234d938e44c858cb470eaa23554cf4bc88fecf`。新增项里 propext、Classical.choice、Quot.sound 的传递依赖各 523、204、473 项，未增加原生依赖。见[公理原文](lifecycle/logs/extraDigestOut2/axioms.log)。[最初未锁定清单](lifecycle/logs/extraDigest1)和[突变锚点不唯一](lifecycle/logs/mutextra1)均使检查非零。定位第二个边界后，[十项拒绝](lifecycle/logs/mutextra3)连同前后正对照通过。两项人为加前提 `Rigid p`、$m\ne2$ 仍能编译，且公理不变。调用和类型比对都拒绝。另四项破坏交换数、常数、剥离界及区间，四项删除、替换、重复、乱序导入。[故障输出](lifecycle/logs/mutextraOut3/rejection.log)中故意失败后 Lean 产生的恢复占位不能用于说明正式依赖。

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

## 10　稿外的固定规模首删距离

[附记](lifecycle/research/descent/distance.pdf)及[使用范围](lifecycle/research/descent/README.md)。禁止插入时，J 为第一次删除前的最少交换数。附记有自己的两条复核线，不计入稿件 169 模块和主门禁。第 02 号报告列三阶系数与余项理由。第 04 号报告列图版及字位。复核 thirdmark174 至 negative204，见[复核簿](lifecycle/REVIEW_LEDGER.md)。

**纸面与有限证据。** [局部验证](lifecycle/logs/descent/jcheck3)比较间隙算法与填槽算法的 774 个整数，另用有理数界包住 5 处单标记递推的缩放余项。早轮见 [R82](REJECTED_PROPOSALS.md)。[长词](lifecycle/logs/descent/jlong2)核参数、次序与实际路径，[另一组参数](lifecycle/logs/descent/jshort3)说明不能任意延长外段。[正反两种穷举](lifecycle/logs/descent/jlength2)分别以读序的高度差和高度序的读位差压缩，恢复权重后比对。首轮先找最大值。[第二轮程序](lifecycle/research/descent/distance.py#L23)用该值断言没有更远者，控制保留哪些起点，不截断搜索。原有 3,150 个正权格的标准输出逐字节一致，新增的[38 格](lifecycle/logs/descent/distance2/distance.tsv)含 10 个无限距离格。小规模另用全排列至九瓣。

**定点复算。** [独立逐切口搜索](lifecycle/logs/descent/jmax1)对[每一列出的起点](lifecycle/logs/descent/distance2/words.tsv)另跑广度优先，不利用轨道压缩。每个规模保留[一份完整路径](lifecycle/logs/descent/distance2/maximal.json)。[两种最短词路计数](lifecycle/logs/descent/jways2)按固定标号去重，包括 15 瓣的 180 个最大起点。另独立复原 [Vernitski 第 11 页](https://arxiv.org/pdf/2610.01596#page=11)中 β 的中间词，见[程序](lifecycle/research/descent/vernitski.py)及[按主稿下标给出的旧日志](lifecycle/logs/descent/vbeta1)。[重放](lifecycle/logs/descent/vbeta2)补注补件的高度参数。中间词从 0 计的第 8 号位置高度为 5，故同一步在[主稿](../paper/main.tex#L223)的第一参数为 8，在[补件](../paper/supplement.tex#L55)为 5。复核簿中一处初始词与中间词的混用已纠正。该文献复算单列。

**证书究竟证明什么。** [内核接口](lifecycle/research/descent/DistanceKernel.lean)从 `ReachableBounded` 抽取首删前缀。高度轮转、双反向和读切口免费，交换一步。`route` 逐步核准参数及末端。`screen` 在已列的状态集上检查免费闭包、每个读切口的删除和所有交换后继，距目标下界只余一步时仍须前两项。上界和下界合取。132 组明细以 [cases.tsv](lifecycle/research/descent/cases.tsv) 及[源码摘要](lifecycle/research/descent/cases.sha256)给出，编号按固定程序再生。Lean 查组内长度、非空、无重、以零起读、花瓣词合法性及逐词最短距离。Python 从源码字面量反读起点逐条比较，另查跨组覆盖。Lean 没有证明这些起点穷尽所有最远者、词路数或三阶概率。

**测试沿革。** [试编](lifecycle/logs/descent/jproof1)遇线程创建失败，改用单核、同步 elaboration 和 16,384 KiB 线程栈。先做[抽查](lifecycle/logs/descent/jproof3)。[首轮构建](lifecycle/logs/descent/jall1)8 分 46.555 秒、[首轮证书](lifecycle/logs/descent/jformal1)26 分 26.230 秒，分别[退出 0](lifecycle/logs/descent/jall1.exit)和[退出 0](lifecycle/logs/descent/jformal1.exit)，对应[早期清单](lifecycle/logs/descent/first/)、16 个图文变异与 14 个 Lean 边界例。[五项单条件预试](lifecycle/logs/descent/jmuts1)初次漏复制源文件，补齐后[五项均命中](lifecycle/logs/descent/jmuts2)。[最新快速核对](lifecycle/logs/descent/jqfinal)耗时 53.623 秒，[退出 0](lifecycle/logs/descent/jqfinal.exit)，包括 20 项图文变异、六项绘图变异和一次保持字母数的换标。

**第二轮整体验证。** [第二轮原记录](lifecycle/logs/descent/jall2)在 14:06:45–14:41:55 执行，用时 35 分 10.261 秒，[退出 0](lifecycle/logs/descent/jall2.exit)。含 132 组 2,706 个标号起点、18 项边界和五项反读变异。对应[该轮两份清单和四个旧文件](lifecycle/logs/descent/second/)。在这之后，`DistanceKernel.lean` 移动、补充注释，两个 shell 入口将可写临时目录转成绝对路径，`long.py` 增加同规模 55 的两对参数作对照。故把第二轮与终轮分开。

## 11　中文晨报与离线抽检

[单页晨报](MORNING_REPORT.pdf)是作者内部用纸，排在正式六份 PDF 与主门禁之外。按 reader212、precision215 意见区分表 S1 与补件第 4 页的无编号数组，明确位置 8 的基点高度 5，解释离开对称轨道须先插入。见[抽检表](MORNING_REPORT.md)和[修订样记录](lifecycle/logs/delivery/brdo2)。[第三版](lifecycle/logs/delivery/brdo3)后据 finite219 补全倍增族的十二个有限例。[最终编译](lifecycle/logs/delivery/brdo4)及[末轮日志](lifecycle/logs/delivery/brief/morning.log)对应[可编辑源](lifecycle/brief/morning.tex)。A4 一页，18 个字体均已嵌入，三套 Fandol 补入 Adobe 映射后页面流、链接与 180 dpi 像素不变。四个页脚链接区域彼此分离。Poppler、PyMuPDF、pdfminer.six 和 pypdf 各通过指定的中英数字抽查，NFKC 去空白后各 1,384 个字符。这项检查没有断言四路阅读顺序相同。已目检[180 dpi 定稿](lifecycle/brief/morning.png)。PDF 的 SHA-256 为 `11c45a8e48f2168cfec6b7d01fa2d528474493b31aa47a6471ef43f0ff656292`。用 [qa.py](lifecycle/brief/qa.py) 可以只查现件，或从仓库根目录用 [build.sh](lifecycle/brief/build.sh) 在树外新建一个输出目录重排。压缩包和两份正式主稿均不含这张纸。

## 12　异时重取书目与文件交付检查

**登记快照。** [17 条原始记录摘要](lifecycle/checks/registry.json)由 12 条 Crossref、5 条 DataCite 组成。[书目](../paper/references.bib)共 18 条，另有一条未用 DOI 核准，直接核对 [PP2018 文集](https://2018.permutationpatterns.com/docs/pp2018-program.pdf#page=76)。2026-12-20 14:53–14:54 由 AutoDL 以[原脚本](lifecycle/checks/registry.py)重取全部 17 份。先对早期下载逐条重算，所有旧响应摘要和字段符合快照。再在空目录下载，逐个比对 DOI、作者、标题、年份及相应刊期、页码或登记信息。[两次摘要和字段检查](lifecycle/logs/delivery/freshregistry1)显示各条采用的字段都一致。只有 [Hass 与 Lagarias 的 Crossref 记录](https://api.crossref.org/works/10.1090/S0894-0347-01-00358-7)的原始字节发生变化，逐项[差异](lifecycle/logs/delivery/freshregistry2)局限于索引更新与动态引用计数。未据此评估影响力。下载命令与比较程序留在[运行记录](lifecycle/logs/delivery/queries/)，其中两个下载目录均在计算实例内。没有将完整 API 响应收入分支。新查询可在仓库根目录执行 `python3 -I overnight_artifacts/lifecycle/checks/registry.py --download "$(mktemp -d)"`。它会检查所用字段，不要求未来记录保持原字节。外部定理范围仍须核原文，见[文献定位](02_INNOVATION_AND_OPEN_PROBLEMS.md)。

**原件与终稿。** [门禁快照](lifecycle/logs/gate3/files.sha256)中 283 项输入、39 项生成件和 11 份文档分组记录。17 项生成件由 Git 在原位置跟踪，22 份原 TeX 辅助文件另存[专用目录](lifecycle/logs/gate3/tex-outputs/)，分别为英文稿件 6、中文稿件 8、红线 6、信件及标题页 2。原始文档对应 `60f547d`，原门禁归档树固定于 `38fd7bb`。后续报告和附记单列。`paper/verification.log` 与 `lean/HardPetalProofs/verification.log` 是旧环境记录，另有两份上一轮的报告，均不能当成本轮重建。两份旧日志按原规则不属于 283 项输入，随整树记录核对。

**离线复核。** 在完整历史的干净 Linux 交付签出中，从根目录按 §1 设置好私有树外 `TMPDIR`、CPU 配额及空的 `CUDA_VISIBLE_DEVICES` 后执行。不要在刚重编写过 PDF 或重签声明的仓库中执行。完整性检查只验证给定版本，可先用另存的提交号与总清单 SHA-256 做对照。

```sh
d=overnight_artifacts/lifecycle
python3 -I "$d/verify_delivery.py"
python3 -I "$d/read_receipts.py"
python3 -I "$d/read_links.py"
python3 -I "$d/brief/qa.py" overnight_artifacts/MORNING_REPORT.pdf
```

[交付核查](lifecycle/verify_delivery.py)先验证整树，再在临时的本地独立克隆中复原 22 项，按旧脚本的 `finish` 验清单和文档，不重制生成件清单。整树清单按路径字符串排序、排除清单自身。原门禁按 `Path` 分量排序，保留两种原顺序。程序比对第一次交付文档清单及整树清单所在提交，以识别同时退回旧文件和旧摘要的误操作。后续正式改稿应保存原交付提交，另建新版本证据。相同文件名、干净状态或一次重算散列各自都不充分。所有证据与检查程序同库，不提供对蓄意改写完整历史和检查程序的身份认证。

**交付副本的反向试验。** [第一轮](lifecycle/logs/delivery/proofpost1)在 `75da0a0` 的临时副本中加入试验用清单，临时提交号只用于识别试验，未合入交付分支。16 次 Git 试验中 15 次在修改后重算整树清单，原报告连同整套校验值回退、错用分日志、换掉 ZIP、重制输入或输出清单、缺执行位等均被拒绝。另有十次证明日志试验和前后正对照。随后的[补强复算](lifecycle/logs/delivery/receipts3b)按模块和整行 THM 记录作逐字节排序摘要，避免新名称保持总数时漏检。`bash` 下的独立算法如下，对两个目录分别运行。

```sh
for part in decls extras; do
    awk '/^MODULE / {m=substr($0,8)} /^THM / {print m "\t" $0}' \
        "$d/logs/gate3/$part/axioms.log" | LC_ALL=C sort | sha256sum
done
```

**加固后的复验。** [第二轮](lifecycle/logs/delivery/proofpost2)以 `e9eedc0` 为来源，复制到新的临时目录。分别用 `GIT_DIR`、`GIT_WORK_TREE`、`GIT_INDEX_FILE` 及 `GIT_COMMON_DIR` 给出不应当创建的位置。正对照前后都通过，源索引及 HEAD 字节未变。16 个 Git 副本对照加 11 个证明日志对照分别命中。后者包括同目录别名和十个内容变异，新加一项只改普通定理名，维持所有统计数量。两次试运行的[外层命令](lifecycle/logs/delivery/trials/)依赖当时的临时目录和提交，复测只需 `python3 -I "$d/test_delivery.py"`，每项 Git 变异在新的临时副本里形成一个分离头提交，测试结束后删除该副本。以上次数均另计于主门禁的 60 次拒绝。

[离线路径和公理重读](lifecycle/logs/delivery/postread1)也取自 `e9eedc0`，当时 20 份 Markdown 含 1,027 处本地引用、91 个行号和 15 个页码落点。报告更新后数量相应改变。[路径程序](lifecycle/read_links.py)核验行存在且非空、本地 PDF 页数范围、表格列数和反证表的复核 ID。它不会读取外部网页内容，也不能保证具体行或网页证明了对应主张。复核簿内出现的名字按任务路径计，含中断前已回传结果的委托。47 和 48 的工作另由 217 和 218 补核。
