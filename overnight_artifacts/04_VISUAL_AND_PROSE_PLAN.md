# 版面、图表与学术叙事

## 编辑决定

主稿保留两图一表，新增的计数比较用补件表 S4。把五个结果的关系放进摘要、定理间的过渡和§5 末的条件覆盖比例。试排的结果表以及 A、B、C 三张图均留作内部复核或报告幻灯素材。选择依据是读者能否借图复查证明中一个容易出错的操作，以及增加一幅图对第 20 页的实际影响。

- [英文合稿](lifecycle/visual/en-combined.pdf) · [中文合稿](lifecycle/visual/zh-combined.pdf) · [英文主稿差异](diff/diff_main.pdf) · [英文补件差异](diff/diff_supplement.pdf)。
- [真尺寸矢量稿](lifecycle/visual/art/pictures.pdf)及[可编辑源](lifecycle/visual/art/pictures.tex)取自正文 TikZ。[原版图版](lifecycle/visual/plates0/)及[修订图版](lifecycle/visual/plates1/)保留两种语言。另见[非浮动公式数组](lifecycle/visual/arrays/)。
- 实读主稿与补件的灰度整图、黑白线型、局部放大和单图 TIFF。评分是编辑判断。独立复核 visual04、print24、options25、charts30、plates79 的证据见[复核记录](lifecycle/REVIEW_LEDGER.md)。最后一次盲读给现稿 95/100。未做纸张打样、实际色觉障碍读者测试或屏幕阅读器全程试听。

## 两幅图如何读

|对象|信息与方向|灰度与线型|字号与净空|图注或可独立使用性|总评|
|---|---|---|---|---|---|
|[图 1 英](lifecycle/visual/plates1/en-fig1.png) 第 5 页、[中](lifecycle/visual/plates1/zh-fig1.png) 第 4 页|两圈都从 0 顺时针，3 是基点高度，从零编号的位置 9。右圈显示高度块|轮廓 55% 黑、0.45 pt，已配边 50%、1.45 pt，指定边纯黑 2.1 pt。区间以 20% 黑宽带标识|a、b、c 都在顶点外，10 不穿圆，中心箭头与参数分开|旧词、插入位置、强制配对和回退均可由图注恢复|96/100|
|[图 2 英](lifecycle/visual/plates1/en-fig2.png) 第 9 页、[中](lifecycle/visual/plates1/zh-fig2.png) 第 7 页|实线自零行，虚线自第一行。实线穿越顺序 O U O U O 和 U O U，另弧逐处相反|原列 45% 黑点线，第二弧 70% 黑。两弧的上穿短段均先用 4.4 pt 白线断开下穿，箭头实绘|下标、上撇号和点线有净空。小图 (c) 的端点与标签分离|已注明行距为示意、圆整略去。xᵢ 只标最后三处或两处。截面固定两个点及尾段|95/100|
|[Fig1.tif](../submission/Fig1.tif) 与[像素预览](lifecycle/visual/plates1/Fig1-tiff.png)|顺序与双圆一致|8 位灰度，600 dpi，无压缩|2345 × 1106，约 99.3 × 46.8 mm|单独文件无正文图注，交稿须保留图注和替代文字|96/100|
|[Fig2.tif](../submission/Fig2.tif) 与[像素预览](lifecycle/visual/plates1/Fig2-tiff.png)|两支上下关系和截面一致|同规格，浅灰填充消失时虚实边仍给出盘|2567 × 1958，约 108.7 × 82.9 mm|应使用三联图整体；单独 (c) 须补 (x,z) 轴、虚实替换和固定尾段说明|95/100|

**对比 39faee4**　未发现原稿有足以颠倒结型的图示错误。重点修整图 2(a) 下部遮罩边的孤立灰点，调整两弧图的虚线节距为 3.8 pt 实、1.66 pt 空，(a) 相位 2 pt，(b) 为 0.55 pt，(c) 独立使用 densely dashed。微移 (b) 的 $x_1$。原列是点线，故 (a) 中穿过实线的竖向灰线不能计作另一次交叉。截面盘为 8% 黑，等效信息由边界及实点承载。检查 [1,200 dpi 双圆](lifecycle/visual/plates1/en-fig1-detail.png)、[返回弧](lifecycle/visual/plates1/en-fig2-detail.png)、[2,400 dpi 局部 a](lifecycle/visual/plates1/en-fig2-a.png)及[局部 b](lifecycle/visual/plates1/en-fig2-b.png)。这些是局部取样，判断裁边用整幅 PNG。未见文字压线、标签越界或上下穿越被遮罩反置。

图 1 不再增加高度圈内弦。中心已有方向箭头与 $m,w$。叠弦会使读者把配对线与交换操作混同。用位于左圈的两条黑边和偶弧上的一条灰边说明引理 2.1 足够。原词在位置 7、高度 3 时已有配对 (7,0)、(2,4)、(1,5)、(8,6)，可取 (m,w)=(1,4)。图 2 的纵向拉开仅改善识读，交点以 S3 的公式和 L₉ 有理数表为准。L₇ 由通式给出 (2,2)、(4,3)、(8,21/4)，与图件脚本相符。建议在讲座中用图 2(c) 演示从折回弧过盘到右边的操作，再读 S3 的两种圆整。

## 表格逐项验收

|表及两种印样|页码 EN/ZH|评分|审查与取舍|
|---|---|---:|---|
|1 [英](lifecycle/visual/plates1/en-tab1.png) / [中](lifecycle/visual/plates1/zh-tab1.png)|13/10|91|8 行分成 5+3，第三列居中，长公式最宽。列间边距从 4 减到 3.5 pt，修正 Birkhäuser 溢出。题注引用引理 4.1；第五行只用于 k≥4，k=3 会得负偏移。若脱离正文使用，必须另给范围。|
|S1 [英](lifecycle/visual/plates1/en-tabS1.png) / [中](lifecycle/visual/plates1/zh-tabS1.png)|3/3|97|代表词左齐，大小和去向居中。刻意按 26、22、9 分段保留 A,C,D / B,F,G / E 的顺序。末两列为全轨道上的并，单个代表不必有列出的每个出口。|
|S2 [英](lifecycle/visual/plates1/en-tabS2.png) / [中](lifecycle/visual/plates1/zh-tabS2.png)|6/5|96|20 行。$2k-1$ 同下标的两行分属 $k=3$、$k\ge4$。空格表示没有额外限制，空下标区间不生成边，闭合边另列。|
|S3 [英](lifecycle/visual/plates1/en-tabS3.png) / [中](lifecycle/visual/plates1/zh-tabS3.png)|7/6|95|16 行。倒数第二行的模运算不侵入末两列。取 $i=k-4$ 已含闭边，另加一行会重复。|
|S4 [英](lifecycle/visual/plates1/en-tabS4.png) / [中](lifecycle/visual/plates1/zh-tabS4.png)|19/15|97|整列右齐，千分位统一。分母为 $(N-1)!$，事件有包含及差集关系，不可将五列按互斥类别相加。可检验 A 恰为 R 与 A∩B 的不交并。用整数便于重算，避免小数掩盖零值。0bee5a7 同号表曾并列 7、9 的精确结果与抽样，39faee4 已删旧表。本次全部用精确值。|

全部七个对象在各自印样中都未跨页折断。四份文稿共 16 个非浮动数组另作边界和字形位置核对。保留表 1 是为逐行检查阻塞边。S1–S3 已置于补件，删掉会失去逐项反证索引。S4 仅占五行数据，取代双对数图更便于读出小规模的异常。

## 候选图与实测预算

完整图源和公开前审查用文件都在 [options](lifecycle/visual/options/)。

|候选|材料|编码、证据和使用场合|
|---|---|---|
|A 机制与首降|[源](lifecycle/visual/options/A.tex) · [矢量稿](lifecycle/visual/options/A.pdf) · [PNG](lifecycle/visual/options/A.png) · [TIFF](lifecycle/visual/options/A.tif)|左边 S 是刚性轨道，U 是单插入层的二面体闭包。右边实线相对瓣数 0,2,4,4,4,2,0,−2，虚线 0,2,2,0,−2。前两点相等只指高度。最适合口头报告的第一张图。|
|B 概率|[源](lifecycle/visual/options/B.tex) · [数据](lifecycle/visual/options/points.csv) · [矢量稿](lifecycle/visual/options/B.pdf) · [PNG](lifecycle/visual/options/B.png) · [TIFF](lifecycle/visual/options/B.tif)|两横轴对数，左纵轴线性截断，右纵轴对数。左 A 到 101 由容斥，R 只画实算的五点。右图只有 9、11、13 三个正值，5、7 的零不进对数轴。9 时为 1/70，旧界 33/35 新界 99/280，分别是实值的 66 和 24.75 倍。点线是首项，不能当上下界。|
|C 分层与阻塞|[源](lifecycle/visual/options/C.tex) · [矢量稿](lifecycle/visual/options/C.pdf) · [PNG](lifecycle/visual/options/C.png) · [TIFF](lifecycle/visual/options/C.tif)|上半从 f 出发，箭头只从不长于 11 的词插一次并取非增闭包，层可重叠。下半改为 Ω₁₃ 的位置 3–10，E₅ 和 E₇ 都跨过 {5,6}。不能把两半读作同一条路径。|

**模板**　取自 [Birkhäuser 官方 ZIP](https://media.springer.com/full/springer-instructions-for-authors-assets/zip/814998_birkjour.zip)。保持类文件不变，只把文稿类调用改为 `birkjour`，将带年份的 `subjclass` 改为该类的语法，并保留 MSC 2000 的标题。每个变体隔离编译，B 图按其预定缩放，基线用该提交自己的文献库。见[预算脚本](lifecycle/checks/budget.py)及[测量表](lifecycle/logs/draft42/budget/budget.tsv)。数值是 TeX Live 2026 的实测页数。出版社最终重排、人工增补和系统返稿都可能变化。

|变体|amsart|birkjour|相对新版 Birkhäuser 页差|取舍|
|---|---:|---:|---:|---|
|39faee4|19|19|−1|Birkhäuser 有 2.80319 pt 超宽及 badness 1776 的竖直松散|
|本分支|20|20|0|两种样张警告均为零|
|加 A|20|21|+1|AMS 第 3 页，Birkhäuser 第 4 页，后者超预算|
|加 B|21|21|+1|第 17 页，AMS 有一处竖直松散|
|加 C|21|21|+1|第 14 页，两种样张各有一处竖直松散|
|全篇结果表|20|21|+1|Birkhäuser 另有松散|
|补精确奇段数引理|20|21|+1|AMS 有一处竖直松散。闭式见报告 02|
|两图各加一句短披露的模拟|20|20|0|仅估字数，未写入作者声明|
|同时加 A、B、C|21|22|+2|两版合排次序均为 A、C、B|
|移出较大步长小节|19|19|−1|直接节省一页，篇幅需要时首选|
|缩写区间交换精化|20|20|0|Birkhäuser 末页文字下缘由 604.81 上移至 535.22 bp，保留原解释|
|把完整交换估计提回正文|21|21|+1|保留在 S4|

第 20 页不是一整页储备。增加一句披露能放下，并不能保证两段修订能放下。若编辑要求补件独立可选，优先在正文补写固定块的有限验证接口，考虑缩短重复的闭辫子识别，把 §3.3 在 $s=2$ 的两种代入作为主证明（正支 m=k，负支 m=k+1）。这种替换尚未试排，与预算中删去较大步长小节为两种备选。向编辑说明 S3 的独立验证作用。现稿保留 §3.2，便于直接读图 2 并对照形式化的几何部分。即使缩短该节，S1、S2、S4 的证明依赖也须逐一处理。

## 可直接再生的图源

下列命令只在隔离计算目录内运行，先按报告 03 设环境并在根目录完成双语编译，保留 PDF、aux 与 bbl。已提交的两幅正文图源在 `paper/main.tex` 306–338、558–612，精确路径见[源文件](../paper/main.tex)。A、B、C 的样式、坐标、图例及标记全部可编辑。B 另由 `avoid.tikz`、`loss.tikz`、`ticks.tikz` 驱动。用新目录输出，避免覆盖候选版本。

```sh
d=overnight_artifacts/lifecycle
out=$(mktemp -d "${TMPDIR:-/tmp}/review-art.XXXXXXXX")
python3 -I "$d/checks/print_art.py" "$out/print"
python3 -I "$d/checks/plates.py" "$out/plates"
python3 -I "$d/checks/arrays.py" "$out/arrays"
python3 -I "$d/checks/options.py" "$out/options"
python3 -I "$d/checks/budget.py" "$BIRKJOUR_CLS" "$out/options" "$out/layout"
```

[正式导出脚本](lifecycle/checks/print_art.py)抽取两个 TikZ 环境，留 3 pt 边。独立灰度图与 TIFF 逐像素比较。候选由[图版脚本](lifecycle/checks/options.py)逐页核嵌入字体、无位图底图、300 dpi PNG 和 600 dpi 灰度无压缩 TIFF。门禁核验正文 TIFF 和已归档候选的排页。图版、数组和候选单独运行，见[现稿图表与数组记录](lifecycle/logs/render41)。B 依赖 frequency 的参考表和 census 重算，cover 独立处理覆盖数。A、C 的路径、文字和坐标仍需人工对照。实际导出核心可直接复用。

```sh
pdftoppm -gray -png -r 300 -singlefile "$out/options/A.pdf" "$out/preview-A"
pdftoppm -gray -tiff -tiffcompression none -r 600 -singlefile "$out/options/A.pdf" "$out/print-A"
pdffonts "$out/options/A.pdf"
for i in 1 2; do
  pdftoppm -f "$i" -l "$i" -singlefile -r 600 -gray -tiff -tiffcompression none "$out/print/pictures.pdf" "$out/Fig$i"
done
```

## 学术文风与中英对照

|位置|39faee4 的写法或重心|本轮定稿及理由|
|---|---|---|
|摘要起句|“We give a criterion ensuring that every simplification path …”|“Every knot has petal diagrams that must grow before they can be shortened.” 先给量词与反常现象，再给两个阈值与指定终点。|
|引言第一段|一般网格与单一平凡结对照，随后提出研究范围|保留 Dynnikov 的对象，接 Hsueh–Kegel 扩充，再引 Vernitski 的明确问题并回答。避免把普通网格动作当作花瓣允许动作。|
|1.1 之后|下界接倍增词|插入再退回和独立于插入枚举的弦检验直接解释强界。1.2 的“attained by”限定达到峰，避免“shortest”。|
|§2 的两个八字结例|图示与具体搜索|先给奇段数让读者手算下界，层数与轨道表交 S1。保留基点高度 8 的表述，避免误读为下标 8。|
|§3 与 S3|同一构造兼有 PL 与圆整两种语言|正文给几何动作与符号，S3 给矩形相对交集、圆整、球面和逐股高度匹配，区分空间弦替换与平面圆整。|
|§4|以平凡结谱结束|依次说保留一股、把角色对调以及用覆盖数精化。正文留下为何跨界不能交换；S1 放路径，S2 放 36 行和式。|
|§5|“Rigidity of a random word”|“The cost of a first decrease in the Petaluma model”。以 C、R、D、A 的包含链进入，以 $h=1$ 的条件比例回到给定目标的替换。把首降与最小图差距留作结尾问题。|
|中文|“本文给出一个判据，确保……”|“每个纽结都有必须先增加瓣数才能化短的花瓣图。” 首次下降、峰值、超额、指定目标、轨道、闭包分别用词。中译先陈述同时实现的范围，再补较早的二瓣范围，两者的量词与英文一致。|
|说明文件|先介绍原结果再列文件与重演步骤|[README](../README.md)先给结果及开放问题，再列证据和重演。手稿去掉运行过程，保留信任界限。投稿信以同一目标两种代价为中心。|

图 1 还可在演示时补一句“粗灰边显示其余配对”。表 1 脱离正文展示时给每行添加取值域。正文当前串联阅读已经有图例语境和范围引用，故未再加一列。文风判断基于术语准确性、逻辑接续及信息量，不以语言风格推测作者身份。

## 终稿说明的最后一次排页

重新看[英文 19](lifecycle/visual/paper42/en19.png)及[20](lifecycle/visual/paper42/en20.png)、[中文 15](lifecycle/visual/paper42/zh15.png)、Birkhäuser [19](lifecycle/visual/paper42/birk19.png)及[20](lifecycle/visual/paper42/birk20.png)、[标题页](lifecycle/visual/paper42/title.png)和[信](lifecycle/visual/paper42/cover.png)。旧说法只涵盖准许高度轮转的 1.4 路径及较弱的 5.1 数值界。现在明确写 *For Theorem 1.4 this includes a path with a fixed height cut.* 另将三个有限界与渐近部分分开。正文数据说明及标题页的对应段落变化。作者贡献和 AI 使用事实仍按原文，待作者核准。

两种英文排法在第 19 页放下全部声明。AMS 版文献 2、Birkhäuser 版文献 1 跨页，能从上下两页连读。较长的仓库地址在用户名或域名内折行，印刷抄录须连读，电子稿另核 URI。中文地址、作者名、图表定位和公式均以提交时的双语跳转检查为准。合卷每种 39 枚书签、109 个内部跳转。另见[截图与源 PDF 散列](lifecycle/logs/pages42)和[双语检查](lifecycle/logs/draft42/align.log)。独立审阅 pages133。

## 另供作者阅读的图版

[五页](lifecycle/research/dinner/finite-note.pdf)、[七页](lifecycle/research/exchanges/isolation.pdf)和[十一页](lifecycle/research/cover/distribution.pdf)三份推导均在分支内单列，不进入期刊样张和补件。分布附记另存 300 dpi 灰度截图。按[第 1 页条件列](lifecycle/visual/notes/cover-table-01.png)、[第 2 页事件表](lifecycle/visual/notes/cover-table-02.png)、[第 6 页形状计数表](lifecycle/visual/notes/cover-table-06.png)、[第 8 页内部配对](lifecycle/visual/notes/cover-table-08.png)、[第 11 页计数](lifecycle/visual/notes/cover-table-11.png)依次核对。第 6–7 页分子、分母需按图像与 TeX 横向对应，不能按抽取文本的先后顺序直接读。第 11 页各行保留整数计数，末列统计在 A 中仅计 V、L 会低估覆盖数的词。同页下方把可交换的十五瓣无单位边词分为一次交换后能降、需多次交换后才能降、无法在原峰值内降三类。[定位与散列](lifecycle/logs/cover/pplates2)及[源文、抽取和计数核对](lifecycle/logs/cover/proofprint1)互补。复核 plates169、comparisons170。

**首删距离的独立图版。** [十五页附记](lifecycle/research/descent/distance.pdf)同样单列。用 A–E 依次表示高度 10–14。第 14 页显示一种七步走法。第 15 页另取一词，画出全部 15 个停止搜索前遇到的状态，含首次可删的唯一终点。横向实线推进，虚线三边使局部路线多走两步。实心起点、双圈终点和直接边标使黑白阅读无需配色。独立查看[完整矢量图](lifecycle/research/descent/routes.pdf)、[300 dpi](lifecycle/visual/descent/routes.png)、[1200 dpi 字标细部](lifecycle/visual/descent/labels.png)及[600 dpi 未压缩单通道 TIFF](lifecycle/research/descent/routes.tif)。前版短虚线贴标留下零碎灰点，已调相。图中 18 条边由所有基点和高度切口反推，首删终点不再展开。[原图](lifecycle/research/descent/routes.tikz)嵌入 PDF 的绘图指令与单图一致。屏幕灰度目检可分辨虚实、边标和小数字，未做实体打样。

[首页系数](lifecycle/visual/descent/distance-01.png)将共同因子移至表上。[第 6 页](lifecycle/visual/descent/distance-06.png)需成对读上下两行。[第 8 页](lifecycle/visual/descent/distance-08.png)保留间距与间隙奇偶细分。[第 10](lifecycle/visual/descent/distance-10.png)及[第 11 页](lifecycle/visual/descent/distance-11.png)区分短交换的四个触发和三对情形。[第 13 页](lifecycle/visual/descent/distance-13.png)在最大有限距离不存在处用长横，个数列留零。[第 14 页](lifecycle/visual/descent/distance-14.png)的八行词中，最后一行无下一次交换。全部七处共 34 个表体行，按表格语义核 175 个表体格和 35 个表头格。见[图文核对程序](lifecycle/research/descent/review.py)与[图形核对](lifecycle/research/descent/graph.py)。复核 manual196、ways197、draw198、pages199、notes201。
