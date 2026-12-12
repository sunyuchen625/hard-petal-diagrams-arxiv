# 图表目检索引

整页图由中英文成稿以 300 dpi 直接渲染。图件单页图为 600 dpi。页码按各 PDF 的物理页序。图 1、图 2 已先经[坐标与拓扑验算](../logs/D-figures.log)，表格经[独立复算](../logs/D-manuscript.log)及[固定种子复现](../logs/D-probability.log)。

| 内容 | 英文页 | 中文页 | 目检结果 |
|---|---|---|---|
| 图 1　双圆 | [5](main-p5.png) | [4](zh-main-p4.png) | 顺时针箭头与 0 起读一致。基点 3、两个黑色高度块及灰弧可辨，a、b、c 与数码分开。 |
| 图 2　返回弧 | [9](main-p9.png) | [7](zh-main-p7.png) | 上穿处连续且带白边，箭头避让断口。D₂ 移出虚线，x₁ 至 x₃ 不压线。小图 (c) 两固定点及尾段清楚。 |
| 表 1　强制边 | [14](main-p14.png) | [11](zh-main-p11.png) | 两支分隔清楚，八行的下标、偏移及末列均在版心内。 |
| 表 S1 和五层计数 | [3](supplement-p3.png)、[4](supplement-p4.png) | [3](zh-supplement-p3.png) | 轨道代表、后继列、空集符号、千位分隔均可读。 |
| 表 S2 | [6](supplement-p6.png) | [5](zh-supplement-p5.png) | 表题在上，20 行完整，k=3 与 k≥4 两行分明。 |
| 表 S3 | [7](supplement-p7.png) | [6](zh-supplement-p6.png) | 表题在上，16 行完整，末两行的模数与范围不接触。 |
| 表 S4 | [9](supplement-p9.png) | [7](zh-supplement-p7.png) | 两行精确值、八行样本与四列事件清晰。 |
| S5 的交叉表 | [12](supplement-p12.png) | [10](zh-supplement-p10.png) | 图 2(a) 的后三交叉依序对应表的 3、4、5。 |

## 独立投稿图

[图 1](Fig1.png) 和 [图 2](Fig2.png) 均已放大目检。刻度、方向、间隙和灰度与正文相同，图框四周留白完整。[生成记录](../logs/D-print.log)中两份无压缩灰度 TIFF 与相应 PNG 的逐像素差异均为零。

## 对照页

- [基线第 9 页](baseline-returns-p9.png)与初样[双圆](proof-orders.png)、[返回弧](proof-returns.png)。
- 概率修订后的定理及证明，英文 [14](A-main-p14.png) / [15](A-main-p15.png) / [16](A-main-p16.png)，中文 [11](A-zh-p11.png) / [12](A-zh-p12.png)。
- 加入两图后的首轮排版，英文 [5](C-main-p5.png) / [9](C-main-p9.png)，中文 [4](C-zh-p4.png) / [7](C-zh-p7.png)。
- 分类行修订后的[中文首页](zh-main-p1.png)。版本、主分类和两项次分类同处一行，与下行关键词分隔清楚，三份首页的[文字比对和像素检查](../logs/D-msc.log)均通过。

## 最终复核

- [18 张整页图](../logs/final-png.log)与交付 PDF 重新生成的 300 dpi PNG 逐字节相同。
- 重新阅读英文主文第 5、9–11、13–18 页和补充材料第 2、4–7、9、12 页。交叉表、归一化图号、两类概率的系数与证明对应。
- [主文差异稿](../diff/diff_main.pdf)19 页及[补充差异稿](../diff/diff_supplement.pdf)12 页均已目检。红色旧文、蓝色新文可区分。第 16 页新旧界分行，第 17 页尾和完整。补充材料第 6–7 页底部红色表题表示原来位置。
