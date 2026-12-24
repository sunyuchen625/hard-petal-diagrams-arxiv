# MedJM 小修版 R3 作者确认与形式化核验

英文主文 20 页，普通补件 17 页，带标签补件 18 页。中文主文 15 页，补件 13 页。见[文件清单](files.sha256)、[投稿指引](../../../submission/SUBMISSION_PACKAGE.md)和[证明指南](../../../lean/MedJM/README.md)。

## 小修变动与验证范围

[本版 Lean 源码包](../medjm-lean.zip)的 SHA-256 为 `fcf78b822d48c43c7768dd4cda3162f800ac49eb0b85766cb0655f0fc6691d8b`，见[打包记录](../packaging.log)。重排第 5 节的概率证明，先区分可交换和可经交换到达删除的两类事件，再依次处理标记、一次退出、多步路径、反向计数和孤立弦。孤立弦的短弧长度和剩余配对位置数改用 $s,\ell$，以免与此前交换计数的 $a,m$ 混用。

[本轮比较](r3-comparison.log)从解压的 R3 包逐项复核。与[已全量重放的 R2 输入](replay/sources.sha256)相比，859 项中 855 项逐字节相同。其余四项是中英文主文和补件。相对[首次推送的 R3](https://github.com/sunyuchen625/hard-petal-diagrams-arxiv/tree/fa85b6b6e37568dc4b4515466a310c73dfc08b58)，本轮仅更新两份主文的作者贡献、代码链接与 AI 说明，以及两份补件的 S1 计算方法段。上述范围外逐字节相同。此前 R3 相对 R2 的主文差异限于定理 5.1 后的引导段至有限界前的文字与记号。定理及其证明的 11 处独立公式逐式比对，单弦求和中把符号 $m$ 改写为 $\ell$，归一化后一致。

**验证方式。** 本轮没有重新编译 Lean 或另跑空环境重放。823 个模块、全部证书、包内核验程序和 [Claims.tsv](../../../lean/Claims.tsv) 均与 R2 一致。重新运行两语陈述、文章数据和故意改错检查。用 R2 逐声明输出及证明引用表重查注册表、类型、公理和 47 条引用路径。定理 5.1 的证明体可追溯到四个渐近式和三个有限界的入口。给定交换可行时的对合结论及覆盖率是单独证明的相关结果，未计作 5.1 的附加结论。文本比对不能判定任意自然语言证明的逻辑等价性。

在仓库根目录运行 `python3 -I scripts/verify_medjm_revision.py` 可重复[此次对照](../../../scripts/verify_medjm_revision.py)。若需从零重放，使用 [LEAN_CHECKS.md](../../../LEAN_CHECKS.md) 的完整命令。

## R2 全量重放记录

R2 原包的 SHA-256 为 `368288c41713654dfe4760c6781db28e3e48aeb5f963e6aa61bc3bc8b26654f6`。下列时间及内核日志对应 R2 版本，R3 沿用其中逐字节相同的证明输入。

R2 运行 `python3 -I lean/check-medjm.py "$MATHLIB4_DIR" --article --history --fresh --jobs 5 --keep --out "$PWD/checked-report"`。使用 Lean 4.36.0、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 及八个固定版本的依赖。运行说明见 [LEAN_CHECKS.md](../../../LEAN_CHECKS.md)。

**R2 全量验证通过。** 2026 年 12 月 23 日至 24 日，使用全新的项目构建目录，主程序用时 4,586.8 秒，其中空环境内核重放 2,003.5 秒。[总日志](replay/run.log)记录两个阶段，[主程序](replay/exit-code.txt)和[第二次读取](replay/post-exit.txt)均以 0 退出。对照[本次输入](replay/sources.sha256)、[依赖版本](replay/versions.tsv)、[运行摘要](replay/success.txt)及[独立复核](replay/crosscheck.log)。

| 项目 | 本次结果 |
|---|---|
| 编译 | 823 个模块，含 56 个独立模块及 767 个扩展模块。保留历史签名及补充契约。 |
| 声明 | 30,343 条记录，30,323 个不同名称。定理 24,703 条记录，24,683 个不同名称。项目公理 0，依赖仅涉及 propext、Quot.sound、Classical.choice。 |
| 内核 | [重放范围](replay/ReplayScope.log)包含所有定理。87 个不参与重放的自动生成定义分为 64 个 partial 和 23 个 unsafe，纳入重放的项目类型和证明体均未引用它们。 |
| 证明依赖 | 复核 492 个指定定理的公理列表，另查[20 个起点的 47 条证明体引用路径](replay/routes.log)。13 个编号入口中，只有定理 1.2 的类型及依赖闭包涉及 Connection。 |
| 反例测试 | [26 处编号类型改动](replay/numbered.log)、[另外 11 处改动](replay/countercheck.log)均在预期证明项被拒绝。[31 处纸面改动](replay/mutations.log)也全部被检出。 |

**与历史证据的关系。** [R2 日志对照](replay/comparison.tsv)显示统一导入、逐声明依赖、引用、定理打印、定义指南和链接表与原记录逐字节相同，未重复收录。重放范围的检查内容相同，旧日志末尾另有一行外部计时。原始输出名和摘要见[R2 报告清单](replay/report.sha256)，同字节文件可从[历史目录](../verification)读取，依赖与引用表先解压 xz。远端运行时将源码包命名为 src.zip，[该文件的摘要](replay/zip.sha256)与上列 R2 摘要一致。独立核心的[上一轮记录](core-success.txt)和[历史全量报告](../REPORT.md)仅供版本对照。

## 当前文章与证明的对应

- [引理 2.3](../../../paper/main.tex#L355-L385) 分开孤立弦逆构造的相邻高度、原基点和拆对情形。
- [§3.2](../../../paper/main.tex#L498-L656) 保留移位图的交叉次序、局部变形与手性。引理 3.2 撤销移位，再把原网格整理成带符号的闭二股辫。[S3](../../../paper/supplement.tex#L708-L841) 集中核算交叉列、九瓣例、保序延拓和闭合。对应 [Article.lemma32](../../../lean/MedJM/Article.lean#L174-L184) 及 [WarpS3](../../../lean/MedJM/WarpS3.lean)。
- [§4.5](../../../paper/main.tex#L924-L1000) 给出四个块、全部 47 步固定切口规约、端点段数与基点位置，先用非空覆盖得到 $N\ge n+8h$，再取 $h=(n+1)/2$。印刷证书见 [TriplePaths](../../../lean/HardPetalProofs/TriplePaths.lean)。另存的独立证书共 49 步。[S1](../../../paper/supplement.tex#L310-L326) 保留非最小目标的峰值关系及合并移动后的比较。
- [§5](../../../paper/main.tex#L1008-L1245) 写明局部接缝抵消、双标记扣除、退出触发边、例外集逆像和多步退出误差。[S4](../../../paper/supplement.tex#L842-L1050) 保留槽位与有限界核算、两步退出例及五行精确计数。[Article.theorem51](../../../lean/MedJM/Article.lean#L207-L221) 涵盖四个渐近式和三个有限界。
- 上轮大修删去原 §3.3 的一般步长、原 §4 末的额外环面结应用与 S4 中较弱的重复估计。六条定理与七条引理逐条保留。[中英对照](current-claims.log)含 26 个陈述定位和逐处改错测试。

## R3 的本地复算

[20 项本地检查](script-exits.tsv)均以 0 退出。[复算日志](local-checks.log)涵盖中英文陈述、路径、两幅图、替换、有限枚举与概率估计。文章核验器比对 12 条循环路径、4 条固定切口路径、5 张编号表与 8 个数组。31 个故意改错的副本均被拒绝，覆盖端点、基点、抵消、成对扣除、分组上界和反向估计。表达式与原文的比对用于检出改稿失误，不代替数学证明。

[几何脚本](../../../scripts/verify_lemma32.py)对照旧证明依赖时只还原四个明确列出的注释行，再检查所有 Lean 文件的历史摘要。另按两支遍历 $1\le k\le512$ 的 1,052,672 行，核对活动柱、切口和符号。[固定切口检查](../../../scripts/verify_overnight_shields.py)包括 20,104 次小词块规约与 4,200 次抽样规约。[单次插入](../../../scripts/verify_overnight_inflation.py)覆盖 776 条提升路径、200,032 个替换和 22,512 个交换。两套枚举核对 S4 的所有计数，十三瓣循环词分母为 $12!$。

## 版面、归档与范围

- 主文用 11pt AMS 版式及 Birkhäuser 的 `birkjour` 分别试排。两个 [pdfLaTeX 源包](../../../submission/packages)各自解压独立编译，与样张逐页比较文字、120 dpi 图像及 URI。中译字形映射补入前后按页核对像素。七份 PDF 的字体均嵌入。图 1 和图 2 均为 600 dpi 无压缩灰度 TIFF。
- [带标签补件](../../../submission/ESM_1.pdf)由 TeX Live 2026 和 LuaLaTeX 生成。[veraPDF 1.30.4](ua2.xml) 的 PDF/UA-2 自动检查通过 246,620 项，失败 0 项。[结构读取](tagged.log)核对 1,047 个公式各有一个 MathML 根、17 个分式各有两个子项、四张表的行列标题及 23 个书签的目标页。读屏体验及系统回编仍待人工检查。
- [外引边界](../REPORT.md)包括一般花瓣表示存在、移动完备性及文献中的二股环面结瓣数。定理 1.2 的一般路径存在性是显式有前提的推论。本文所用的命题不因核验通过而获得更强的量词。程序来源、图表初稿及作者修订、关键研究决定和批准状态已按作者反馈写入投稿材料。
