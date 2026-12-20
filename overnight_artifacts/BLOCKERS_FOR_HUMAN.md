# 签认清单及停止证明记录

**使用界限**　这是作者候审分支。没有上传到 Snapp、arXiv 或公开仓库，也没有替任何人签字。下列 A 组与数学验证独立。请两位作者在批准前对照新稿逐条核实。B 组均已限缩措辞，可作为后续研究，毋须先解决才能提交现有定理。交叉复核的 ID 见[独立记录](lifecycle/REVIEW_LEDGER.md)。

## A　需要作者决定的事实

|次序|待核实事项|可直接查看的材料和处理方式|
|---|---|---|
|A1|两位作者是否认同所有新增证明、程序、图件及署名贡献|[英文稿](../paper/main.pdf)和[补件](../paper/supplement.pdf)分别 20 页。优先签读 §2 的逆向、§4 两种替换、S1 的具体切口及 S4 的二阶项。作者贡献原文尚保存，不代表已批准。请按数学领域惯例核定双方的实质贡献、署名资格与顺序、定稿同意和共同责任，不得为满足表格新增事实。核查 `git diff 39faee4 -- paper/main.tex submission/declarations-snippet.tex`。|
|A2|逐一核实实际使用的工具、版本、参与阶段及人工核验情况|尤其 `git show b23c1b0 -- paper/main.tex`、本分支图 2 的虚线相位和标签、构造、证明、程序与图表。核实新增论断、解释及结论形成时的人工主导过程。事后验算与签字不能单独证明研究时有人工监督。若不符合[研究政策](https://www.springernature.com/gp/policies/editorial-policies/using-ai-in-research)，暂缓提交相关内容并向编辑如实说明。现有声明列出的系统名称不可由本次会话替作者认证。若有遗漏，按下文候选句补实，核准前不得声称两人已全面审阅。另存实际日期、版本、可披露的关键提示、输入输出和作者主导决策及验证记录，在方法或合适技术段落说明研究用途，并从文末声明指向该处。不得直接上传原始会话或保密材料。|
|A3|作者身份、机构、ORCID 所有权、经费、利益冲突、投稿权限|[标题页](../submission/title-page-and-declarations.pdf)及[逐栏对照](../submission/SUBMISSION_PACKAGE.md)。通讯为 Yuchen Sun，递交为 Cheng Chen。与两人的系统账号核对，特别是如何授权和接收通信。检查码正确只能排除一部分录入错误。|
|A4|正式未发表、未并投、全体同意、早稿、许可和权利|[投稿信](../submission/initial-cover-letter.tex)已有原创和未并投陈述。正式未发表、全体同意和机构所需的默示或明示批准须另核实。区分公开 GitHub 源码、已发预印本与正式发表。已有同稿 arXiv 记录就更新，勿重复新投。全体作者须认可拟选的 arXiv 许可。每一已发布版次的许可不可撤回。|
|A5|此次稿件对应的代码是否可取得|[公开源文件](https://raw.githubusercontent.com/sunyuchen625/hard-petal-diagrams-arxiv/main/paper/main.tex)在本轮复核时仍为早稿。新定理不能让读者凭动态地址追溯。经授权后发布与批准稿一致的固定提交或版本归档，并在数据可用性说明给出确切标识。已备[复核快照](lifecycle/reviewer/petal-review.zip)，含作者姓名、邮箱和未签认声明，不是匿名包。仅在签认及投稿系统允许后使用。未推送。|
|A6|补充文件如何路由、无障碍与图件最终核准|[带标签补件](../submission/ESM_1.pdf)需人工听读，抽听 S1 七个轨道与 S4 二阶分式，确认阅读顺序、表头和替代文字。核准[图像说明](../submission/figure-alt-text.md)。检查门户回编的 PDF、链接与补件能否一同送审。若补件计入页数或不接受这种分拆，先行询问，不能删除必需证明。|
|A7|实际收信人、送稿日期、已发表相关稿件与潜在冲突人选|请以真实记录为准。版本 PDF 的日期为编译日，正式递交前重编。无冲突的推荐或排除人选应由作者授权，仅在系统提供相应栏时填写。|

**只能作为签认后的增补候选**。以下不是作者事实，若事实不符请勿采用。现有贡献、经费、利益和 AI 声明未由本次审计代签或重写。用实际工具及版本代替统称，作者若没有进行某项检查应先完成检查或改写。

> During revision we also used Codex to explore and check the strand-replacement arguments and the probability estimates, to draft and test parts of the Lean, Python and C++ code, and to prepare and revise the TikZ diagrams. We checked the arguments, the code and the resulting diagrams against the mathematical definitions and take responsibility for the final text and figures.

图 1 若核实辅助生成了 TikZ 源码，可用 *Codex assisted in preparing the TikZ code for the two cyclic orders. The authors checked both orders and the indicated matching against the displayed word.* 图 2 若核实相应事实，可用 *Codex assisted in revising the TikZ paths, crossing gaps and labels. The authors checked the paths and crossings against the construction in Section 3 and Section S3.* 两句均应按真实系统名称、版本和参与范围修订。补齐声明及适用图注后须重测英文及 Birkhäuser 页数、中文和生成文件。期刊与出版社条款及信件备选见[报告 05](05_MEDJM_ACCEPTANCE_STRATEGY.md)。

## B　未闭合命题与可继续的方向

1. **全体倍增词的精确超额**。第一轮统一有限路径，只得到正支七步与负支四步首次下降。第二轮重排两条等差段，负支到达长度比最小值多 $2\lfloor(k+1)/5\rfloor$，正支尝试在 $k=4$ 被配对奇偶性否决。第三轮检查固定外部替换的带符号比较和及封口投影，所得阻碍只适用于该受限方法。停止。$L_5$ 已最小，任何全称式须另排除它。后续应允许外部股改变，或在剩余词上另建可拼接的全局规约。见 [R11–14](REJECTED_PROPOSALS.md) 及 `verify_overnight_local.py`。复核 excess07、peak08、path11、parity12、context15、projection15。
2. **最短步数**。对奇数 $N\ge5$ 且无孤立弦的 $C_N$ 词，若存在首降路径，首降之前至少两次插入，计入首降步至少三次删除。六步候选恰有两插三删。单用插删可用双圆共同边约化的合流性排除。一次逆收缩至多损失一条孤立弦。继续追踪交换的四个端点后，IIXDDD 的外部顶点情形仍不能完全排除。停止，不作“七步最短”断言。若重开研究，先对至多 11 个标记顶点的相对圆序与间隙作可核验证书，剩余未配齐的局部状态不能算反例。见[反证簿 R40](REJECTED_PROPOSALS.md)。复核 seven69、minseven77、proofread100。
3. **超额六及以上**。两插绝无交换的条件被普遍反例否定。第一次交换可撤销，存在交换不等于能下降。新稿所给最高一般障碍为多四瓣。是否有更高障碍以及最大值的增长性质留待研究。复核 sieve07、chord19、leaniso27。
4. **难图比例**。D 包含最小词，难图可以先下降。$2/e$ 是 D 条件下 $h=\max(1,\tau)$ 等于一的概率极限，包含 $\tau=0$ 的词。[条件分布附记](lifecycle/research/cover/distribution.pdf)将事件 $h=1$ 算到二阶。泊松逼近的最优化针对 $\tau$，没有给出从哪个有限 N 开始适用。没有固定结型特别是平凡结上的均匀概率定理。应先控制同结型最小词的比例和下降后再次被阻的概率。复核 block18、escape22、density75、tau137、best146、readnote168。
5. **全内核验证与拓扑边界**。小规模枚举已迁移。五层所用的三个原生断言直接归约在哈希表操作处受阻，另两条途径是更换可归约数据结构和按块验证完整的有序成员证书，尚未取得可接受的完整证明。未以反射性断言或自设公理代替。PL 补盘与提升拼接、外部结论、较大步长的辫词计算及 §5 渐近部分也须按书证审阅。1.4 固定切口上界与 5.1 三个有限界已另有 Lean 证明。独立[概率附记](lifecycle/research/dinner/finite-note.pdf)的更强常数、[交换附记](lifecycle/research/exchanges/isolation.pdf)及条件分布均供作者另审，未进入投稿正文。共同基点的单独 Lean 证明不覆盖复杂度、所有基点的包含关系或三阶系数。应按[验证报告](03_VERIFICATION_LOG.md)中的声明范围引用。

A 组复核由 ethics17、policy04、copy65、medjm53、strategy78、access40、ua49、archive37、pack39 与 reply83 分别覆盖。A 组事实的最终决定权在作者。没有在本报告预填任何签字或确认日期。
