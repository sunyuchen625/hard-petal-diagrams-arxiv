# MedJM 决策模拟、投稿检查及审稿答复

**复核日为 2026-12-20 UTC。** 以下是模拟编辑意见，实际决定权属于期刊。**建议首投 MedJM，先由两位作者核准新版，再递交。** 更看重结理论读者契合度时，第一备选是 JKTR 或 Topology and its Applications。先核[待签事项](BLOCKERS_FOR_HUMAN.md)，再按[文件指南](../submission/SUBMISSION_PACKAGE.md)操作。复查 ID 为 policy04、ed09、ethics17、archive37、pack39、market41、medjm53、referee55、scope62、copy65、strategy78。详见[核查依据](lifecycle/REVIEW_LEDGER.md)。

## 一　编辑部会先看到什么

**标题保留。** *Obstructions to simplifying petal diagrams of knots* 已给出对象与行为。把“每个结、同一指定最小终点，首次下降已经付清全部峰值代价”放摘要开头和投稿信，比在标题中并列 Lean、Petaluma 和多组公式有效。若 $n=p(K)$，奇数 $N\ge n+8$ 可实现代价二，奇数 $N\ge5n+4$ 可同时实现二、四。这回答 [Vernitski 问题 7.4](https://arxiv.org/pdf/2610.01596#page=12)。只对第一个**统一偶偏移**证明最优。闭辫子识别给出可手算的非平凡例，随机词部分计算同一障碍的频率。

**期刊对话。** [办刊范围](https://link.springer.com/journal/9/aims-and-scope)强调面向较广的数学读者，通常篇幅在 20 个印刷页内，过窄选题有风险。[编委研究方向](https://link.springer.com/journal/9/editorial-board)包括纽结理论和低维拓扑。可比原刊论文包括 [2026 年的广义结拟环面表示](https://link.springer.com/article/10.1007/s00009-026-03057-8)、[2025 年平面 knotoid 的 Gauss 图不变量](https://link.springer.com/article/10.1007/s00009-025-02869-4)、[2026 年图中测地路径计数](https://link.springer.com/article/10.1007/s00009-026-03159-3)，以及 [链环移动与 Hopf 交叉数](https://link.springer.com/article/10.1007/s00009-020-01611-6)和 [multi-linkoid 不变量](https://link.springer.com/article/10.1007/s00009-023-02370-w)。这些先例支持用表示、移动代价或计数作为外行入口，不能推断指派对象或命中率。

### 首轮决定的主观模拟

为避免把外审退稿并入桌拒，分五档互斥事件，数字为每百次假想同条件首轮判断中的权重。它们没有用本刊稿件数据库拟合，**不可解释为接受率或准确预测**。独立审读对基线的桌拒权重为 40（policy04）和 49（referee55）。下表用较严一组，目的在于比较修改前后的风险排序。小修和直接接收的尾部数字尤其不稳定。

|稿件|桌拒|外审后拒|大修|小修|直接接收|
|---|---:|---:|---:|---:|---:|
|39faee4|49|28|19|3|1|
|本分支，假设签认、文件和代码均已就绪|31|23|36|9|1|

**模拟副主编决定**　原稿倾向桌拒，送审后也有较大的拒稿风险。摘要中的倍增词和奇数规模平凡结谱已有一般性，但首降和最小图的距离未统一，旧版第五节以弱有限界收束，较难说服一般数学读者。修订版值得送审，单档以大修权重最高，两类拒稿合计仍有 54。全结型和两种精确代价使问题有明显的普遍性。需要外审重点判断跨界配对、上界路径的代表选择，以及概率二阶项在重叠与退回时是否重复计数。

### 两位模拟审稿人

**A，低维拓扑。建议大修。** 最有价值的是从平凡结反例推广到任意指定最小词。已知连通和构造只解决结型。请作者给出可独立检查的理由，说明块与补块之间有两个配对时不会出现外部交换，并说明为何一条宿主规约确实能保留目标的高度顺序。我会用 $M=9,15,17$ 测试该论证。倍增族的首降不能替代超额。图 2 需明确图示的行距和交叉符号，投影同构后如何得到固定外部的三维 PL 环境同痕也必须写清。S1 与 S3 是审查这些问题的必需材料。

**B，组合与形式化。建议大修。** 两个障碍的概率和 $h=1$ 的条件比例把后半段与构造相连。请界定样本空间，说明为何基点不同的匹配不能当作独立试验。短交换的第二项要分别计及单标记的条件偏差和双标记的重复。只要允许继续交换，就必须给出不依赖路径长度的误差控制。核验报告请区分 934,491 条记录与不同词，区分核内证明、原生求值和条件算术引理。需要能取到与稿件版本一致的源文件，不能只引用滚动分支。

### 最可能触发退稿或大修的五项

|顺序|触发点|已经处理的证据|仍需处理|
|---|---|---|---|
|1|编辑只看到又一个小规模特例|第一页、1.4–1.5 和投稿信均以任意结及两个精确代价为重心|不要让说明信退回到逐项报数|
|2|20 页正文另有 20 页必需证明|[24 组排页](04_VISUAL_AND_PROSE_PLAN.md)，正文和补件按 S1–S4 分工|门户若不接收此分拆，应先询问，不能把补件描述为无关紧要的扩展|
|3|跨块交换、预置高度切口和镜像手性|引理 4.2，§4 的预选切口、S1 的四块切口与 S3 球面延拓，§3.3 的独立读辫|作者亲算一次 $M=17$ 和一条负支|
|4|§5 的二阶项和困难性解释被质疑|S4 例外集、标记对合，两个互相独立的小规模计数实现，$D$ 与困难性双向反例|避免将 $e^{-2}$ 写成困难图频率；若必须删节，先压缩平行例证|
|5|贡献、AI、早稿和代码版本不能对应|[签认表](BLOCKERS_FOR_HUMAN.md)和[复核包](lifecycle/reviewer/petal-review.zip)|作者核准后冻结版本，补信件声明、实际工具和预印本信息，再回编|

## 二　政策检查

|核查点|官方出处及本稿操作|
|---|---|
|审稿与周期|[单匿名同行评审](https://link.springer.com/journal/9/ethics-and-disclosures)。[期刊首页](https://link.springer.com/journal/9)显示投稿至首次决定中位 18 天。该指标包含不同处理路径。未取得外审专属中位数、首投接受率或录用时长承诺。|
|稿件与地址|[作者须知](https://link.springer.com/journal/9/submission-guidelines)要求摘要 150–250 词、关键词 4–6 个、MSC 2000 及文末作者地址和电邮。按 [arXiv 的 ASCII 摘要](lifecycle/logs/alignment41)以空白切分有 174 个单元，关键词 5 个。姓名、机构、城市、国家、两邮箱和 ORCID 已对齐。地址是否需院系、邮编等请作者以正式通信地址确认。|
|排版与源文件|同一须知要求投稿及修订均给出相关可编辑源。初稿可用 LaTeX 或 AMS-LaTeX，接受后转 [birkjour](https://media.springer.com/full/springer-instructions-for-authors-assets/zip/814998_birkjour.zip)。初投保留 amsart。Birkhäuser 样张 20 页不含单列补件，20 页为一般预期，最终裁决在期刊。|
|图件|[作者须知](https://link.springer.com/journal/9/submission-guidelines)列非彩色、至少 300 dpi、嵌字、picture、符合字体限制的 EPS 或未压缩 TIFF。TikZ 未单列。按需提供现有两份 600 dpi 灰度无压缩 TIFF，主稿保留可编辑 TikZ。|
|补件|[无障碍要求](https://www.springernature.com/gp/policies/accessibility-figures-images)要求面向人的 PDF 补件有结构标签。备 [ESM_1.pdf](../submission/ESM_1.pdf) 及 LuaLaTeX 源。MathML 是本包附加措施。未核得本刊强制采用该文件名、单独 20 页必获接受、或排除补件页数的明文。不得套用其他 Springer 期刊的具体条款。|
|入口与角色|使用官网当前[递交按钮](https://submission.nature.com/new-submission/9/3)。指南内仍出现旧系统名称。按 [Snapp 说明](https://www.springernature.com/gp/snapp/submitting/how-to-submit)、[作者角色](https://support.springernature.com/en/support/solutions/articles/6000261995-submitting-and-corresponding-author-roles-on-snapp)和[源包说明](https://www.springernature.com/gp/authors/campaigns/latex-author-support)核准系统生成稿。登录后的栏位与角色授权尚未验证。|
|声明|在稿中保留经费、利益、贡献、数据及代码说明。按[作者须知](https://link.springer.com/journal/9/submission-guidelines)经费还要填系统，贡献和利益信息的出版版本取自门户。无经费和无利益冲突均由作者本人确认。|
|AI|[本刊说明](https://link.springer.com/journal/9/submission-guidelines)与[出版社当前政策](https://www.springernature.com/gp/policies/editorial-policies/ai-manuscript-preparation)区分单纯文字润色和实质研究用途。程序生成、可追溯且经作者核实的示意图有适用空间。AI 创建、实质修改或增强图件时应交代系统、目的与范围，并在相应图注披露。按[研究用途说明](https://www.springernature.com/gp/policies/editorial-policies/using-ai-in-research)逐项交代输入、输出与验证。[集团 FAQ](https://group.springernature.com/gp/group/ai/ai-guidance-for-researchers-editors-reviewers)列出稿内披露的工具版本、使用日期、提示词和参与程度。研究用途写入方法或等效位置，文末声明回指，并由作者确认责任。见[本轮参与记录](BLOCKERS_FOR_HUMAN.md)。本刊豁免单纯文字润色，集团 FAQ 则建议连润色也披露。本文的使用已超出润色。出版社明确不允许在没有人工监督的情况下生成研究假设、分析或结论。对本轮新增推导，须核对形成过程，不能仅凭事后签字认定符合条款。本轮保留作者原声明，不能仅据作者原文推定已覆盖后续工作。按[保密要求](https://link.springer.com/brands/springer/journal-policies)，勿将稿件、真实评审意见和敏感信息交给公开或不安全的 AI 系统。|
|预印本|[Springer 期刊政策](https://link.springer.com/brands/springer/journal-policies)允许审稿前或期间的预印本。递交或审理期间披露其记录、DOI 和许可，正式出版后更新书目信息、DOI 和出版页面。GitHub 早稿也应主动说明。是否已有 arXiv 记录须由作者核对，不能仅因检索未命中就断言没有。|

**递交流程**　先用 [MedJM 主稿包](../submission/packages/medjm-main.zip)走系统预览，检查作者信息、图 2 和文献。在明确送外审的补件栏上传带标签的 [ESM_1.pdf](../submission/ESM_1.pdf)。[单独的 pdfLaTeX 源包](../submission/packages/medjm-supplement.zip)只重建普通补件。带结构标签和 MathML 的版本另有 [LuaLaTeX 源文件](../submission/accessible/supplement.tex)与[参考文献](../submission/accessible/supplement.bbl)。先确认源文件该进哪一栏。若只有公开补件栏，别把 ZIP 当成仅供制作人员看的附件。逐图填交[替代文字](../submission/figure-alt-text.md)，无专栏就同制作方确认。校样时核实实际生成的描述，[出版社说明](https://www.springernature.com/gp/authors/how-to-write-good-alt-text)刊出后不再改替代文字。附信中指明补件含证明。不要把信件、中文稿、diff、内部报告或独立数学验证包一并塞进主稿编译入口。若系统无法把必需补件送交审稿人，先询问编辑部。

**分清三项独立的授权。** 2026-12-20 UTC 查到 MedJM 列在 [In Review 参与名单](https://www.springernature.com/gp/authors/campaigns/in-review/journals)。[Snapp 最后一步](https://www.springernature.com/gp/snapp/submitting/how-to-submit)可能询问是否同时在 Research Square 发预印本。若计划只用 arXiv，建议[明确选 No](https://support.springernature.com/en/support/solutions/articles/6000271849-can-i-opt-out-of-in-review-through-my-research-square-account-)。按[官方问答](https://www.springernature.com/gp/authors/campaigns/in-review/faqs)，选择加入须全体作者同意，通过质量检查后将以 CC BY 4.0 永久公开并分配 DOI，公开后无法移除。已有其他服务器的预印本仍可参加，但会分散使用统计，增加辨认引用版本的负担。参加与否不影响编辑决定。arXiv 许可须单独确认。[期刊录用后的出版方式](https://link.springer.com/journal/9/how-to-publish-with-us)另选，订阅模式免 APC，开放获取按录用日确认费用并核对机构协议、资助要求与许可。

**arXiv**　预备 [pdfLaTeX 双入口包](../submission/packages/arxiv-sources.zip)和[题录](../submission/arxiv-metadata.txt)，建议主类 math.GT。按[提交步骤](https://info.arxiv.org/help/submit/index.html)与[TeX 规则](https://info.arxiv.org/help/submit_tex.html)选 `main.tex` 在前、`supplement.tex` 在后。两份同名 BBL 已随包更新。核验 40 页预览的书签与第二份参考文献跳转。请读[提交协议](https://info.arxiv.org/help/policies/submission_agreement.html)、[版次许可](https://info.arxiv.org/help/license/index.html)和[内容审核规则](https://info.arxiv.org/help/moderation/index.html)。显著使用 AI 应写进作品，所有署名人承担责任。所有作者须同意实际选择的许可，已发布版次的许可不可撤回。勿附真实评审原文。已发布同稿应走[替换](https://info.arxiv.org/help/replace.html)。本地编译及三套 TeX 环境不能替代服务器回编。

**arXiv 递交人的三项检查**　先将期刊的通讯和递交角色与 arXiv 账户分开核实。以下按 2026-12-20 UTC 核对。账户没有登录，已用额度、背书和同稿历史均待作者查明。

1. 本人须为作者或经 arXiv 预先认可的代理，取得共同作者同意和第三方材料使用权。见[递交协议](https://info.arxiv.org/help/policies/submission_agreement.html)。首次递交或新分类另查[背书](https://info.arxiv.org/help/endorsement.html)。
2. [2026-10-01 公告](https://blog.arxiv.org/2026/10/01/updated-rate-limit-policy/)及[当前审核规则](https://info.arxiv.org/help/moderation/index.html)按实际递交人跨分类统计，每个 UTC 自然月最多两篇新投，最多三篇活跃新投。未获公布的被拒新投也占月额度，其他共同作者不同时扣次。勿用重复新投代替换版。
3. 已递交尚未公告可用 Unsubmit 后 Update，已公告选 Replace，并在 Comments 说明变更。[换版规则](https://info.arxiv.org/help/replace.html)要求一般尽量每周不超过一次，第五版以后的替换每周最多一次。正式发表后用[书目信息更新](https://info.arxiv.org/help/jref.html)写完整期刊记录与不含 URL 和前缀的 DOI。这两项元数据可以单独更新，不必另传新版。

## 三　八个可直接用于答复的段落

下列英文段落按现稿写成。实际返修时使用真实问题、稿件页码与行号。不要把模拟审稿人当成真实来信。

**1. “This is just the connected sum of a hard unknot and a minimal diagram.”**　证据为 §4 引理 4.2 和 S1。已提前在正文引用直和先例并处理边界配对。

> The connected-sum interpretation explains the knot type. The additional point is control of the moves before the first insertion. Lemma 4.2 treats the matchings with zero, one or two pairs across the boundary. The absence of common edges excludes an alternating four-cycle with two or three vertices inside the block. With at most one inside, contraction gives a forbidden exchange on the host. With two boundary pairs we retain a distinguished one if present and make the discarded exterior endpoint the basepoint. Exchanges confined to the block preserve minimality and the argument iterates. The surviving strand then carries the prescribed diagram through the reduction.

**2. “How can eight be sharp if smaller examples exist?”**　证据为定理 1.3–1.5。限定“统一偶偏移”已写入正文与信件。

> Eight is the smallest even offset valid simultaneously for all knots and all subsequent odd sizes. For the unknot a smaller such offset would include seven petals. Some individual knots admit smaller examples. We make no claim of optimality for the threshold in Theorem 1.5.

**3. “Are you proving excess or merely a first drop?”**　证据为定理 1.2 后段与 S1。保留五个可达最小图的实例。

> For the doubling words the two uniform formulas concern the least peak for a first decrease. Section S1 gives full reductions in the five stated cases. Theorem 1.5 even allows an arbitrary target. In Theorems 1.4 and 1.5 the lower bounds apply to every shorter endpoint, and the matching paths reach the specified word. When that word is minimal, these give the excess.

**4. “A path up to rotation does not reach my chosen labelling.”**　证据为 §4 的预选高度切口和 S1 的块内偶基点。见[固定切口证书](lifecycle/research/fixedcut/Contracted.lean#L73)和文末机检范围。

> We choose the initial height cut before inflating the surviving strand. In the proof of Theorem 1.4 the insertion gap and both exchange intervals avoid this strand, and no deletion involves it. For Theorem 1.5 the four paths in Section S1 use even block indices for the exchange basepoints and no deletion across the seam. We may start with a different cut of the host, but keep it fixed throughout the path and recover the prescribed order at the endpoint. For Theorem 1.4 the additional Lean proof `theorem14_fixed` uses only cyclic changes of the reading position along the displayed path. The lower bound allows the full set of symmetries.

**5. “The two-dimensional diagram does not determine a relative ambient PL isotopy.”**　证据为 §§3.1–3.3 与 S3。保留时空锥、拼缝和提升的细节。

> We separate the disk moves from the comparison of the two projections. Section S3 gives the subdivision at the joins, extends the map over the complementary disks, and specifies the maps on the two collars. The cone is taken in space-time. To match the lifts, we change the heights one vertex at a time by triangle moves. At a crossing we first raise the upper vertex above both lifts, adjust the lower one and then bring the upper one to its final height. We distinguish the formal coordinate checks from the global extension argument.

**6. “Can two exchanges interact and change the coefficient?”**　证据为 §5 及 S4。保留十三瓣延迟退出例及反向计数。

> Interaction is possible. We count single and double short marks separately. Distant double marks subtract \(e^{-2}/(2N^2)\) from the sum for \(A_N\cap B_N\) to this order. Conditional on \(E_0\) alone, before imposing \(A_N\), the four exit adjacencies have weights 2, 2, 1 and 1 divided by \(N-1\). They give \(6e^{-2}/N^2\) at leading order for \(A_N\setminus D_N\). For delayed exits we charge the first visit to the exceptional set by the inverse move. An exit without such a visit from a double mark or nested triple needs one further edge. Section S4 bounds this contribution by \(O(N^{-3})\), without summing over arbitrary path lengths.

**7. “Why does a paper on shortening end with random permutations?”**　证据为 §2 引理 2.3、定理 1.5、§5 收束段。保留条件覆盖比例。

> The construction removes edges which can occur as isolated chords. The last part of Section 5 counts these same edges. Conditional on the word admitting no reduction to a shorter word without ever exceeding its starting size, the probability that their least positive cover size is one tends to \(2/e\). For such targets of length \(N\), both constructions work at every odd size \(M\ge N+8\). This does not determine the proportion of hard diagrams.

**8. “Is this a fully machine-checked knot theorem?”**　证据为文末、[验证记录](03_VERIFICATION_LOG.md)和 S1。已明示信任边界。

> We specify which word-theoretic assertions and local geometric constructions have Lean proofs. Three finite checks in the figure-eight layers use native evaluation. The 934,491 layer records count pairs of a layer and a word. The verification includes a path with a fixed height cut in Theorem 1.4 and the three finite inequalities in Theorem 5.1 on the cyclic sample space. The global PL extension, matching of lifts, results taken from the literature, the braid calculation for larger steps and the asymptotic estimates use written proofs. The independent enumerations test the finite claims and provide checks on the asymptotic calculations.

## 四　信件和遴选

[已编译的一页信](../submission/initial-cover-letter.pdf)保留原有原创、未并投和递交身份陈述，供作者核准。下列替代正文更突出随附证明。收信人、签名、日期、全体同意、早稿、相关稿件、既往编辑联系和版权状态都须作者确认。按[出版社投稿信指南](https://support.springernature.com/en/support/solutions/articles/6000245674-cover-letter)，确认正式未发表、没有并投且两位作者均核准本稿及向本刊递交后，按官网列出的两句原文替换旧有声明，填入完整刊名，避免重复。 如有公开预印本，另列其真实 URL、DOI、许可和版本差异。已公开的 GitHub 旧稿也应说明。

> Dear Editors,
>
> Please consider our research article *Obstructions to simplifying petal diagrams of knots* for the *Mediterranean Journal of Mathematics*.
>
> A grid diagram of the unknot can be simplified without increasing its size. Vernitski exhibited petal diagrams of the unknot that must grow on every path to a minimal diagram and asked whether this happens for nontrivial knots. For every knot and every odd size at least eight petals above its minimum, we construct a diagram that must grow before the first decrease.
>
> Fix a minimal word of length \(n\). For every odd \(N\ge5n+4\), we construct two diagrams of the same knot with the same prescribed endpoint. Their least peaks are \(N+2\) and \(N+4\). In each case the first decrease already costs the entire increase needed to reach that endpoint.
>
> The proof uses blocks that are consecutive in two circular orders. In one direction we preserve a strand of a reducing diagram. In the other we replace selected strands to exclude isolated chords in every induced matching. The latter obstruction has limiting probability \(e^{-3}\) in the Petaluma model. For \(k\ge2\) the doubling words of sizes \(4k+1\) and \(4k+3\) describe a torus knot and its mirror. The first requires an increase of four petals for a first decrease, the second an increase of two.
>
> Please send the 20-page article and the accompanying 20-page supplement to the referees together. Sections S1–S4 contain essential parts of the proofs, including reduction certificates, geometric extension arguments and counting estimates. The article describes the scope of the Lean verification and the use of AI tools.
>
> Yuchen Sun is the corresponding author. Cheng Chen is the submitting author.
>
> Sincerely,
>
> Yuchen Sun, on behalf of both authors

**审稿人遴选。** [本刊指南的 Suggesting / excluding reviewers](https://link.springer.com/journal/9/submission-guidelines)欢迎建议或有理由的排除，编辑保留决定权。候选人须独立于工作，尽量跨机构和国家。提供机构邮件；无法提供则给主页、出版记录或研究者标识。检索两组关键词，一组为 *arc presentations, rectangular diagrams, petal permutations, braid closures*，另一组为 *circular adjacencies, permutation patterns, Poisson approximation, formalized combinatorics*。按近年 MathSciNet、zbMATH 和论文原文核实具体相关工作，用大学主页核身份，由作者排查师生、共同课题、近期合著、致谢、参与本工作的讨论者及其他冲突。不给未核实姓名，不主动联络。

## 五　转投矩阵

|顺序与机制|适配依据|需要改什么|不能默认的条件|
|---|---|---|---|
|1A　Journal of Knot Theory and Its Ramifications（JKTR）|[花瓣数论文先例](https://doi.org/10.1142/S0218216515500121)|保留双圆、环面辫词、超额与完整移动证书。压短一般随机模型背景。按 [JKTR 排版说明第 1 页](https://worldscientific.com/sda/1037/ws-jktr.pdf#page=1)用英文、少于 200 词的摘要，无文献和陈列式，4–6 个关键词，MSC 2020。初投随稿给源，若需修订再交最终源文件。按[第 4–5 页](https://worldscientific.com/sda/1037/ws-jktr.pdf#page=4)将文献按首次引用编号，必要附录放在致谢前|[出版商一般政策](https://europe.worldscientific.com/open-access.html)允许随时发布预印本。已接收作者稿一般须待正式发表至少 12 个月才按该自存规则开放。[JKTR 专页](https://www.worldscientific.com/worldscinet/jktr)的总页限、预印本例外、单独补件接收方式和 AI 细则 [TODO: 人工核实]|
|1B　Topology and its Applications|[官方范围](https://shop.elsevier.com/journals/topology-and-its-applications/0166-8641)及[花瓣移动定理](https://doi.org/10.1016/j.topol.2019.106896)|以 PL、闭包与移动图作为主线，酌移二阶渐近推导|按 [Elsevier 图件要求](https://www.elsevier.com/about/policies-and-standards/author/artwork-and-media-instructions/artwork-types)和 [AI 政策](https://www.elsevier.com/about/policies-and-standards/generative-ai-policies-for-journals)核对总声明，研究代码在方法或相关正文写明工具、版本、开发者和可复现步骤，说明图在各图注写工具、版本及用途。纯黑白位图线图至少 1000 dpi，极细 1200，混合图 500。先核实灰度图类别|
|2　Discrete & Computational Geometry|[范围](https://link.springer.com/journal/454/aims-and-scope)及[Petaluma 原始研究](https://link.springer.com/article/10.1007/s00454-016-9798-y)|把双圆判据、二次检查、几何表示及分布定理置前。选择性强，不作保底|[该刊指南](https://link.springer.com/journal/454/submission-guidelines)列源码和 PDF，补件内写明刊名等，正文以 Online Resource 引用并给描述，按 ESM 连号。位图线图、混合、半色调分别核 1200、600、300 dpi|
|暂缓　Experimental Mathematics|[期刊入口](https://www.tandfonline.com/UEXM)及[难图研究](https://doi.org/10.1080/10586458.2022.2161676)|需要真实实验记录说明如何发现块、猜想和反例。单有 Lean 不足以改投|先对照 [Taylor & Francis 的 AI 限制](https://authorservices.taylorandfrancis.com/editorial-policies/using-ai-in-your-research-and-manuscript-preparations/)、[图件规范](https://authorservices.taylorandfrancis.com/publishing-your-research/making-your-submission/submit-electronic-artwork/)与[预印本规则](https://authorservices.taylorandfrancis.com/publishing-your-research/making-your-submission/posting-to-preprint-server/)。禁用生成式 AI 撰写文章或章节初稿、形成或收束论证。请按现有 Gemini drafting 声明及新增内容的实际过程逐条复核，若不相容即取消。勿沿用 AI 起草的信件|

因“过专”被拒优先 1A，因“补件或可核验性”受阻优先重组后走 1B。若编辑认为随机部分更突出，才评估 2。任何转投都先结束当前审理，不把投递顺序解释为成功概率。
