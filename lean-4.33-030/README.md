# BLMS v0.4 ↔ iBLP：I[0][3][0] 严格前段

主定理见 [FastPython030.lean](FastPython030.lean) 的 **`FastPython030.strict_isomorphism`**。这份加强版同时含独立数字矩阵规则、上游 DEN2、按原 Python 细节转写的数学展开、逐次截断的条件版本和可执行的二分反查。不需要另装早期证明包。

两侧严格标准前段分别由各自的 Limit 及标准序界定：

- iBLP：`I[0][3][0]` 之前。
- BLMS：`Limit[3][2][2][3][0] = (0)(1,1)(2,1)(3,3)(4,3)(5,5)` 之前。

**结论。** 前向投影和二分反查互为逆，保持并反映严格字典序。对每一自然数下标，两边展开后再翻译与先翻译再展开相同；这在两个方向上对任意有限下标串都成立。反查恢复整张表的行、步长和星号，不是只恢复比较键。上界本身不在严格前段中；[PythonOp030.same_paths](PythonOp030.lean) 另证从两边真实界点路径出发、接任意相同下标串时的完整交换。良基性与闭前段唯一性见 [Translator030.lean](Translator030.lean)。

**精确限制。** 无条件结论针对自然数、无资源截断的规则。原 [Python 源码](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/code/iblp_original.py#L78-L89) 在含首尾的单次追溯长于 200000 项时提前返回空。这个区别在严格前段真实发生：[上游反例](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/ordinary/deep-case.zh-CN.md#L4-L52) 从 030 开始接 `[1][2][0]^2[1][3][2][0]^9[200000][0][2]`。[CappedPython030.lean](CappedPython030.lean) 定义带截断的同一数学模型，证明若每次复制、首行替换、逐星补全中的动态追溯均未超限，则整个路径的结果相同。这个前提是**充分条件**，不是“只要截断就一定改变最终输出”。没有把它当成严格前段的自动性质。

Lean 证明的是转写后的两套数学规则，不是 CPython、浏览器、JavaScript 引擎、资源预算、解析器或 NER 程序源码本身。实际 .py/.js 另作独立回放。

## 复验

需要 Lean 4.33.1、Python 3、Bash、GNU coreutils、cmp；联网获取上游源时还需 curl。无需 mathlib。脚本在空临时目录从源代码编译，所有模块启用 warningAsError，并检查主要定理只依赖 propext、Classical.choice、Quot.sound。完整日志见 [verify.log](verify.log)。

~~~sh
sha256sum -c SHA256SUMS
bash verify.sh
# 若已下载固定上游源，离线运行：
IBLP030_SOURCE=/absolute/path/IBLP030.lean LEAN=/absolute/path/lean bash verify.sh
~~~

[上游 IBLP030.lean](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean) 固定提交 `d736642700645d84b608f9cf264a91f80889d543`，SHA-256 为 `28b8869f9dbaaa5b11a345910c929b152cf422ac64396d96023313d407ccc146`。[strengthen.py](strengthen.py) 及 [addguard.py](addguard.py) 生成 12 个上游衍生模块，分两次校验哈希；其中含操作与根的 PullRaw.lean 逐字节等于上游文件的对应前缀。第二次变换向证明加入了有非空补全记录时的追溯条件，不改变源操作。

如有原始 Python 与 BLMS v0.4 附件、Node.js，可增加独立交叉测试：

~~~sh
RUN_REPLAY=1 PYTHON_IBLP=/absolute/path/iblp_original.py \
 BLMS_JS=/absolute/path/BLMS-v0.4.ne-rewritten.js bash verify.sh
~~~

[replay.py](replay.py) 固定两份程序的 SHA-256，在 95 条路径上逐项比较：原 Python 完整带星表、原 JS 数字矩阵、Lean 的 DEN2、无上限和带上限两种 Python 数学展开、独立数字 BLMS 以及投影。两侧从原始入口读 `[0,3,0]` 与 `Limit[3][2][2][3][0]`。这些回测不是证明前提，不能代替对每次触限情况的检查。

## 推荐阅读顺序

1. [DEN2.md](DEN2.md) 给出基础证明路线和矩阵侧各模块的解释。这里仍保留较慢的穷举反查以作独立参考。
2. [UncappedFilter030](UncappedFilter030.lean) 证明含末点的追溯、最后一个门槛之前的检查、目的行 q−L 位的真实测试与 DEN2 存活判定相同。[PythonCopyChecks030](PythonCopyChecks030.lean) 验证待映射的点有定义、同一行内不碰撞，去重排序不改结果。
3. [StarPass030](StarPass030.lean) 对冻结的旧星列表依次操作；每一步都重新读更新后的行、寻找位置并追溯。已处理的星向两边各添加恰当数量的点，因此未处理星的配对点不变。[PythonOp030.guardAll](PythonOp030.lean) 用加强后的父链证明确实通过每一项 `pivot+1` 检查。[PythonSet030](PythonSet030.lean) 验证局部有序合并没有重复点。
4. [NativePython030](NativePython030.lean) 从族顶按原程序逐行删点，区别中行首次删除和通常删除，证明所得全族等于 DEN2 正序公式。[PythonRecord030](PythonRecord030.lean) 验证明细记录的键值移位；记录中的点存为递增序，因为后续用途为排序合并和长度。[PythonOne030](PythonOne030.lean) 单独处理只复制首行、原生补全再删回去的下标 1。
5. [PythonOp030](PythonOp030.lean) 将上述步骤接到完整未截断扫描，`pyOp_eq` 不需要路径深度、最大下标或总行数上界。初始表到 030 的等式 `pyEndpoint` 由内核直接计算。[CappedPython030](CappedPython030.lean) 另外隔离逐次资源上限。
6. [GreedyProbe030](GreedyProbe030.lean)、[BinaryProbe030](BinaryProbe030.lean) 证明按最小合格下标作二分选择不会丢失目标，且反查终止；[FastTranslator030](FastTranslator030.lean) 与 [FastPython030](FastPython030.lean) 给出全严格前段往返与展开定理。
