# BLMS v0.4 与 iBLP：I[0][3][0] 前的互译

**Lean 4.33.1，标准库。** 查看 [Translator030.lean](Translator030.lean) 的 `strict_isomorphism`。两个定义域分别从各自的极限生成，未把任一侧的标准式定义成另一侧的像。

界点为

~~~text
iBLP: I[0][3][0]
BLMS: Limit[3][2][2][3][0] = (0)(1,1)(2,1)(3,3)(4,3)(5,5)
~~~

严格前段不含界点。`endpoint` 另证从两边界点起，任意有限串同下标展开都交换。`closed_unique` 说明含界点时，每个标准矩阵仍唯一对应一张完整的 iBLP 表。这里的表相等比较所有点、步长和星号，不只是短键相等。

## 主结论

- `Translator030.forward` 与 `backward` 在两个严格标准前段上互为双逆，且保持并反映严格字典序。
- `Translator030.forward_step`、`backward_step` 对每个自然数下标成立；`strict_isomorphism` 同时给出任意有限下标串的两个方向。没有行数、路径深度、最大下标假设。
- `Translator030.matrix_wellFounded` 将严格前段的良基性传递到 BLMS。不声称整个 BLMS 良序，也不由此给某形式理论定标。
- `InverseCodec030.inverse` 是可执行的逆函数。它逐轮同时增大路径长度与下标的有限上界，只在真展开得到所求矩阵时返回那张完整表。在标准域内证明终止，但大输入可能极慢。这是正确性参考实现，和 NER 优化搜索的代码不同。

## 两套规则与证据边界

1. iBLP 取 [hzyhhzy/laver-table-results 的 IBLP030.lean](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean) 中的数学 **DEN2 `IBLP.op`**，即首个正下标只保留首个新行，之后是完整块。固定提交 `d736642700645d84b608f9cf264a91f80889d543`，源文件 SHA-256 为 `28b8869f9dbaaa5b11a345910c929b152cf422ac64396d96023313d407ccc146`。
2. `strengthen.py` 复用并加强上游证明，将它分为 12 个模块，记录每个可达态的父链、严格中间点、已完成族宽和可见选点。脚本验证原始源文件和生成文件的 SHA-256；原始操作、入口、比较键所在的 `PullRaw.lean` 与上游文件对应前缀逐字节一致。加强的是证明所携带的不变量，非源操作。
3. BLMS 由 [MatrixProgram030.lean](MatrixProgram030.lean) 和 [MatrixOperation030.lean](MatrixOperation030.lean) 独立定义，对应附件 v0.4 的自然数数学规则。先把矩阵列读成选点表，再由父链解配对点，以前一块映射和当块已写的族底定位，按深度差计算宽度，执行存活检查、补列判定和逐成员写入。核心运算不读取 iBLP 的星号、行或展开结果。程序将无效输入上的失败分支全化为保留旧真前缀；`matrix_tree_pairs` 与 `fs_matrix` 说明互译域内无需该错误回退。
4. 本证明不解释 Python、TypeScript 或浏览器虚拟机，也不声称它们对任意大输入都会执行完或逐位相同。尤其[原 Python 的 _tr](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/code/iblp_original.py#L78-L89) 有 200000 项截断，[上游反例](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/ordinary/deep-case.zh-CN.md#L4-L52) 位于此严格前段内。凡提及 Python、附件 JS、NER 算法的执行结果，都是独立有限回归，不是形式化结论。不能把数学规则定理改读成无条件的原 Python 运行时定理。

## 复验

需要 Lean 4.33.1、Python 3、Bash、GNU coreutils、cmp。网络模式另需 curl，下载的唯一上游依赖已固定哈希。脚本用空临时目录编译，退出时清除中间文件，不读取历史 olean。

~~~sh
bash verify.sh | tee my-verify.log
# 离线复验：显式给出已下载的上游文件和 Lean 4.33.1 路径
IBLP030_SOURCE=/absolute/path/IBLP030.lean LEAN=/absolute/path/lean bash verify.sh
~~~

导出的编译日志 [verify.log](verify.log) 给出主定理类型和 `#print axioms`。主定理仅依赖 `propext`、`Classical.choice`、`Quot.sound`。回放例子见 [EvalCodec030.lean](EvalCodec030.lean)，例如 `030[2]` 的逆结果末行恢复星号 6。

另可安装 Node，再提供原始附件和 Python 文件，用完全相同的编译产物做四方回归。未提供它们时，不影响主定理的复验。

~~~sh
RUN_REPLAY=1 PYTHON_IBLP=/absolute/path/iblp_original.py \
 BLMS_JS=/absolute/path/BLMS-v0.4.ne-rewritten.js bash verify.sh
~~~

`replay.py` 在调用两份原程序前检查文件 SHA-256，固定 95 条路径，逐项比较 BLMS 数字列、完整 iBLP 表与投影。[replay.log](replay.log) 为实际结果；该测试不是证明前提。

## 建议读法

| 模块 | 核查要点 |
|---|---|
| `IndexBridge`、`MatrixCodec030`、`TreeCodec030` | 真实行的形状、末项判断、栈序检查、物理父点和左右配对 |
| `PullStart`（生成）与 `JsOrdinary030` | 已处理族的完整父链可见；非末配对取足所需宽度，末配对的宽度等于写入行数 |
| `MatrixStep030`、`MatrixClosed030` | 对块数和块内源行分别归纳；每次读旧区、中区、已写区都取到正确位置；没有要丢弃或额外补写的缺额 |
| `MatrixOperation030` | 从真实数字矩阵经独立一步操作，回到逐列一致的数字矩阵 |
| `JsIndexSchedule030` | 将首项只写第一列就返回的策略对应到同一个数学展开 |
| `MatrixInitial030` | 从所有三角种子出发，任何标准项一旦不超过界点就已经在界点的真实展开树内 |
| `OrderCodec030`、`InverseCodec030` | 首差序比较、完整带星表唯一、可执行反查与终止 |
| `Translator030` | 互逆、保序、双向展开及严格前段良基性 |
