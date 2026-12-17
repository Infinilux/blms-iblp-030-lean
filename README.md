# Lean 4：基本 Laver 矩阵与原版无限基本 Laver 图案的 030 严格前段

固定 Lean 4.19.0（发布提交 6caaee842e94），只需要 Lean 自带的 Std，不需要 Mathlib。在此目录运行 `sh verify.sh`；也可用 `LEAN=/path/to/lean sh verify.sh`。附 `verify.log`（源码逐个编译，列出 `#print axioms`）和 `replay.log`（原始引擎的有限对照，独立于形式化）。没有 `sorry`、自定义公理或 `sorryAx`。

## 已证明

- **实际坐标编码。** `Bridge030.depth_inverse` 证明有效深度列解码与编码互逆；`NativeScan030.scan_project` 从整个兼容活父链表恢复每行真实选点和末态活路径，不单验一列。中间物理点的恢复见 `NativePairs030.reconstruct_paired_segments` / `recover_whole_point_row`；`Bridge030.inferred_step_correct` 恢复原步长。这里“兼容”指实际选点位于正确的活父链且来源边连续，不含任意语法字符串。
- **比较。** `OrderTrace030.original_row_number_order` 对所有这种整表证明原版原始比较键（保留物理行号）与投影矩阵字典序一致。这一步由首个不同的活父链列推得，不是声明外部比较公理。
- **标准域与星号。** `Bridge030.rooted_comparable` 只用有限历史、只改尾列、字面兄弟前缀和严格下降，不用预设良序。它推出 `reachable_mask_unique`（同根且原始比较键相同的行列表逐行完全相同，包括原始星号）和 `strict_key_iff_reach`（严格字典序当且仅当非空真下降）。`BlockForm.suffix_nested` / `asNumbered` 从只接完整复制块、第 1 项取首行的形式推出兄弟前缀、只改尾、零项截尾。需要另转译“实际扫描形成这种块”及其严格下降。
- **单独处理真实起点的例外复制。** `Bridge030.project_base030` 算出原版 (1,0)1(2,1,0)1(3,2,1,0)2(4,3,2)1(5,4,3,2)2(6,5,4)1 的投影为 (0)(1,1)(2,1)(3,3)(4,3)(5,5)。`Concrete030.root_suffix_all` 对第一个上界复制给出原版（原行、星号和步长）及矩阵家族的显式数学模型，证明所有下标的投影一致，不是前几项外推。另实际核对两个固定原始引擎的下标 0 到 24，共 2,702 列。
- **全域合成。** 如果两套带下标的规则在真正可达态满足逐步投影一致、根对应、比较一致，则 `ComparisonKit.forward_path` 和 `lift_path` 推出两个方向的全体真实路径对应，`translate_inverse`、`inverse_translate`、`translate_order` 给严格前段的精确双向逆与保序反射。反向在这里是由唯一存在所得的数学函数，不是 Python 或 JavaScript 的搜索器验证。

## 尚未证明哪一步

没有把实际 `BLMS-iBLP-030-NER.js` 的 `expand` / `nativeStep` 控制流全部翻成 Lean，也没有把原论文附录 A–C 的彩色父链和有效等宽补全不变量全部机械化。因此，并未实例化全域合成的 `sync`：在任意**实际可达**原版表，从第 2 次开始的普通复制，须证明每个非末配对边中原来的合法星号恰好供应矩阵所需的整段 `cap=len`，前块 `prev` 搬的是同一个族底，最后家族长度完全一致；还须把这些分支与两个实际程序连接起来。这里逐列选点、块前缀论证、起始根显式模型、完整历史提升都已分开证明，不将未完成的逐步引擎定理假定成既成事实。

`replay.py LEAN ENGINE_DIR [N]` 可重跑根对照（默认 N=24）；ENGINE_DIR 下需要用户附件的 `BLMS-v0.4.ne-rewritten.js`，及早先转换器用 `install-native` 下载的固定 `iblp_original.py`。原版源码固定为 `hzyhhzy/laver-table-results` 提交 `d736642700645d84b608f9cf264a91f80889d543`。

## 普通展开的进一步机械化

- `NativeAddress030.nativeAddress_strict` 和 `RawTransport030.project_block_move`：证明原版裸地址的单调性，以及在已核对的活父路径与入口对齐下，完整实际选点的搬运，无须假定全部点映为同一个偏移。
- `OrdinaryTail030` 核对非根的一类二点家族；`NonRoot030.nonroot_all_indices` 覆盖 030[1][1][1]；`OrdinaryLong030.ordinary_all_indices` 覆盖 030[1][1] 的真正非末配对及五行整块。这两支各自的全部下标是符号证明，另以原版 Python 和矩阵 JavaScript 各对 0 至 40 下标复验，共 82 条。
- `OrdinaryCentral030`：原版末边向后删与矩阵顺序写列的投影一致（普通类和中型类）；活父链上的原版追溯宽度精确等于矩阵深度差。正宽甚至带红星的真实例另外见有限复验记录；未当作全域证明。
- `NativeStar030` 与 `SupportBridge030`：精确原版星号追溯及固定旧底行排除，原版中央间隙的确切地址序列。若原版扫描已验证上点接在旧真家族**最后**成员，且像家族最后成员在当前活父链内，则 `branch_width_and_live_cap` 同时推出原版追溯宽度与矩阵实际可选地址完全一致。中间地址全部在活路径是定理，不再逐个假定。

仍缺的最小整套程序桥接：对任意真实到达的普通扫描状态，证明两个源码确实保持同一族底地址与活路径；尤其每个红星高底因子的重新接父、标记守卫和宽度记录都满足上述机械化前提。不可由上述局部结果宣称实际两个展开器的全域同步已经过 Lean；形式定理与复验日志分开。

`replay-ordinary.py LEAN ENGINE_DIR [N]` 及 `replay-positive-width.py ENGINE_DIR` 为独立复验。复验目录假定与 `verify.sh` 同级已有 .olean；可临时用 `LEAN_PATH=. lean -o Bridge030.olean Bridge030.lean`（及按 verify.sh 顺序编译所需模块）生成。仓库不分发外部 Python 原源码和所提供的 JavaScript 文件。
