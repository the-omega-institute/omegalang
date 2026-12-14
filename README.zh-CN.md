# OmegaLang

[完整命令、输入语法与核验范围](README.md) · [八槽转移](examples/fire.omega)

在仓库根运行 `./verify.sh`。需要 Rust 2024、Cargo、GCC、curl、tar 和 sha256sum。程序构建固定版本的 MM0 工具，在每个样例函数上执行 5,000 次差分，再用 L0 候选与 mm0-c 交叉核验。使用 `--workspace` 时从当前目录读取 `workspace.omega`。

编译器按标量槽位建立 SSA，检查每个加法的上溢边界和每个减法的精确性。MM0 轨迹证书记录给定见证的条件转换。`_witness` 和 `_sound` 是轨迹首末两步的标签，无法据此推导对所有输入成立的契约。Verus 覆盖 `src/limits.rs` 中的算术、区间、循环和逐文字扫描函数，以及 `src/column.rs` 中的线路编号。其余翻译与外部调用按行为测试和实际差分核验。

[分词程序](bootstrap/tokens.omega) 的 `advance` 同时返回下一状态、字节位置、词元起点和处理动作。比如读取 `abc,` 时，先交出 `abc`，位置仍停在逗号上，下一步才处理逗号。需要继续扫描时，`ascii_run` 用 `fold` 逐块处理 8 个字节，在第一个分隔符、状态变化或非 ASCII 字节前停下。剩余不足 8 个字节时逐字符处理。测试覆盖三种状态和每个位置的 256 种字节。Rust 负责外层循环、提供 UTF-8 字符长度和空白标记、检查范围和嵌套、存放词元和报错。

[字符串规则](bootstrap/text.omega) 识别引号、转义和十六进制数字，校验 UTF-16 代理对并计算 Unicode 码点。Rust 负责逐字节调用、把码点写成 UTF-8 并检查解码后最多 128 字节。词元引用源码中的原文，字符串还保存解码结果。`byte` 直接读取这些字节。

## 位宽

例如 `type Byte = Nat[8]` 声明 8 位别名。`U64`、`Nat`、`Reg` 是内置类型名，不能用作别名，即使声明后没有使用也会报错。[生成的类型规则](bootstrap/expr.omega) 识别完整拼写和参数形式。Rust 负责读取数值、替换位宽参数、查找当前模块中的别名。

若算术或结果检查无法通过，编译器先复算已有输入。例如 `x=255` 满足前提且 `x+1` 超出 8 位时，直接报告该反例。已有输入无法证明错误时，才请求解器寻找反例。

一个 `Nat[B]` 可以声明 1 至 4096 位，实际编译还受运算节点数和电路容量限制。超过 64 位时，输入和见证按每组 64 位写成数组，低位在前。例如 `Nat[128]` 的 `[18446744073709551615, 0]` 加 1 得到 `[0, 1]`。输入高于 B 位的部分必须清零。加减时逐组传递进位和借位，任何中间结果超出 B 位都会被拒绝，即使后来丢弃。

相等检查覆盖所有位。比较大小时请明确写出要比较的那一组，例如 `x[1] <= 0`。暂不支持直接比较两个大整数的大小或对大整数使用 `select`。数字字面量限 64 位，参与大整数加减时高位补零。

用 `[x, x + 1]` 按顺序构造寄存器，可赋给局部变量、传参或返回。各槽须是同一位宽的单字标量，常量必须放得下。例如 `return [p[1], p[0]];` 将两个槽交换。即使调用方只读第一槽，其他槽的计算也会检查。圆括号和方括号合计最多嵌套 64 层。

`Reg[K,B]` 仍有 1 至 64 个独立的槽，每槽 1 至 64 位，槽间不能进位或借位。`U64` 和 `Reg[K]` 默认每槽 64 位。

运算两边的类型位宽必须一致。常量跟随另一边的位宽，纯常量运算采用函数声明的返回位宽。每一项实际执行的运算都要在范围内，未使用的中间结果也一样。输入位宽用于过滤，计算结果的位宽需要证明。把下面的 254 改成 255，就会出现 8 位溢出。

```text
fn inc(x: Nat[8]) -> Nat[8]
    witness(x=1) requires x <= 254 ensures result == x + 1
{ return x + 1; }
```

## 位宽模板

```text
@instantiate(B = [8,16])
fn<const B: usize> reflect(x: Nat[B], span: Nat[B]) -> Nat[B]
    witness(x=3,span=10)
    requires x <= span
    ensures result == span - x
{
    return span - x;
}
```

按列表顺序生成 `reflect_b8` 和 `reflect_b16`。每个实例有自己的 Rust 入口、见证和 MM0 声明，启用 `--finite` 后各有一份电路证明。同模块后面的函数可以用相同位宽的参数调用 `reflect_b8(x,span)`。任一实例失败，整个构建停止。

每个模板有一个局部常量参数，必须在 `Nat[B]` 或 `Reg[K,B]` 里指定位宽，也可以在函数体、见证和契约中作为数值使用。实例位宽须符合所有用到该参数的类型，列表和导出名都不能重复。每次展开的函数签名和函数体都计入共享的词元和 SSA 上限。每份证明只覆盖对应实例的输入范围。

## 函数签名

单值函数用 `result`。返回 `(bool, T)` 时，`result.0` 表示成功或失败，两个分支都用 `result.1` 取值。见证输入按参数顺序给出。单字自然数直接写数字，寄存器和多字自然数用方括号列出每一个字。即使只有一个槽，`Reg[1]` 也要写成 `[1]` 这样的列表。见[分数转移示例](examples/fire.omega)。

[生成的规则](bootstrap/expr.omega) 决定是否继续读取参数、见证使用何种分隔符和怎样读取结果。[Verus](src/column.rs) 检查这些决定。Rust 仍负责消费词元、查找名字和构造函数。

## 函数调用

在同一个模块中，可以调用前面定义的直线函数。例如 `inc(x)` 只接受不超过 10 的输入，返回 x+1，那么 `inc(inc(x))` 的输入最多是 9。实参按顺序计算，标量与单槽寄存器是两种类型。编译器复用相同的运算，保留未使用的计算，每个函数最多记录 4,096 条不同的调用约束。

普通函数的函数体和结果契约、带条件函数的成功分支均可调用。前置条件、分支条件、备用分支和循环体不支持调用。递归、向后引用和跨模块调用会报错。调用方要能用已有条件或计算出的上界证明实参符合限制。编译器无法证明时会拒绝。电路会检查调用时的越界情况，生成证明时可以按实参的选择条件分支。

## 连续输入

单函数使用 `build FILE --finite --replay=rows.json`。文件是非空 JSON 二维数组，最多 8 MiB。每行按参数顺序传入无符号 64 位字，低字在前。例如 `[[1,2],[13,28]]` 调用双字输入的函数两次。每行额外比较解释器、电路和原生结果，报告用 `replayed` 记录行数。普通差分采样照常执行。任一行失败都停止发布。

每 256 行一组。`replay/0`、`replay/256` 等目录分别包含 `target.mm0`、`proof.mm1`、`proof.mmb`。定理按全局行号命名，如 `replay256_sound`。每组仍受 4,072 条转换及文件容量限制。使用方核对预期输入和各组之间的连续性。

## 无循环函数的全输入核验

在构建命令中加 `--finite`，编译器会额外为每个函数生成 `finite/<函数名>.ocirc`、`.witness` 和 `.lrat`。请指定新的输出目录，已有 `finite/` 时构建会退出，避免混用旧证书。每个输入槽位占 64 位，按参数顺序排列，低位在前。

以 `add` 为例，输入共 128 位。过滤电路要求两个参数都不超过 100。违规电路检查每个实际执行的中间步骤是否溢出、减法是否借位、分支和返回值是否符合契约。L0 用具体见证检查过滤条件，再从电路重建子句，逐步核验 LRAT 证明，从而排除所有满足条件且违规的输入。遇到循环、线路编号用尽或无法生成证明时，构建失败。

`report.json` 中各函数的 `finite` 字段列出文件前缀、输入位宽、分支与输出线路。L0 只核验电路本身。源码与电路的对应关系需要下游固定版本及摘要。编译器还对每组差分输入比对电路、整数解释器和原生 Rust 的分支与结果，这些样本无法证明整个编译器正确。

## 核验子电路替换

`decimal_append` 中的 `n + n` 等三次倍增会把同一条线送入异或门的两个输入。启用 `--finite` 时，编译器保留原始 OC01，把这类异或替换成常假，并保留仍有其他用途的共享门。没有匹配的函数仍生成原来的三份文件。

L0 在前提恒真的一位电路上验证规则，再逐门核对 OS01 中的映射、每处接线和两张图的前提与违规输出。编译器用核验后的线号映射更新两个分支的输出、分支标志和证明目标，缺少映射时停止。替换后的电路还要单独通过见证和 LRAT 验收。

```sh
target/release/omegalang build bootstrap/tokens.omega --finite --out-dir=target/tokens
p=target/tokens/finite
omegamm0-cli substitute --before "$p/decimal_append.before.ocirc" \
    --after "$p/decimal_append.ocirc" --map "$p/decimal_append.os01" \
    --lemma "$p/xor-self" \
    --sha256 f2010765e971d00a551ecb2e5417fbd37fce2a55d24980df5002f7f0a5c2f5ae
omegamm0-cli finite --circuit "$p/decimal_append.ocirc" \
    --witness "$p/decimal_append.witness" --lrat "$p/decimal_append.lrat"
```

上述摘要固定了 `xor-self.ocirc` 规则。使用方还须独立核对原图和原出口。可用 `report.json` 中 `finite.substitution.before` 的原出口线号对照转换结果。两个 CLI 命令均不认证这份 JSON 和源码翻译。

本例 192 处替换使门数从 4,308 降到 3,911。保存原图、映射和共享规则多用 27,855 字节。由于 LRAT 同时缩短，计入这些材料后，有限证明文件合计从 327,166 降到 289,325 字节。这些数字不含 JSON，仅对应本例。

## 见证与有限循环

[倒数循环](examples/countdown.omega) 缺省的见证由 Bitwuzla 搜索。每次查询限时 200 ms，模型需经编译器复算，选定的输入保存在 `report.json`。在 PATH 放入 bitwuzla，或由验证脚本下载发行包、核对摘要并使用 unzip 解压。局部检查失败后，只有复现错误的候选才会报告 `COUNTEREXAMPLE`。求解器找不到反例时仍保留原有证明缺口。

目前支持一个 U64 参数的递减循环，输入上界不超过 1024，且初值必须满足不变量。循环体每次减去正整数常量，守卫保证不下溢，退出后检查结果上界。证明记录见证输入的每一步转换和退出守卫。

## 首次自举

`forall`、`exists` 和 `fold` 的下标必须使用新名称。例如 `forall j in 0..2 => x[j] <= j` 中，两个 `j` 都取当前位置，所以第一个槽的上限为 0，第二个槽为 1。下标不能与外层参数重名，离开范围后失效。

`fold(i in 0..3, n:U64=0 => n+n+x[i])` 按顺序读取三个槽。输入 `[1,2,3]` 时，`n` 依次为 1、4、11。次数固定在 1 至 64 之间，状态可以是标量或寄存器。两个局部名称不能重名或遮蔽已有变量。每步都展开为同一份 SSA 中的运算，受相同容量限制。即使后面覆盖了结果，仍会检查该步有无溢出。不支持嵌套或在量化范围内使用。

标量表达式 `select(a <= b, yes, no)` 按无符号比较选值，也支持 `==`。四个操作数均先求值，任何中间运算溢出都会被拒绝。静态上界取两个候选值上界的较大者。编译器判断分支，MM0 对见证输入核验 `b - a` 和选中值加零这两次算术转换。[词法规则](bootstrap/tokens.omega) 用它识别字节类别和最长复合运算符。

例如，函数体返回 `x+y`，合约写 `result==y+x` 也能通过。生成的 `operands` 规则同时比较每个操作数的来源和数值，复用首次出现的加法。[Verus](src/column.rs) 验证任意输入下完整的和保持不变，进位输入和输出字必须相同。减法和条件选择仍按原顺序匹配。这一步在翻译时完成，独立核验器检查翻译后的电路和具体轨迹。

[位列程序](bootstrap/column.omega) 处理算术和词元长度。[词法程序](bootstrap/tokens.omega) 控制分词、注释和复合运算符。[表达式程序](bootstrap/expr.omega) 选择解析动作、检查声明范围、推断字面量位宽、判断类型和槽数是否匹配，并决定何时复用计算结果。比如 `Nat[128]` 允许跨字进位，`Reg[2,64]` 分槽计算，二者不能混用。[三条 Verus 契约](src/column.rs) 独立描述这三类类型判断。生成的 `symbol` 规则判断名字能否登记、是否在可见范围内。函数只能调用同模块中更早声明的函数，导出名在整个工作区唯一。Verus 检查槽号和可见范围。Rust 仍负责按字符串查找槽号、存储值、读取字面量和检查数值。

位列程序还为取反、与、或、异或生成最多四步接线。[Verus](src/column.rs) 检查每一步只能读取输入或已有结果，并逐项核对布尔真值。相同信号做异或时保留四步接线，供内核复核等价替换。

生成的 `wire_key` 将与非门的两条输入线按编号排序。`wire_slot` 检查输入线已经存在，复用旧门或分配新线号。用完 65,535 号线后仍能复用旧门，新增会被拒绝。OC01 生成和 OS01 替换后的重建都使用这两条规则。`inverse` 决定取反时使用常量、已有反相线或新建两输入相同的与非门。Verus 检查这些决定。[Rust](src/finite.rs) 仍负责存储、查表和记录替换位置。证明假定查表返回的内容正确。

[输出程序](bootstrap/emit.omega) 生成 Rust 和 Verus 运算语句、操作数、MM0 位表达式和定理声明、定理名后缀以及 MM1 算术调用。比如 `byte(i,"AB")` 在位置 0 和 1 分别返回 65 和 66，越界返回 0。文本使用 JSON 引号和转义，解码后最多 128 个 UTF-8 字节，不能含零字节。每个 `@` 填入下一个参数，参数里的字符按原样保留。

生成的 `render_step` 决定何时复制一个字节、填入参数、结束或拒绝模板。Verus 检查这些判断和读取位置的范围。[多字运算程序](bootstrap/word.omega) 生成多字加减法。例如低 64 位计算 `0 - 1` 时，要向高位借 1，低位留下 `2^64 - 1`。Rust 先加 `2^64` 再减，Verus 用有符号整数表示差值。

`./verify.sh` 从[固定起点](https://github.com/the-omega-institute/omegalang/commit/bb09cc6b0acf85dd25dc980a71106d292531c8e6) 生成六个模块。随后在两个独立目录里，每次用上一代生成的模块和相同的手写文件重建编译器。对每个函数执行 5,000 组差分，核对生成的 Rust、MM0、MM1 和 MMB，再比较两代的报告、电路、见证和 LRAT。每份 MMB 都由 mm0-c 独立复核。扫描循环、部分解析和类型检查、函数外层结构、输出缓冲区及写入循环、证明步骤安排、电路存储和写入、工具调用仍有手写 Rust 代码。

`--emit-module` 会从同一份 SSA 生成带函数契约的 Rust 库 `module.rs` 和独立的 `driver.rs`。二进制入口先导入库中函数，再包含驱动文件。它与 `impl.rs` 使用相同的标准输入协议。Verus 验证生成函数及位列组合。

## 仓库工具

# Chrono Harness 仓库起点

[English](README.md)

点击 GitHub 的 **Use this template → Create a new repository**，创建并克隆你的仓库。安装 mise 后，在仓库根目录执行以下命令。

```sh
mise trust
mise run harness-setup
```

安装器查询 GitHub 发行时沿用显式 CI 凭据或本机 `gh` 的 github.com 登录。可运行 `gh auth status --hostname github.com` 核对。没有凭据时，公开查询共用 GitHub 的匿名配额。请勿把令牌写入模板答案或版本文件。

从 `main` 创建的仓库按模板记录的精确版本安装各正式组件。`dev` 分支使用组件预览版。安装时校验当前平台的 SHA-256。可用 Copier 为各工具分别保存正式版、测试版或精确标签，也可在单次安装时覆盖这些选择。[混合选版与单次覆盖示例](.chrono-harness/TEMPLATE.zh-CN.md#保存各工具的版本选择) · [默认工具发行进度](https://github.com/chrono-harness/chrono-harness-main/issues/15)

首次安装会从 origin 识别 GitHub 仓库与默认分支。运行 `mise current` 查看实际采用的版本。AI 打开根目录的 AGENTS.md 或 CLAUDE.md 即可阅读默认工作规则。

仓库的默认分支可以称为 `trunk` 等任意有效分支名。首次推送从事件读取默认分支。本地设置为该分支及 `dev`、`main` 生成区分大小写的原生过滤器。新仓以默认分支的无父提交为基线创建登记工作树，在第一张 PR 中提交生成的工作流和宿主答案，更改默认分支名后重新运行设置。普通 PR 检查固定合并提交，落地推送检查该事件的 before 和 after。

添加第一个业务文件时，在 [FILEMAP.json](.chrono-harness/FILEMAP.json) 登记它的路径、负责方和受影响的检查。可对照模板的 `.chrono-harness/verification/template_setup.rs`，按[文件登记说明](.chrono-harness/TEMPLATE.zh-CN.md#添加业务文件)把源码连到实际测试。

GitHub Actions 依赖默认每日检查。频率、更新范围和自动合并可按仓库调整。[设置或停用 Dependabot](.chrono-harness/TEMPLATE.zh-CN.md#依赖更新)

默认安装全部组件。工具选装、增补本仓指令和 Issue 路线图见[使用说明](.chrono-harness/TEMPLATE.zh-CN.md)。已有项目使用 [Copier 配方](https://github.com/chrono-harness/chrono-harness-copier)。组件清单和开发入口见 [Chrono Harness](https://github.com/chrono-harness/chrono-harness-main)。

模板维护者在功能 PR 中更新相应条款。可按稳定 ID 查阅依赖及已登记的版本记录。[chrono-harness-template 的产品规范](spec/catalog.json) · [版本与发布规范](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/versions.md)

语言选项保存在 Copier 答案中。首次设置并提交后，可按[切换项目语言](.chrono-harness/TEMPLATE.zh-CN.md#language)切换工作指南和贡献表单。

## 编译容量

[Cargo.toml](Cargo.toml) 固定了内核版本。`--genesis=PATH` 会检查指定文件与该版本内置的创世文件是否逐字节相同。

16 位源码位置允许 65,535 字节。词法扫描每次用生成的 `take` 检查并消费词元跨度。每次编译最多 4,096 个词元和 4,096 个标量算术节点，括号嵌套最多 64 层。内核声明表扣除 24 条创世符号后可用 4,072 条转换。每份 Rust、MM0、MM1 和 MMB 输出最多 8 MiB，相当于每个声明平均 2 KiB。报告和原生程序不受此文件上限约束。`CAPACITY` 位置从零开始。
