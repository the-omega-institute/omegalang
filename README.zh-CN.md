# OmegaLang

[完整命令、输入语法与核验范围](README.md) · [八槽转移](examples/fire.omega)

在仓库根运行 `./verify.sh`。需要 Rust 2024、Cargo、GCC、curl、tar 和 sha256sum。程序构建固定版本的 MM0 工具，在每个样例函数上执行 5,000 次差分，再用 L0 候选与 mm0-c 交叉核验。使用 `--workspace` 时从当前目录读取 `workspace.omega`。

编译器按标量槽位建立 SSA，检查每个加法的上溢边界和每个减法的精确性。MM0 轨迹证书记录给定见证的条件转换。`_witness` 和 `_sound` 是轨迹首末两步的标签，无法据此推导对所有输入成立的契约。Verus 覆盖 `src/limits.rs` 中的算术、区间、循环、线路编号和逐文字扫描函数。其余翻译与外部调用按行为测试和实际差分核验。

## 无循环函数的全输入核验

在构建命令中加 `--finite`，编译器会额外为每个函数生成 `finite/<函数名>.ocirc`、`.witness` 和 `.lrat`。请指定新的输出目录，已有 `finite/` 时构建会退出，避免混用旧证书。每个输入槽位占 64 位，按参数顺序排列，低位在前。

以 `add` 为例，输入共 128 位。过滤电路要求两个参数都不超过 100。违规电路检查每个实际执行的中间步骤是否溢出、减法是否借位、分支和返回值是否符合契约。L0 用具体见证检查过滤条件，再从电路重建子句，逐步核验 LRAT 证明，从而排除所有满足条件且违规的输入。遇到循环、线路编号用尽或无法生成证明时，构建失败。

`report.json` 中各函数的 `finite` 字段列出文件前缀、输入位宽、分支与输出线路。L0 只核验电路本身。源码与电路的对应关系需要下游固定版本及摘要。编译器还对每组差分输入比对电路、整数解释器和原生 Rust 的分支与结果，这些样本无法证明整个编译器正确。

## 见证与有限循环

[倒数循环](examples/countdown.omega) 缺省的见证由 Bitwuzla 搜索。每次查询限时 200 ms，模型需经编译器复算，选定的输入保存在 `report.json`。在 PATH 放入 bitwuzla，或由验证脚本下载发行包、核对摘要并使用 unzip 解压。局部检查失败后，只有复现错误的候选才会报告 `COUNTEREXAMPLE`。求解器找不到反例时仍保留原有证明缺口。

目前支持一个 U64 参数的递减循环，输入上界不超过 1024，且初值必须满足不变量。循环体每次减去正整数常量，守卫保证不下溢，退出后检查结果上界。证明记录见证输入的每一步转换和退出守卫。

## 首次自举

标量表达式 `select(a <= b, yes, no)` 按无符号比较选值，也支持 `==`。四个操作数均先求值，任何中间运算溢出都会被拒绝。静态上界取两个候选值上界的较大者。编译器判断分支，MM0 对见证输入核验 `b - a` 和选中值加零这两次算术转换。[词法规则](bootstrap/tokens.omega) 用它识别字节类别和最长复合运算符。

[位列程序](bootstrap/column.omega) 生成算术和词元跨度函数。[词法程序](bootstrap/tokens.omega) 生成分类器，实际用于标识符和数字起始判断、单字节分类、复合运算符和注释识别。测试用独立语法表穷举 256 个单字节和 16,777,216 种三字节组合。扫描循环、Unicode 处理、解析、类型检查、SSA 构建、后端和外部接口仍有手写代码。

`./verify.sh` 先构建[固定种子](https://github.com/the-omega-institute/omegalang/commit/1e36ff2247e981d9b84a8b660c38ac435db8861e)。它支持条件选择，使用上一版手写词法规则。种子生成两个模块。独立 Cargo 目录只从这次生成中取得两个模块，再结合手写源文件重建编译器。重建出的编译器再次编译两份源码，逐字节核对 Rust、MM0、MM1 和 MMB，并交给 mm0-c 复核证书。普通构建使用的 [算术模块](src/generated.rs) 和 [词法模块](src/generated_tokens.rs) 也须与重建结果一致。

`--emit-module` 会从同一份 SSA 生成带函数契约的 Rust 库 `module.rs` 和独立的 `driver.rs`。二进制入口先导入库中函数，再包含驱动文件。它与 `impl.rs` 使用相同的标准输入协议。Verus 验证五个生成函数及位列组合。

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

当前使用 [L0 开发候选](https://github.com/the-omega-institute/omegamm0/tree/aef5c5b0df8715e65a7efb58c7575f2c0154691e)。16 位源码位置允许 65,535 字节。词法扫描每次用生成的 `take` 检查并消费词元跨度。每次编译最多 4,096 个词元和 4,096 个标量算术节点，括号嵌套最多 64 层。内核声明表扣除 24 条创世符号后可用 4,072 条转换。每份 Rust、MM0、MM1 和 MMB 输出最多 8 MiB，相当于每个声明平均 2 KiB。报告和原生程序不受此文件上限约束。`CAPACITY` 位置从零开始。
