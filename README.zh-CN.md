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
