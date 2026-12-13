# Start a Chrono Harness repository

[简体中文](README.zh-CN.md)

Choose **Use this template → Create a new repository** on GitHub, clone your new repository and install mise. From the repository root, run:

```sh
mise trust
mise run harness-setup
```

When setup needs GitHub release metadata, it uses the supplied CI credentials or your existing `gh` login for github.com. Check it with `gh auth status --hostname github.com`. Without credentials, public queries share GitHub's anonymous rate limit. Keep tokens out of template answers and version files.

Setup reads the GitHub repository and default branch from `origin`. Run `mise current` to see the installed tools. Open `AGENTS.md` or `CLAUDE.md` for this project's working instructions. The project starts in English. You can [switch the generated guides and GitHub forms to Simplified Chinese](.chrono-harness/TEMPLATE.md#language).

The template's `main` branch pins each component to a specific stable release. Its `dev` branch installs previews. Setup verifies the SHA-256 for your platform. You can also save a different channel or an exact version per tool. [Version selection](.chrono-harness/TEMPLATE.md#tool-versions) · [Component release roadmap](https://github.com/chrono-harness/chrono-harness-main/issues/15)

A host can use a default branch such as `trunk`. The initial push reads the default branch from the GitHub event. Local setup generates case-sensitive branch filters for that branch, `dev` and `main`. On a new repository, start the registered worktree from the parentless default-branch commit and submit the generated workflow and host answers in its first pull request. Rerun setup after renaming the default branch. Pull requests check their merge commit. Landed pushes check the event's before and after commits.

When adding your first source file, register its path, owner and affected checks in [FILEMAP.json](.chrono-harness/FILEMAP.json). Follow the example of `.chrono-harness/verification/template_setup.rs` in the [file registration guide](.chrono-harness/TEMPLATE.md#project-files).

GitHub Actions dependencies receive daily update checks. [Configure Dependabot](.chrono-harness/TEMPLATE.md#dependency-updates)

All components are selected by default. See the [template guide](.chrono-harness/TEMPLATE.md) for installation, local rules and the issue roadmap. Existing projects can use the [Copier template](https://github.com/chrono-harness/chrono-harness-copier). [Component index](https://github.com/chrono-harness/chrono-harness-main)

Template maintainers update affected requirements in feature PRs. Find dependencies and release records by stable ID in the [product specification](spec/catalog.json) and [version policy](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/versions.md).
