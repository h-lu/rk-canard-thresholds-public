# 定理 B 的本地核验

[论文与 Lean 声明对照](TheoremB.md) · [有限证书](TheoremBCertificate.md) · [证明入口](RKPilot/TheoremB.lean) · [普通导入回读](FiniteReadback.lean)

核验对象是 `RKPilot.Physical.theoremB`。基线提交为 `0ee7099f246346a5a0b8e58f1de9b0b7a3789557`。该提交也是原定理 A 的标签 `rk-theorem-a-lean-r51-verified` 所指的提交。工作位于本地分支 `research/rk-theorem-b-lean-r01-1212`。原定理 A、两份冻结命题、论文和原有计算资料均保留。

## 本次结果

[检查日志](verification-theorem-b.log) 保存各模块的复核结果、工具版本、实际输出和用时。[SHA-256 清单](verification-theorem-b.sha256) 用于核对源码、证书、脚本、说明和这份日志。

由空的本地对象目录重建，467 个模块全部通过严格编译和逐模块内核重放。普通导入的输出为

```text
RKPilot.Physical.theoremB : RKPilot.Physical.Statement
'RKPilot.Physical.theoremB' depends on axioms: [propext, Classical.choice, Quot.sound]
```

单独的声明审计输出为 `Checked 9850 declarations from 467 local modules`。用普通导入另行检查了论文对照用到的 72 个声明。新构建与开发构建的 1,401 个本地对象文件逐字节相同。重编两个 LeanCert 区间模块后，独立导出的原命题及完整定理也分别与此前导出的相应文件逐字节一致。

完整导出在移除 `LEAN_PATH` 后通过了以下三次检查。每项使用同一份 `theorem.ndjson`，前一项退出后才启动下一项。

| 环节 | 实际结果 | 耗时 | 峰值常驻内存 |
|---|---|---:|---:|
| 源码严格构建、逐模块重放及审计 | 467 个模块通过，进程正常退出 | 3,650 秒 | 6,496,460 KiB |
| `leanchecker --from-export` | `Lean default kernel accepts the solution` | 713.9 秒 | 4,289,140 KiB |
| `lean4lean --import` | `checked 58721 declarations` | 853.0 秒 | 4,215,328 KiB |
| `nanoda_bin` | `Checked 61006 declarations with no errors` | 880.3 秒 | 3,443,712 KiB |

本地审计按模块计数，包含私有辅助声明。后三项从最终定理出发，包含实际用到的外部库证明。检查器报告的数字口径不同。直接逐行读导出文件可数出 46,198 个定理、11,424 个定义、1,093 个归纳块、2 个不透明常量、4 条商类型记录及 3 个公理。归纳块各算一条时总计 58,724 条，按类型、构造子和递归原理分别展开时共 61,006 条。日志保留了计数程序和两种检查器的原始报告。

另行重放的两项证书拒绝测试全部通过。可选生成器复算的 90 个 Lean 文件与证明采用的文件逐字节相同。

| 核对对象 | 字节数 | SHA-256 |
|---|---:|---|
| `RKPilot/StatementB.lean` | 14,333 | `03854749dc33a1ed015db65a9f02e80b4fe247385541c7d60211778f91fb9f99` |
| `statement.ndjson` | 74,201,645 | `18b27c8a8f4d089f1c33009c25d2c955a543b77695d7bf1fdfc4067758e43bf2` |
| `theorem.ndjson` | 538,432,690 | `feb199503018d1a053454e662dddcd078b14b3e77d13f2977e25a125b96f5235` |
| `theorem-b.ndjson.zst` | 71,010,721 | `413261a553618f5ee8e74535ebb7cc526ffe880941a71f7def56ee0c4fb0e4d2` |

在原研究树另行执行 `sha256sum --check --quiet SHA256SUMS`、`sha256sum --check --quiet certificate.sha256` 和 `python3 -B verify_statements.py`。77 项论文文件散列、38 项原证书文件散列，以及 36 条命题、22 组公式、2 项选择和 1 份清单的指纹均通过。这个原件核对独立于 Lean 证明。下述精简源码包只收录直接相关的三份论文源码，未复制整套论文归档。

## 复验命令

在仓库根目录执行。需要 Linux、Bash、Git、GNU coreutils、Python 3.10 或更高版本、[固定 Lean 工具链](lean-toolchain) 和 [清单](lake-manifest.json) 对应的已构建外部依赖。默认从 `formalization/.lake/packages` 读取依赖。若共享另一份按该清单准备的包目录，先将 `RK_PILOT` 设为包含 `.lake/packages` 的目录的绝对路径。脚本核对各包的 Git 提交及已跟踪文件，只写新建的临时核验目录。导出复核使用本次工具链目录中的 `leanexport`、`leanchecker` 和 `lean4lean`。

```sh
(cd formalization && sha256sum --check --quiet verification-theorem-b.sha256)
python3 -B formalization/check-theorem-b-export.py --nanoda
```

`--nanoda` 启用工具链内另一个用 Rust 实现的检查器。如省略该选项，仍会运行 Lean 内核和 `lean4lean` 的完整复核。

如需分开执行，先运行第一个脚本。它会在首行输出 `Verification directory` 和新目录的路径。第二个脚本传入该目录时复用本次重编结果。

```sh
set -euo pipefail
log=$(mktemp)
bash formalization/check-theorem-b.sh | tee "$log"
build=$(sed -n '1s/^Verification directory //p' "$log")
python3 -B formalization/check-theorem-b-export.py --nanoda "$build"
```

[可选证书再生成](generate-theorem-b.py) 单独使用 python-flint。标准 Lean 核验不调用它。

```sh
python3 -B formalization/generate-theorem-b.py
```

## 严格构建和内核复核的范围

1. [check-theorem-b.sh](check-theorem-b.sh) 核对 Lean 4.36.0 的编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` 及项目清单。mathlib 版本为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，LeanCert 版本为 `9a8e32901dc4606b6cfc5769fc35a6801a5662a6`。脚本读取 `FiniteReadback` 的本地导入闭包，按依赖顺序复制源码到临时目录，使用新的空对象目录。原项目的 `.lake/build` 不在核验路径中。
2. 本地闭包包括六个原有模块 `Physical`、`StatementA`、`StatementB`、`Scalar`、`Enclosure`、`Cell`，[Finite](RKPilot/Finite/) 中的 459 个模块、`RKPilot.TheoremB` 和 `FiniteReadback`，共 467 个。各模块使用 `lean -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 构建，并由独立进程 `leanchecker --verbose` 在其导入环境中重放。两个直接或间接导入的 LeanCert 区间模块也单独重放。
3. [回读](FiniteReadback.lean) 只用普通 `import`。[额外审计](check-theorem-b.sh#L65) 另生成 `Audit.lean`，用 `import all` 枚举私有和自动生成声明。它要求入口为定理，类型表达式恰等于 ``mkConst `RKPilot.Physical.Statement``，没有额外量词或前提。它拒绝本地公理，对每个声明运行 `collectAxioms`，只容许 `propext`、`Classical.choice`、`Quot.sound`。最后分别核对临时副本和工作树源码的散列。
4. [check-theorem-b-export.py](check-theorem-b-export.py) 在独立目录用相同严格参数重编并重放 `LeanCert.Core.Interval` 和 `LeanCert.Core.IntervalRat.Basic`。[CompareBImports](CompareBImports.lean) 在公开、服务器和私有三层分别核对导入、模块标志、常量名及 `ConstantInfo`。重编与缓存的原始文件字节存在差异，三层声明内容均相同，最完整一层分别有 11、160 个声明。导出时采用重编的依赖。
5. `leanexport RKPilot.StatementB -- RKPilot.Physical.Statement` 单独导出原命题。`leanexport RKPilot.TheoremB -- RKPilot.Physical.theoremB` 只导出最终定理及其传递依赖。脚本逐字节检查前一份文件是后一份的前缀，在原命题导出中核对 83 个具名定义，包括原物理场、三阶段表、两个首次截面谓词、选根和参数盒。再核对末项的声明名、类型及公理白名单，并在证明依赖中查找 250 个关键定理。其中包含 8 个表检验、96 个阶段检验、32 个图检验及 7 个低阶攻击参数列表检验。检查范围限定在这份证明所需的对象，没有对整个 mathlib 做全库遍历。
6. 移除 `LEAN_PATH` 后，依次运行 `leanchecker --from-export theorem.ndjson` 和 `lean4lean --import theorem.ndjson`。两者从导出项检查证明，包括定理实际使用的库证明。前者使用 Lean 内核。后者使用 Lean 编写的另一套类型检查器。用导出格式可以避开 `lean4lean` 直接读取这版 `.olean` 时的文件头不兼容问题。脚本每次只运行一个工具，在 Linux 下监测这两次检查各自的常驻内存，超过 6 GiB 时终止并报告失败。在启用 `--nanoda` 时，脚本最后将同一份证明交给 `nanoda_bin`，内存限制相同。配置明确列出三个允许的公理，其余公理一律报错。该配置随导出文件写入临时核验目录。
7. [独立回归测试](CertificateBReadback.lean) 以普通导入取得实际证书，检查原始数据、仅一个系数变号的情形，以及步次数越界的情形。`flipped_passes_size`、`flipped_fails_stage` 证明变号后的大小检验通过，阶段残差检验失败。`degree_rejected` 证明次数越界的表未通过有效性检验。两项拒绝结果都是 Lean 中的布尔等式证明，测试文件再由 `leanchecker` 重放。

## 如何直接复核导出项

本地另附 `formalization/.lake/theorem-b/rk-theorem-b-lean.tar.gz` 源码包和 `formalization/.lake/theorem-b/theorem-b.ndjson.zst` 证明导出。源码包按仓库目录结构保存本次证明的导入闭包、具体证书、依赖清单、脚本、文档、核验记录与相关三份论文源码，不包含已编译的外部包。可在解压后指定上述 `RK_PILOT` 目录重建。两个压缩文件的散列收在同目录的 `SHA256SUMS`。可用 `(cd formalization/.lake/theorem-b && sha256sum -c SHA256SUMS)` 核对。

如果只需要对已有导出项复核，以下命令无需 mathlib 或 LeanCert 的缓存。请在仓库根目录运行，需要 `zstd` 和上述工具链。这一步使用上表对应的导出文件，源文件到证明项的一致性由完整构建另行核对。

```sh
set -euo pipefail
cd formalization
export ELAN_TOOLCHAIN="$(cat lean-toolchain)" LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1
unset LEAN_PATH
bin="$(lean --print-prefix)/bin"
test "$(lean --githash)" = 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
proof=$(mktemp -d)/theorem.ndjson
zstd -qdc .lake/theorem-b/theorem-b.ndjson.zst > "$proof"
echo "feb199503018d1a053454e662dddcd078b14b3e77d13f2977e25a125b96f5235  $proof" | sha256sum -c -
"$bin/leanchecker" --from-export "$proof"
"$bin/lean4lean" --import "$proof"
```

## 补充的分项检查

另用 `con-ron --verified --jobs=1` 检查冻结命题与下列 12 条声明。该次检查接受 50,015 个声明，导出文件的 SHA-256 是 `4cf37d6645cb84c9a70303e8e2c8a889b8de41d79798964ca6fb68a3055a867f`。这些声明包括原物理截面实现、正则性、右迹和截断，以及计数和证书检查器的若干引理。这里未包含完整整数残差计算和最终定理。

从仓库根目录另开 Bash，令 `build` 为前述完整构建的临时核验目录，执行

```bash
set -euo pipefail
cd formalization
export ELAN_TOOLCHAIN="$(cat lean-toolchain)" LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1
export LEAN_PATH="$build/objects:$(cat "$build/external")"
bin="$(lean --print-prefix)/bin"
names=(physical_realization physical_section_regularity physical_trace_law step_cutoff
       Scan.Region.count Scan.Region.through_slow Scan.Region.face Scan.Region.marked
       Pack.verify Pack.Limit.check Pack.Book.fits Inner.Focus.Panel.scaled_eq)
targets=(RKPilot.Physical.Statement)
for name in "${names[@]}"; do
  targets+=("RKPilot.Physical.Finite.$name")
done
part=$(mktemp -d)/structural.ndjson
"$bin/leanexport" RKPilot.TheoremB -- "${targets[@]}" > "$part"
echo "4cf37d6645cb84c9a70303e8e2c8a889b8de41d79798964ca6fb68a3055a867f  $part" | sha256sum -c -
unset LEAN_PATH
"$bin/con-ron" --verified --jobs=1 --progress=500 "$part"
```

开发时试跑 `con-ron`，原有的一次自动改写使它在 `Panel.scaled_eq` 耗尽归约步数。改用显式的等式组合后，上面的分项检查包含并通过了这条引理。查表与常数项的证明也先抽象出有限集或投影，再代入具体数据，以控制内核归约的内存。更大范围的 `con-ron` 试跑触及内存保护，未取得整定理的通过结果。此项额外检查的范围与完整证明的复核分开记录。

对具体整数计算，另单独导出第一阶段残差的第 0 组 `F0_0`。`con-ron` 在同一验证模式下接受 6,278 个声明。仅这一组连同依赖就耗时约 45 分钟。该数字与上面分项检查的声明数有重复，不能相加。若要复验，在上一代码块的同一 Bash 环境中执行

```bash
export LEAN_PATH="$build/objects:$(cat "$build/external")"
sample=$(mktemp -d)/stage-faster.ndjson
"$bin/leanexport" RKPilot.Finite.Certificate.StageF0Part0 -- \
  RKPilot.Physical.Finite.Pack.Certificate.F0_0 > "$sample"
echo "f5ce450b99eab54ee6d832d1974735f6012b6cba55a3d79bc2e9224520c9088f  $sample" | sha256sum -c -
unset LEAN_PATH
"$bin/con-ron" --verified --jobs=1 --progress=500 "$sample"
```

