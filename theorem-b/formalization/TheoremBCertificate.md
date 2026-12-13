# 定理 B 的有限证书与误差传递

[定理 B](TheoremB.md) 需要对**实际匹配根之差**做全区间符号判断。计算密集的部分是确定一个低阶多项式的系数和七个残差的消去。Lean 用加权级数控制其余各项，再通过物理阶段方程和首次截面读数把界传给原根。所有引用的证明均在 `RKPilot.Physical.Finite` 下。

## 证书文件与再生成

[Certificate](RKPilot/Finite/Certificate/) 内含八份稀疏整数表、42 份阶段检验及六个汇总文件、32 份图方程检验及一个汇总文件，共 89 个 Lean 模块。[PackPartition](RKPilot/Finite/PackPartition.lean) 另存图方程的分组函数及其覆盖证明。

| 数据 | 非空行数 | 整数项数 |
|---|---:|---:|
| [W](RKPilot/Finite/Certificate/DataW.lean) | 221 | 5,347 |
| [B](RKPilot/Finite/Certificate/DataB.lean) | 125 | 429 |
| [F0](RKPilot/Finite/Certificate/DataF0.lean) | 197 | 9,601 |
| [F1](RKPilot/Finite/Certificate/DataF1.lean) | 197 | 8,538 |
| [F2](RKPilot/Finite/Certificate/DataF2.lean) | 197 | 9,725 |
| [U0](RKPilot/Finite/Certificate/DataU0.lean) | 191 | 8,499 |
| [U1](RKPilot/Finite/Certificate/DataU1.lean) | 191 | 7,595 |
| [U2](RKPilot/Finite/Certificate/DataU2.lean) | 191 | 8,628 |
| **合计** | **1,510** | **58,362** |

[可选生成器](generate-theorem-b.py) 用 python-flint 的有理系数多元多项式递推。它按 $X$ 次数从高到低解 $q'/2-2Xq+c=f$，更新图、攻击参数及三阶段量，缩放为整数后按行写入平衡树。从仓库根目录运行

```sh
python3 -B formalization/generate-theorem-b.py
```

默认在内存中再生成并逐字节核对上述 90 个文件。`--output 新目录` 可另存一份，目录必须尚不存在。此次核对使用 python-flint 0.9.0。Lean 构建直接读取仓库内的 Lean 证书。生成器、论文 `finite-certificate/` 的数据和任何外部数值判断都不充当证明前提。

## 其他有理区间界

入口、阶段和局部斜率的有理区间估计还使用 [Enclosure](RKPilot/Enclosure.lean) 的 `rk_enclose` 和 [FlowData](RKPilot/Finite/FlowData.lean) 的 `flow_bound`。它们由子表达式的区间成员证明逐层构造实数界，除法还需要分母区间与零分离的证明。LeanCert 的 `IntervalRat` 运算规则和具体有理不等式都留在证明项中。基线 [Cell](RKPilot/Cell.lean) 里的单个网格单元没有被外推到全盒。

## 检查器为何可靠

令 $x=(u-U)/(3/5)$、$s=r^2=9\eta/8$、$h=uk$。引入表参数 $P=\mu,\ \Theta=t/10^9,\ R=t_0/43,\ D=\delta^\circ d$。因为 $-6321R^2=\delta^\circ$，原矩阵的偏移量可写成 $43R e_2-6321R^2\,\mathrm{skew}+P\mathbf 1$。编码的七个变量依次看作 $s/16,P,\Theta,R,D,x/2,h/12$。表内 W 与 F 各带一个额外因子 2，见 [`Inner.Knobs.lower`](RKPilot/Finite/InnerScheme.lean)。这里的 B 是图展开中的攻击参数列，与右迹系数 $B_\eta$ 分开使用。

1. [PackKeys](RKPilot/Finite/PackKeys.lean) 在整数系数多项式环上定义外层行键 $i=(j,p,t,r,d)$ 及两个行内次数 $a,b$。令 $c(i)=2j+4(p+t+r)+8d$，级别为 $c(i)+a$。`keys_mem`、`keys_nodup` 确认遍历了所有 $c(i)<25$ 的键且无重复。`convolution` 证明按键求积所用的卷积公式。
2. [PackBook](RKPilot/Finite/PackBook.lean) 把每个整数的低五位解读成步次数，再五位解读成空间次数，下一位是符号，余下是绝对值。`Book.fits_cover` 先在任意包含所有低阶键的有限集上证明查表得到的整数与数学多项式的压缩值同余。`Book.fits` 用 `keys_mem` 将它应用到具体枚举，避免在一般的系数恒等式中展开整张索引表。`Book.valid` 控制次数，`Book.load` 给出向上取整的绝对系数和上界。[`Book.approved_limits`](RKPilot/Finite/PackLookup.lean) 和 [`Certificate.checked`](RKPilot/Finite/PackStages.lean) 将八个具体的布尔检验转为数学界。所有性质都针对查表后的值证明，不依赖生成器选的索引正确。
3. [PackCode](RKPilot/Finite/PackCode.lean) 中，令 $b_0=2^{240}$，将行内单项式编码到第 $26a+b$ 位，逐行取模 $b_0^{26(25-c(i))}$。`Fits` 是整数压缩值与余数的一致性关系。`Fits.add`、`sub`、`mul` 等引理和 [PackRules](RKPilot/Finite/PackRules.lean) 的 `Checked` 在运算时保留一致性证明。[PackMass](RKPilot/Finite/PackMass.lean)、[PackLimit](RKPilot/Finite/PackLimit.lean) 证明所需的次数及系数绝对值限制。
4. [`Pack.verify`](RKPilot/Finite/PackSound.lean) 说明通过 `test` 时所有级别小于 25 的系数均为零，即 `Quiet`。若存在非零低阶项，取编码位置最小者。次数界保证同一行内该位置只有一个低阶项，高阶项也不能占据它。整除性迫使它的系数被 $b_0$ 整除，与绝对值严格小于 $b_0$ 矛盾。`Limit.check` 自动提供这些界。这一步排除了带符号项抵消或进位造成的误判。
5. 六个阶段残差各由 [`by_batch`](RKPilot/Finite/PackBatch.lean) 合并 16 组，图残差由 `by_graph` 合并 32 组。任意键都属于其分组函数指出的组，因而分组不会漏检。每个具体等式都用 `decide +kernel` 验证。[PackExact](RKPilot/Finite/PackExact.lean) 将全部结果汇成 `Pack.Certificate.zeroF`、`zeroG`、`zeroW`，分别量化三个阶段、三个阶段及一个图方程。[PackGraph](RKPilot/Finite/PackGraph.lean) 用原步的水平增量求平移后的图值。

[独立反例测试](CertificateBReadback.lean) 将 F0 零行的首项从 2048 改为 3072，即只翻转符号。大小检验仍为真，`test (altered.checkF 0).code` 为假。另一个次数越界的输入使 `Book.valid` 为假。两个检查都通过 Lean 内核归约，测试文件不进入定理依赖。

## 从整数表到七个数学残差

[`Inner.Knobs.read`](RKPilot/Finite/InnerChart.lean) 是从整系数形式到复系数二元多项式的环同态，保留空间变量和慢变量。以 $\mathcal E$ 记该同态。令 `checkF`、`checkG`、`checkW` 表示 [PackRules](RKPilot/Finite/PackRules.lean) 和 [PackGraph](RKPilot/Finite/PackGraph.lean) 中带正确性证明的计算。对整数表对应的低阶试探解，[`restoreF`、`restoreG`](RKPilot/Finite/InnerStages.lean) 和 [`restoreW`](RKPilot/Finite/InnerTranslate.lean) 给出

$$
 R_{F,i}=\tfrac14\mathcal E(\mathrm{checkF}_i),\qquad
 R_{G,i}=\mathcal E(\mathrm{checkG}_i),\qquad
 h R_W=\tfrac12\mathcal E(\mathrm{checkW}).
$$

$R_{F,i},R_{G,i},R_W$ 是 [`Series.Rule.residualF`、`residualG`、`residualW`](RKPilot/Finite/SeriesDefect.lean) 的数学定义，包含真实横向平移。最后一个等式保留 $h$ 因子。比较图残差时先在 $\lVert h\rVert=1$ 的圆周上使用它。[InnerShrink](RKPilot/Finite/InnerShrink.lean) 的 `shrink` 证明级别至少为 $m$ 的余项在小圆盘上的加权绝对系数和至多为 $(1/64)^m$ 乘 `Pack.size 5`。因此七个 `Quiet` 结论控制了计算未展开的高项。

## 级数、符号和原根之间的传递

论文的 [`eq:corrected-attack`](../finite_thresholds.tex#L95) 在真实流根处修正试探图，[`eq:finite-value-bracket`](../finite_thresholds.tex#L112) 和 [`eq:physical-attack-bracket`](../finite_thresholds.tex#L126) 把残差送到物理匹配根，[`eq:finite-curvature-transfer`](../finite_thresholds.tex#L155) 处理曲率。Lean 证明保留了固定输出截面和真实流根修正，改用下面的两段步长估计及方向导数界。

这里有两套不同的分级。上面的整数表只承担低阶符号计算。独立的高阶试探解在 Lean 内由三角递推定义，可直接对截断误差作统一估计。

* **高阶解。** [SeriesGrade](RKPilot/Finite/SeriesGrade.lean) 取 $\mathrm{grade}(x^a s^j)=10a+21j$。[SeriesScheme](RKPilot/Finite/SeriesScheme.lean)、[SeriesFixed](RKPilot/Finite/SeriesFixed.lean) 和 [SeriesDefect](RKPilot/Finite/SeriesDefect.lean) 构造截断方程的解并证明残差从指定级别开始。[SeriesUniform](RKPilot/Finite/SeriesUniform.lean) 取 `depth = 12000`。在 $\lVert x\rVert\le0.055,\ \lVert s\rVert\le 2.3\cdot10^{-6}$ 上，`Window.fast`、`slow_rate`、`descent` 对容许的表和步给出各残差至多 $2\cdot10^{-260}$。这一估计来自加权绝对系数和及 $(19/20)^{12000}\le10^{-260}$，无需枚举高阶解的全部系数。
* **同一攻击参数列。** [InnerTidy](RKPilot/Finite/InnerTidy.lean) 和 [InnerCompare](RKPilot/Finite/InnerCompare.lean) 将两套解放在同一小圆盘比较。`attack_difference` 在单位步圆周给出两列之差的加权界 $3\cdot10^{-41}$。[SeriesQuadratic](RKPilot/Finite/SeriesQuadratic.lean) 的 `Order.derivatives` 用二阶法的矩条件证明图和攻击参数列在 $h=0$ 的一阶步导数消失。[FocusLedger](RKPilot/Finite/FocusLedger.lean) 从 B 的 429 项中抽出 19 个带符号的动态项，检查其余项的绝对值界。[FocusPrincipal](RKPilot/Finite/FocusPrincipal.lean)、[FocusDisk](RKPilot/Finite/FocusDisk.lean) 和 [FocusScale](RKPilot/Finite/FocusScale.lean) 利用原点二重消去及复圆盘估计保留 $h^2$ 因子。故以 $k^2$ 作归一化在趋近开端时仍有统一控制。
* **回到原坐标。** [FocusReal](RKPilot/Finite/FocusReal.lean) 定义高阶试探攻击参数 `offer`，其单位是 $p=c_pL$。`trial_eq` 将 `trial` 写成 $(\mathrm{offer}(k)-\mathrm{offer}(0))/(c_p N)$。[FlightPhysical](RKPilot/Finite/FlightPhysical.lean)、[FlightBridge](RKPilot/Finite/FlightBridge.lean) 和 [FlightResidual](RKPilot/Finite/FlightResidual.lean) 把复阶段方程的解及其残差转回原 RK 步。[FocusComparison](RKPilot/Finite/FocusComparison.lean) 的 `clean` 给出核心区单步残差界 $k\,10^{-254}$。[`Carry.root_bound`](RKPilot/Finite/CarryTerminal.lean) 沿到达固定截面的真实链传递，得到 `step_value` 的 $\lvert c_pL_h-\mathrm{offer}(k)\rvert\le3\cdot10^{-189}$。[`flow_value`](RKPilot/Finite/FocusContinuity.lean) 利用实际右极限给出 $c_pL_f$ 与 `offer(0)` 的同一误差界。
* **所有正步长。** $k\ge10^{-72}$ 时，[`positive`](RKPilot/Finite/FocusPositive.lean) 可将上述两个绝对界除以正归一化因子。$0<k\le10^{-72}$ 时，[TinyPatch](RKPilot/Finite/TinyPatch.lean) 把图的步长增量加到真正的流图，把 `offer(k) - offer(0)` 加到流匹配攻击参数。由 [TinyDerivative](RKPilot/Finite/TinyDerivative.lean) 和 [`Tiny.Anchor.cubic_bound`](RKPilot/Finite/TinyCubic.lean) 控制带权三次残差，再用 [`Carry.Corrected.reading`](RKPilot/Finite/CarryScale.lean) 比较真实根。`Tiny.value` 合并两段，得到整个 $0<k\le5/2$ 上 $\lvert F-\mathrm{trial}\rvert\le10^{-16}$。$10^{-72}$ 只分隔两种估计。
* **真实导数与闭面。** [RayTrial](RKPilot/Finite/RayTrial.lean) 的 `attack_bounds` 估计实际映射根在直线扰动下的误差及其前两阶导数。[ChordSelected](RKPilot/Finite/ChordSelected.lean) 用真实流根的二阶差分界，结合 [ChordDyadic](RKPilot/Finite/ChordDyadic.lean) 和 [FocusFlow](RKPilot/Finite/FocusFlow.lean) 控制慢变量导数。在 $1/4\le z\le4$ 上，[RayRead](RKPilot/Finite/RayRead.lean) 对 [`Line`](RKPilot/Finite/FocusLine.lean) 指定的方向给出一阶误差至多 $10^{-7}$，对保持 $y$ 的方向给出二阶误差至多 $10^{-5}$。[FocusGerm](RKPilot/Finite/FocusGerm.lean)、[FocusClosure](RKPilot/Finite/FocusClosure.lean) 由极化恢复所需混合导数，通过局部 $C^2$ 表示和连续性传到边界。
* **接入计数。** [FocusRead](RKPilot/Finite/FocusRead.lean) 和 [FocusRegion](RKPilot/Finite/FocusRegion.lean) 从 `Tracking` 导出 `Scan.Region`。在 [TheoremB](RKPilot/TheoremB.lean) 中，`Finite.tracking` 已由 `Tiny.value`、`Ray.read_tangent`、`Ray.read_curvature` 证明。`Finite.region` 唯一的输入是 $t\in tRange$。最终定理的类型中没有任何关于证书、误差、正则性或符号的额外前提。
