# 定理 B 的 Lean 证明与论文对照

[证明入口](RKPilot/TheoremB.lean) 的最后一个声明直接证明 [冻结命题](RKPilot/StatementB.lean#L246)。

```lean
import RKPilot.StatementB
import RKPilot.TheoremB

example : RKPilot.Physical.Statement := RKPilot.Physical.theoremB
#print axioms RKPilot.Physical.theoremB
```

[普通导入回读](FiniteReadback.lean) 可独立用于核对类型。运行 `python3 formalization/check-theorem-b-export.py` 可以从仓库根目录重建、审计并复核证明。[核验记录](verification-theorem-b.md) 说明固定依赖和分步命令。[证书说明](TheoremBCertificate.md) 给出数据、可靠性证明和误差传递的逐层入口。

证明对应 [定理 B `thm:finite-envelope`](../physical_setting.tex#L160)。问题设定见 [`sec:finite-data`](../finite_thresholds.tex#L7)，根数论证见 [`sec:finite-count`](../finite_thresholds.tex#L167)，符号界和开端见 [`app:finite-signs`](../appendix_finite.tex#L168)。以下 `Physical` 指 `RKPilot.Physical`。证明模块中未另标的命名空间以 `RKPilot.Physical.Finite` 为根。

## 原问题与单位

| 论文对象 | 冻结定义与实际使用 |
|---|---|
| [物理场与截面](../finite_thresholds.tex#L12) | [Physical.lean](RKPilot/Physical.lean) 中的 `field`、`response`、`prey` 取 $P(U)=U/(1/5+U)$、$f(U)=(1-U)(1/5+U)$。两分量为 $P(U)(f(U)-aV)$、$\eta(aP(U)-9/10)V$。截面为 $U=u=2/5$。 |
| 参数与捕获窗 | `eta`、`radius`、`cp`、`attack`、`capture` 给出 $\eta=y/2^{19}$、$r=3\sqrt y/2048$、$c_p=243/320$、$a=27/20+\eta c_pL$ 和 $\lvert L-3/8\rvert\le r$。[FlowRealization](RKPilot/Finite/FlowRealization.lean) 证明 `capture_iff`、`scale_cp`、`Section.positive_attack`。 |
| [三阶段表](../finite_thresholds.tex#L28) | [原表](RKPilot/Physical.lean#L42) 的 `raw` 三行为 $(2,-2,0),(13,12,-1),(12,26,10)$。权重为 $(1,2,1)/4$，节点为 $(0,1/2,1)$。[StatementB](RKPilot/StatementB.lean#L16) 的 `lift` 直接取 `tableau`、`weights`、`nodes`。`lift_moments` 和 `lift_orderTwo` 证明各行和、权重和、一次矩和链矩。 |
| 入射方向 | `Wing.sign` 在吸引翼取 $j=1$，排斥翼取 $j=-1$。`orient` 在排斥翼取 [`SmallStep.inverseTable`](RKPilot/StatementA.lean#L45)，系数为 $w_j-A_{ij}$，节点为 $1-c_i$，步长为 $-k$。`inverse_stages`、`inverse_output` 给出同一组阶段的逆步恒等式。 |
| 圆周入口 | `sourceU`、`physicalPoint`、`inChart` 实现 $U=u-j(19/50)\xi,\ V=f(U)/a+\eta v$。`phase` 使用周期 2，`stripGraph` 要求连续、周期和 $0.04\le v\le0.40$。`completedField` 的外场是 $(0.35\eta,-(v-0.15)/2)$。 |
| 开关与重叠区 | `opening`、`switched`、`χ`、`ψ` 使用原指数开关和端点 $(-0.63,-0.57,-0.08,-0.06)$、$(-0.54,-0.51,-0.11,-0.095)$。[`circleStepBase`、`circleStep`](RKPilot/StatementB.lean#L40) 实现同一提升上的 $C_k+\psi(T_{j,k}-P_{j,k})$。`overlap` 为 $(-0.51,-0.11)$，包含 $-11/50$。 |
| 物理位移 | [`matchingAt` 至 `selected_attacks`](RKPilot/StatementB.lean#L79) 定义在同一 $a$ 下两翼读数相等。两根选为 `Lf`、`Lh`。[`physical_difference`](RKPilot/Finite/MapMatch.lean) 证明对任意满足这两个匹配关系的根，`displacement` 就是 $a_{\rm RK}-a_{\rm fl}=\eta c_p(L_h-L_f)$。 |

逐项代入 [论文原表](../finite_thresholds.tex#L28)，令 $s=(-1,0,1),\,n=(1,-2,1),\,e_2=(0,1,0)$。Lean 的 `skew`、`second`、`middle` 分别是这三个向量。每个阶段系数都是

$$
 A_{ij}=\mathrm{raw}_{ij}/48+(\delta-\theta s_i)s_j+
 (t_0(e_2)_i+\delta^\circ s_i+\mu)n_j,\qquad
 \mu=\frac{32}{7}\left[\frac{7t_0}{64}(q-1)-
 \left(\frac{25}{128}-\frac{9\delta}{16}\right)\theta\right].
$$

这里 $t_0=129/150323855360$，$\delta^\circ=-1161/461168601842738790400$，$\delta=\delta^\circ d$，$\theta=t/10^9$。故 $w^TAc=1/6+\delta^\circ d$。[`RK.original_lift`](RKPilot/Finite/RKStep.lean) 把证明中计算的步与 `originalStep` 等同。阶段在原 $(U,V)$ 坐标中求解。[RKContraction](RKPilot/Finite/RKContraction.lean) 的 `Domain.contract`、`Domain.solution` 给出所用解支，[RKStep](RKPilot/Finite/RKStep.lean) 的 `selected_cont`、`selected_pos`、`isolated` 和 `continuation` 证明从零步重合解连续延拓、正 $U$ 及局部孤立。

## 量词与参数盒

[`qRange` 至 `kStep`](RKPilot/Physical.lean#L108) 对应 [`eq:finite-box`](../physical_setting.tex#L136) 和 [`eq:moment-box`](../physical_setting.tex#L146)。

$$
 q\in[3/4,1+1/75000],\quad d\in[1/2,3/2],\quad t\in[3/4,11/8],
 \qquad y\in[1/2,10201/10000],\quad 0<k\le5/2 .
$$

[FlowData](RKPilot/Finite/FlowData.lean) 中的 `slow_mem`、`attack_mem` 把整个原盒及捕获窗送入估计用的区间 $2^{-20}\le\eta\le 1/500000$ 和 $0.2835\le p=c_pL\le0.2861$。该层中使用的高度 $a v=(aV-f(U))/\eta$ 与下文的步坐标 $z$ 是不同变量。

固定 $q,d,t,y$ 后扫描物理步长。$h=uk$，$e=1/32$，$z=yk/e=32yk$，反变换 $k=ez/y$。[`normalized_domain`](RKPilot/StatementB.lean#L150) 给出原步区间与 $0<z\le80y$ 的等价。记 $N=$ `normalizedFactor y k`，则

$$
 N=\left(\frac3{2048}\right)^6
 \frac{2/3}{9/20}\left(\frac{u}{9/20}\right)^4
 \frac{2539107}{104857600000}\,k^2ye^2,\qquad
 F=\frac{L_h-L_f}{N},\qquad \Phi=\eta c_p N F.
$$

`physicalFactor_pos`、`physical_normalization` 和 [StepScale](RKPilot/Finite/StepScale.lean) 保持零点及横穿方向。在零点，$\Phi_k=(\eta c_p N)(y/e)F_z$。在平稳零点，$\Phi_{kk}=(\eta c_p N)(y/e)^2 F_{zz}$。慢导数取固定物理步 $k$，$y=2^{19}\eta$，因 $F=F_z=0$，在接触处 $\Phi_\eta=(\eta c_p N)2^{19}F_y$。偏导 $F_y$ 在固定 $z$ 下取值。以上等式只在各自的零点条件下用于符号转换。

## 从两个首次截面到物理阈值

1. **连续流。** [FlowInlet](RKPilot/Finite/FlowInlet.lean) 的 `flow_inlet_unique` 选出并唯一确定周期入口。[FlowReading](RKPilot/Finite/FlowReading.lean) 中 `physical_arc` 由单调的空间参数恢复物理时间。`flow_reading_iff` 既构造到达 $(u,V)$ 的轨道，也识别原谓词的任意见证。对 $0\le \tau<T$ 保持 $j(U(\tau)-u)>0$，在 $0\le\tau\le T$ 保持 $U>0$。[FlowBracket](RKPilot/Finite/FlowBracket.lean) 和 [FlowRealization](RKPilot/Finite/FlowRealization.lean) 利用窗口端点异号及负的分裂导数证明 `Section.root`、`Section.simple`、`flow_realization`。
2. **离散映射。** [CircleGraph](RKPilot/Finite/CircleGraph.lean) 和 [CircleInlet](RKPilot/Finite/CircleInlet.lean) 证明 `Circle.Setup.inlet_spec` 与 `map_inlet_unique`。图在原完成步下正向不变，每个基点也有图上的原像。[MapProjection](RKPilot/Finite/MapProjection.lean)、[MapCover](RKPilot/Finite/MapCover.lean) 将投影和覆盖推进至精确目标横坐标。[MapPath](RKPilot/Finite/MapPath.lean) 的 `Circle.Setup.reading_iff`、`reading_unique` 处理所有允许的链。链长 $n>0$，每个 $i<n$ 满足 $j(U_i-u)>0$，每一步满足原阶段谓词，第一步也满足完成步关系，最后一个节点恰为 $(u,V)$。唯一性针对读数，允许不同的重叠区起点和步数。
3. **两根的存在、唯一性及单性。** [MapMatch](RKPilot/Finite/MapMatch.lean) 的 `Model.reading`、`Model.anti`、`Model.root`、`Model.interior` 和 [MapRegular](RKPilot/Finite/MapRegular.lean) 的 `Model.simple` 给出离散结论。`physical_realization` 合并两侧证明。每个容许 $y$ 有唯一的流匹配根，每个容许 $(q,d,t,y,k)$ 有唯一的映射匹配根。两个 `simpleReadings` 都要求窗口内每个 $L$ 的两翼物理读数单值，并在选定根处对物理高度差 $V_{\rm rep}-V_{\rm att}$ 给出严格负的 $L$ 导数。`Classical.epsilon` 只在这些存在唯一性结果下作为根的名称使用。
4. **正则性。** [CircleGerm](RKPilot/Finite/CircleGerm.lean)、[MapGerm](RKPilot/Finite/MapGerm.lean) 以及 `Circle.Setup.terminal_germ` 给出固定截面的局部光滑表示。`Model.smooth_root` 与 [`flow_root_germ`](RKPilot/Finite/FlowRegular.lean) 通过匹配方程得到两根的局部表示。`physical_section_regularity` 给出 $\Phi$ 关于 $(q,d,t,y,k)$ 在整个容许盒上的联合 `ContDiffOn ℝ 2`，覆盖闭面与 $k=5/2$。$k=0$ 另取右迹。

### 截面为何可以精确到达

[TurnEquation](RKPilot/Finite/TurnEquation.lean) 在 $[-1,1]$ 的一个周期上解标量方程。将高度乘以 $a$ 后，`inlet_arc` 构造值域在 $[0.06,0.54]$ 内的周期解，`InletArc.distance` 在更宽的 $[0.05,0.55]$ 中比较任意两解，给出同一相位处的差至多 $|p-p'|/200$。令 $p'=p$ 即得唯一性。`seam` 验证端点的两侧导数相同。[CircleProjection](RKPilot/Finite/CircleProjection.lean) 与 [CircleInlet](RKPilot/Finite/CircleInlet.lean) 采用另一种比较。对同一参数的任意连续离散入口和构造出的不变图，取缩放后高度差绝对值的周期最大值 $M$。从最大点回到原像，`compare_inlet` 给出 $M\le(1-0.019 k)M$。任意允许的 $k$ 都严格为正，故 $M=0$。这一步对参与比较的另一入口只用冻结谓词要求的条件。

令 $D=j(U-u)$。在 [MapSource](RKPilot/Finite/MapSource.lean) 的末段 $0\le D\le 1/20$，把图上点经过原 RK 步后的距离记为 $\lambda(D)$。[MapReach](RKPilot/Finite/MapReach.lean) 的 `Reach` 记录从公共平台出发的有限步可达性。[MapCover](RKPilot/Finite/MapCover.lean) 同时证明图的覆盖和投影估计。若 $D_1\le D_2$，则

$$
 0.98(D_2-D_1)\le \lambda(D_2)-\lambda(D_1)
 \le 1.02(D_2-D_1).
$$

每步至少向内推进 $0.02\eta k$。`cover` 对步数上界归纳，用连续投影的介值性质选取原像。`covered` 给出的上界可依赖 $k$，对该步长的整个末段有效，特别包含 $D=0$。反向核对时，`segment_visit` 证明每条满足原谓词的链在到达截面前都留在入口图或所构造的末段图上。因此读数对应真实节点，无需在跨过截面的两个点之间插值。`terminal_germ` 对邻近参数始终在固定的 $D=0$ 取值，避开了对整数步数求导的问题。

## 正步根数和接触

[`tracking` 和 `region`](RKPilot/TheoremB.lean) 对每个容许 $t$ 给出 [`Scan.Region`](RKPilot/Finite/ScanContact.lean)。该证明把确证的值、一阶及二阶导数界送入根数论证。下表的 $F$ 始终由两个原选根定义，$g=$ `Scan.level`，$Z=$ `Scan.location`。

| 论文条款 | Lean 证明和适用范围 |
|---|---|
| 截去两端的无根区 | [`Scan.Bands.left`、`right`](RKPilot/Finite/ScanBands.lean) 在 $0<z\le1/4$ 及 $4\le z\le80y$ 给出 $F<0$。`locate` 将任意原步根限制在 $1/4<z<4$。 |
| 唯一峰值 | `rise`、`fall`、`concave` 分别控制 $[1/4,1]$、$[5/2,4]$、$(1,5/2)$。核心带内 $\lvert F-(4qz-3d-z^2)\rvert<0.004$，$\lvert F_d+3\rvert<0.000055$，内部 $\lvert F_{zz}+2\rvert<0.03$。[`Family.critical`](RKPilot/Finite/ScanFamily.lean) 使用两端 $d=1/2,3/2$ 的峰值异号和逐点严格下降，取得内部 $d,z$ 的接触。 |
| 逐个 $(q,t,y)$ 的完整分类 | [`Region.count`](RKPilot/Finite/ScanMark.lean) 对所有 $d$ 成立。$d<g$ 时 `pair` 给出 $l<r$、根集正好为 $\{l,r\}$，物理步导数在 $l$ 正、在 $r$ 负。$d>g$ 时根集为空。$d=g$ 时根集为单点 $\{eZ/y\}$，步导数为零且物理步曲率严格负。`Critical.identifies` 反过来识别任意平稳根的 $d,z$。 |
| 接触随增益和慢变量移动 | [ScanImplicit](RKPilot/Finite/ScanImplicit.lean) 和 [ScanRates](RKPilot/Finite/ScanRates.lean) 对 $(F,F_z)=0$ 求导。`Region.gain_rates`、`slow_rates` 及同文件中的导数定理给出 $1.9<Z_q<2.1$、$-1/9000<y g_y<-10^{-6}$。[ScanMotion](RKPilot/Finite/ScanMotion.lean) 的 `gain_monotone`、`through_gain` 保证固定 $d$ 时从内部接触向增大 $q$ 的方向生出两根。固定 $q$ 时增大 $d$ 的结论由上行分类直接给出。 |
| 慢扫描及两端面 | `Region.slow_monotone` 证明 `StrictAntiOn`。对每个固定 $q,t,d$，若 $g(q,t,y_+)<d<g(q,t,y_-)$，`through_slow` 给出唯一 $y_c\in(y_-,y_+)$，其左侧两根、右侧无根。等于任一界时 `face` 给出相应面上的接触。 |
| 闭面和截断 | [MethodRegular](RKPilot/Finite/MethodRegular.lean) 与 [ScanColumns](RKPilot/Finite/ScanColumns.lean) 识别允许侧的 `derivWithin`。对每个 $0<h_0\le1,\ 0<K\le h_0/u$，[`step_cutoff`](RKPilot/Finite/Endpoints.lean) 给出原根集与 $(-\infty,K]$ 的交集，以及每个 $k_b\in(0,5/2]$ 的等价条件。根恰在 $K$ 时由集合成员关系计一次。 |

## 标记接触、方向及重调

在 $y_-=1/2$，标记范围 $19/200\le k_b\le1/8$ 对应 $38/25\le z_b=16k_b\le2$。[`Region.low_gain` 和 `high_gain`](RKPilot/Finite/ScanContact.lean) 证明 $Z(3/4,t,y_-)<38/25$ 及 $Z(1+1/75000,t,y_-)>2$。严格单调性与介值定理给出内点 $q_c$，再取 $d_c=g(q_c,t,y_-)$。[`Region.mark_gain`、`mark_unique`、`marked`](RKPilot/Finite/ScanMark.lean) 对每个容许 $t,k_b$ 证明在整个 $d,q$ 盒内的唯一性，包括标记区间两端。

在平稳零点，令 $S=F_{zq}-F_{zd}F_q/F_d$。`Scan.Margins` 对应 [`eq:finite-margins`](../appendix_finite.tex#L211) 所需的三项界
$-0.0003<yF_y<-0.000005$、$3.99<S<4.01$、$F_q>5$。
结合 $|F_d+3|<0.000055$ 还得到 $-13<F_d S<-11$。这里的慢偏导固定 $z$。由 [ScanRates](RKPilot/Finite/ScanRates.lean) 的 $2\times 2$ 线性系统，接触参数的三个导数满足
$$
 g_q=-F_q/F_d>0,\qquad y g_y=-y F_y/F_d,\qquad Z_q=-S/F_{zz}.
$$
由于峰值满足 $F_z=0$，移动峰值位置产生的项在对峰高求一阶导数时消失。结合 $F_d<0$、$F_{zz}<0$，`Critical.signed_at` 给出物理坐标的 `signed`，对应 [`eq:signed-fold-test`](../finite_thresholds.tex#L233)。具体有
$$
 \Phi_{kk}<0,\qquad \Phi_\eta<0,\qquad
 \det D_{d,q}(\Phi,\Phi_k)=(\eta c_p N)^2(y/e)F_dS\ne0 .
$$

[MethodRetune](RKPilot/Finite/MethodRetune.lean) 使用上述非退化性。`orientations_of_signed` 给出 `bothOrientations`，即对任意 $\varepsilon>0$ 和 $s=\pm1$，可在原盒内把 $d,q$ 各改变小于 $\varepsilon$，保持 $t,y_-,k_b$ 与 $\Phi=0$，且使 $s\Phi_k>0$。这是冻结命题按 [`lem:marked-fold`](../finite_thresholds.tex#L230) 表达 $V$ 两种符号的方式。[`cor:marked-diagram`](../finite_thresholds.tex#L298) 的完整局部图形和慢高度差公式在冻结命题范围之外。

`retune_of_signed` 对任意自然数 $n$ 和任意满足 [`retunes`](RKPilot/StatementB.lean#L182) 所列条件的局部 $C^2$ 坐标图成立。图在邻域内给出二阶法，其他 $n$ 个坐标为零时沿 $(d,q)$ 恢复原表。构造的调整函数在原点连续并取值 $(d_c,q_c)$。附近每个调整后的表都有唯一映射匹配根，且同一标记处仍为平稳零点。原盒的显式宽度对应指定的三阶段族。

## 开端右迹

[`eq:finite-trace`](../appendix_finite.tex#L230) 的系数与严格不等式由以下声明给出。

在 $\eta=y/2^{19}$、$p=c_p L_f(y)$ 处，[TraceInput](RKPilot/Finite/TraceInput.lean) 将三种输入分别记作 `control`、`fitted`、`unitChain`，对应三元组 $(1,0,0),(0,1/48,0),(0,0,1)$。以 $A_w,H_w,C_w$ 分别记三列在翼 $w$ 的截面响应。[TraceLoop](RKPilot/Finite/TraceLoop.lean)、[TraceInlet](RKPilot/Finite/TraceInlet.lean) 与 [TraceApply](RKPilot/Finite/TraceApply.lean) 将周期入口的响应传至固定目标。[TraceLimit](RKPilot/Finite/TraceLimit.lean) 的 `Trace.Family.denominator`、`B`、`T` 分别给出

$$
 2\cdot10^{-7}\le D=A_{\rm att}-A_{\rm rep}\le64,\qquad
 B_\eta=\eta\,\frac{H_{\rm rep}-H_{\rm att}}D,\qquad
 T_\eta=\eta\,\frac{C_{\rm rep}-C_{\rm att}}D.
$$

取 $\delta=\delta^\circ d$，$c=(B_\eta+\delta T_\eta)/\eta$。在 $p+ck^2$ 处，`Family.same` 使两翼的二阶项 $cA_w+H_w+\delta C_w$ 相同。[TraceResponse](RKPilot/Finite/TraceResponse.lean) 的 `response_of_trials` 控制各自余项为 $o(k^2)$。`selected_estimate` 用实际高度分裂控制到唯一匹配根的距离。`trace_of_response` 和 `Family.limit` 因此得到原攻击参数差的右迹 $\eta c$。这里每个 $y$ 的三列在选取 $q,d,t$ 之前已经确定。

[`Transfer.B_bounds`](RKPilot/Finite/TraceOffset.lean)、[`Transfer.T_bound`](RKPilot/Finite/TraceChain.lean) 和 [Endpoints](RKPilot/Finite/Endpoints.lean) 给出

$$
 2^{-66}\eta^2 e^{-0.133/\eta}<B_\eta<2^{128}e^{-0.131/\eta},\qquad
 T_\eta>\eta^2/32,\qquad
 0<B_\eta/T_\eta\le 2^{-96200}<2^{-96000}|\delta^\circ|.
$$

[`physical_trace_law`](RKPilot/Finite/TraceLaw.lean) 先选取 $B,T$ 和一个统一常数，再量化 $y,q,d,t$。对盒内所有参数，
$\lim_{k\downarrow0}\Phi/k^2=B_\eta+\delta^\circ d T_\eta<0$。
这里的 $B_\eta$ 保留了两翼周期入口的贡献。冻结命题的 `trace_coefficients_unique` 说明沿容许的 $d$ 区间可唯一识别这两个系数。

## 证明范围

最终声明证明了 `Statement` 的全部合取项。论文的 44 阶展开和 Python 区间细分属于原文采用的证明途径。这里另行证明加权级数余项和实际截面输运界，能直接推出同一冻结结论。[证书说明](TheoremBCertificate.md) 对照了这部分替换。论文中不在 `Statement` 内的其他推论、图示及中间估计未作为本定理的独立交付目标。
