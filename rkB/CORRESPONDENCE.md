# Theorem B · Step equalities over the slow interval

[Theorem B in §2](https://github.com/h-lu/rk-canard-thresholds-public/blob/f706cbccbaf782cfd9e171f20b0508735323c923/reproduction/physical_setting.tex#L228),
[§4.1 data](https://github.com/h-lu/rk-canard-thresholds-public/blob/f706cbccbaf782cfd9e171f20b0508735323c923/reproduction/finite_thresholds.tex#L20)
and [S6 right trace](https://github.com/h-lu/rk-canard-thresholds-public/blob/f706cbccbaf782cfd9e171f20b0508735323c923/reproduction/appendix_finite.tex#L819)
are the paper references. Compare the [original specification](https://github.com/h-lu/rk-canard-thresholds-public/blob/f706cbccbaf782cfd9e171f20b0508735323c923/theorem-b/formalization/RKPilot/StatementB.lean#L246)
with [Challenge](Challenge.lean). The sole target `RKPilotRegistry.theorem_B`
uses [`RKPilot.Physical.theoremB`](RKPilot/TheoremB.lean) directly.
All conjuncts of `RKPilot.Physical.Statement` are required. The proof modules
below use the namespace `RKPilot.Physical.Finite` unless indicated.

| Paper clause | Frozen meaning | Proof path |
| --- | --- | --- |
| §4.1, physical equations | `field` has P(U)=U/(1/5+U), f(U)=(1−U)(1/5+U), rates P(U)(f(U)−aV) and η(aP(U)−9/10)V. `u`=2/5, `eta y`=y/2¹⁹, `radius y`=3√y/2048, `cp`=243/320. `attack` is 27/20+η cp L. `capture` gives the closed radius window about 3/8. | `FlowRealization`, `FlowData`, `MapMatch` |
| §2 boxes and §4.1 lift | q∈[3/4,1+1/75000], d∈[1/2,3/2], t∈[3/4,11/8], y∈[1/2,10201/10000], k∈(0,5/2]. `zStep`=32yk and `kStep`=z/(32y). `tableau` keeps the raw matrix divided by 48, the two rank-one corrections, δ=δ₀d, θ=t/10⁹ and μ as printed. `lift` uses weights (1,2,1)/4 and nodes (0,1/2,1). | `lift_moments`, `lift_orderTwo`, `RK.original_lift`. The chain moment is 1/6+δ₀d. |
| Periodic selection | `Wing.sign` gives +1 on the attracting side and −1 on the repelling side. `orient` uses the contained inverse there. `originalStep` requires locally isolated stages continuous from zero in positive U. The two switches on the period-two circle have endpoints (−.63,−.57,−.08,−.06) and (−.54,−.51,−.11,−.095). `circleStepBase` adds ψ times the physical RK minus flow correction in the same chart. | `RKStep`, `FlowInlet.flow_inlet_unique` (file and declaration), `Circle.original_inlet` in [CircleInlet](RKPilot/Finite/CircleInlet.lean). |
| First reading, physical realization and derivatives | `flowReading`, `mapReading` start in the open overlap (−.51,−.11) and reach U=u with no earlier visit. The map reaches a node after a positive integer number of steps. `realization` proves unique matching parameters and single-valued readings for all L in the capture window with strictly negative splitting slope at each match. The selectors `Lf`, `Lh` in `displacement` therefore give the physical η cp (Lh−Lf). `sectionRegularity` is joint C² on the admitted product. | `MapReach`, `MapCover`, `physical_realization`, `physical_section_regularity`, `physical_difference`. The total choice operators do not supply the realization proof. |
| Open endpoint, S6 | `traceLaw` chooses functions B,T and one upper bound ρ before y,q,d,t. At η=y/2¹⁹ it requires 2⁻⁶⁶η²exp(−.133/η)<B<2¹²⁸exp(−.131/η), T>η²/32 and B/T≤ρ<2⁻⁹⁶⁰⁰⁰ abs(δ₀). The right limit of displacement/k² is B+δ₀dT<0. | `TraceLimit`, `TraceOffset`, `TraceChain`, [physical_trace_law](RKPilot/Finite/TraceLaw.lean). The bound on the supremum is encoded by a common strict majorant. |
| B, step count | For every q,t,y, g lies in the d interval. At d=g the sole root is kStep(y,Z), stationary with negative physical curvature. Every stationary equality identifies both d=g and z=Z. For every d below g, `pair` gives exactly two ordered roots with positive then negative slope. Above g the set is empty. Every root has 1/4<z<4. | `tracking`, `region`, `Scan.Region.count` and `Critical.identifies`. The bounds on the normalized function use `Tiny.value`, `Ray.read_tangent` and `Ray.read_curvature` on the selected branches. |
| Motion and slow scan | −1/9000 < y∂yg < −10⁻⁶ and 19/10 < ∂qZ < 21/10. Crossing an interior q contact at fixed d creates the pair. For each q,t,d strictly between the endpoint levels, one interior y gives equality with a pair below and none above. Equality at either endpoint gives contact there. | `ScanRates`, `ScanMotion`, `Region.through_slow`, `Region.face`. Closed faces use within-set derivatives. |
| Mark and retuning | For every t and 19/200≤kb≤1/8, at y=1/2 exactly one (d,q) in the box gives stationarity. `signed` includes negative kk curvature, negative η derivative at fixed k and a nonzero (d,q) determinant. `bothOrientations` keeps equality and realizes either nonzero slope sign arbitrarily close in the controls. `retunes` quantifies over all finite dimensions and local C² order-two charts restricting to this lift. Adjustment is continuous at zero and preserves unique map matching and stationarity. | `Region.marked`, `Critical.signed_at`, `orientations_of_signed`, `retune_of_signed`. The slope signs express the two signs of V in the increasing coordinate of the marked-fold lemma. The separate marked-diagram corollary is outside the target. |
| Prescribed cutoff | For every q,d,t,y and 0<h₀≤1, 0<K≤h₀/u, the root set is intersected with k≤K. Every kb in the full step window satisfies the displayed membership equivalence, including the boundary k=K. | `step_cutoff` in [Endpoints](RKPilot/Finite/Endpoints.lean) |

The paper constructs an inlet with Lipschitz constant at most 500.
The frozen `stripGraph` requires continuity, period two and values in
[.04,.40]. The invariant graph is unique in this larger class by
`flow_inlet_unique` and `map_graph_unique`, so every inlet satisfying the
paper's additional bound has the same readings. The auxiliary cone bound
1300 in `CircleProjection` is for the scaled graph. The numerical bound
500 itself is not a separate claim of this Lean theorem.

The [certificate guide](https://github.com/h-lu/rk-canard-thresholds-public/blob/f706cbccbaf782cfd9e171f20b0508735323c923/theorem-b/formalization/TheoremBCertificate.md)
documents the exact integer tables, bounds and transfer to the physical
roots. All eight table checks, 96 stage batches and 32 graph batches are
part of the proof. The paper's independent interval computation and the
optional generator are outside the trust assumptions.
