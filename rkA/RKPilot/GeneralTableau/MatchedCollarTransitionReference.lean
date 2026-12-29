module
public import RKPilot.GeneralTableau.MatchedCollarQuadratic
import all RKPilot.GeneralTableau.MatchedCollarPairing

/-! Retain the actual common cutoff and the whole-base reference of the
admitted numerical collar construction. The tangent law is obtained by
taking the zero-step limit of its invariant graphs, including the cutoff
transition, not by extending physical tangency by fiat. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.MatchedCollar
open Set Filter Metric Physical ReferenceJets AdmissionJets BridgeDetuning
open scoped Topology ContDiff BigOperators
noncomputable section

/-- All of these data precede the datum, radius, tableau and step in
the retained selection. In particular the cutoff cannot vary with h. -/
structure TransitionCompletion (U : Uniform) where
  strip : ℝ
  strip_one : 1≤strip
  κ : ℝ
  κ_pos : 0<κ
  χ : Wing → Plane → ℝ
  Kχ : ℝ
  cut : ∀ w, ChartCutoff U w (χ w) Kχ
  comparison : ℝ
  comparison_nonneg : 0≤comparison
  firstCost : ℝ
  firstCost_one : 1≤firstCost

/-- The exact chart and its actual graph/phase witness are retained
inside the very same high bridge seed. -/
def TransitionCollar {ρ : Radii} {n : ℕ} (T : Table n) (J : Data ρ)
    (φ : ℝ → ℝ) (U : Uniform) (w : Wing) (d r h ℓ : ℝ)
    (c : TransitionCompletion U) (S : Plane→ℝ) (e : Plane≃ₜ Plane) : Prop :=
  ∃ C M B₀ B₂ : ℝ, ∃ Q E P D,
    actualNumericalCollar T J φ U w d (r^2) h c.strip c.κ C ℓ M B₀ B₂
      c.strip_one (c.χ w) Q E P D S e ∧
    CompletedFirstOrder E P (blendedRate J φ w (r^2) c.κ (c.χ w)) (r^2) h c.strip c.firstCost

/-- Zero-step reference data on the actual completed base, including
the second time jet of the original RK-minus-graph residual. -/
structure TransitionReferenceWing {ρ : Radii} (F : Family) (J : Data ρ)
    (φ : ℝ→ℝ) (U : Uniform) (w : Wing) (d r B : ℝ)
    (c : TransitionCompletion U) (Sf : Plane→ℝ) : Prop where
  joint : boundedJointJet 6 B Sf
  strip : ∀ z, |Sf z|≤c.strip
  reduced : ∃ Q : Plane→ℝ, (∀ z, cutoffCriticalRate J φ w c.κ (c.χ w) z (Q z)=0) ∧
    ∀ z, |Sf z-Q z|≤c.comparison*r^2
  tangent : ∀ z, c.χ w z≠0 → transitionTangentDefect J φ w (r^2) c.κ (c.χ w) Sf z=0
  timeJet : ∀ (θ : F.Param) z, c.χ w z≠0 →
    TimeJet2 (completedGraphResidual (F.atParam θ) J φ w d (r^2) c.κ (c.χ w) Sf z) 0 0
      (2*transitionQuadratic J φ w (r^2) (c.χ w) Sf z)

theorem slice_deriv_eq {S : Plane→ℝ} {z : Plane}
    (reg : DifferentiableAt ℝ S z) :
    deriv (fun x => S (x,z.2)) z.1=fderiv ℝ S z (1,0) := by
  have hd := (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  exact (reg.hasFDerivAt.comp_hasDerivAt z.1 hd).deriv

theorem slice_reg_two {S : Plane→ℝ} {z : Plane}
    (reg : ContDiffAt ℝ 2 S z) :
    ContDiffAt ℝ 2 (fun x => S (x,z.2)) z.1 :=
  reg.comp z.1 (contDiffAt_id.prodMk contDiffAt_const)

theorem slice_two_jet_bound {S : Plane→ℝ} {B : ℝ} (reg : boundedJointJet 6 B S)
    (z : Plane) : |deriv (fun x => S (x,z.2)) z.1|≤B ∧
      |iteratedDeriv 2 (fun x => S (x,z.2)) z.1|≤B := by
  have r : ContDiffAt ℝ 2 S z := reg.1.contDiffAt.of_le (by decide)
  have dir : ‖((1,0):Plane)‖=1 := by norm_num [Prod.norm_def]
  constructor
  · rw [slice_deriv_eq (r.differentiableAt (by decide)),← Real.norm_eq_abs]
    have bd := (fderiv ℝ S z).le_opNorm ((1,0):Plane)
    rw [dir,mul_one,← norm_iteratedFDeriv_one] at bd
    exact bd.trans (reg.2 z 1 (by decide))
  · let i := fun x : ℝ => (x,z.2)
    have idr : ContDiffAt ℝ 2 i z.1 := contDiffAt_id.prodMk contDiffAt_const
    have id1 : ∀ t, deriv i t=((1,0):Plane) :=
      fun t => ((hasDerivAt_id t).prodMk (hasDerivAt_const t z.2)).deriv
    have id2 : iteratedDeriv 2 i z.1=0 := by
      rw [iteratedDeriv_succ,iteratedDeriv_one,funext id1]; simp
    change |iteratedDeriv 2 (S ∘ i) z.1|≤B
    rw [iteratedDeriv_vcomp_two r idr,id1,id2,map_zero,add_zero,← Real.norm_eq_abs,show i z.1=z from rfl]
    exact ((ContinuousMultilinearMap.le_opNorm _ _).trans_eq (by simp [dir])).trans (reg.2 z 2 (by decide))

/-- A zero-step limit of the actual invariant completed graphs is
tangent to their true common first time derivative. This applies at
positive cutoff transition values just as in the physical plateau. -/
theorem completed_limit_tangent {ι : Type*} (l : Filter ι) [l.NeBot]
    {h : ι→ℝ} {E : ι→ℝ→Plane≃ₜ Plane} {P : ι→Plane→ℝ→ℝ}
    {rate : Plane→ℝ→Plane} {S : ι→Plane→ℝ} {Sf : Plane→ℝ}
    {ν A C B : ℝ}
    (ν0 : 0≤ν) (ν1 : ν≤1) (C0 : 0≤C) (B0 : 0≤B)
    (hp : ∀ i, 0<h i) (lim : Tendsto h l (𝓝 0))
    (inv : ∀ i, invariantStripGraph (E i) (P i) A (S i))
    (first : ∀ i, CompletedFirstOrder (E i) (P i) rate ν (h i) A C)
    (reg : ∀ i, boundedJointJet 7 B (S i))
    (z : Plane) (val : Tendsto (fun i => S i z) l (𝓝 (Sf z)))
    (der : Tendsto (fun i => fderiv ℝ (S i) z) l (𝓝 (fderiv ℝ Sf z)))
    (cont : ContinuousAt (rate z) (Sf z)) :
    (rate z (Sf z)).2=fderiv ℝ Sf z ((rate z (Sf z)).1,0) := by
  have each (i : ι) :
      |(rate z (S i z)).2-fderiv ℝ (S i) z ((rate z (S i z)).1,0)|≤graphFirstOrderBudget C B*h i := by
    have est := completed_graph_first_order_residual ν0 ν1 (hp i).le C0 B0 (first i)
      ((reg i).1.of_le (by decide))
      (fun z => by rw [← norm_iteratedFDeriv_one]; exact (reg i).2 z 1 (by decide))
      (fun z => (reg i).2 z 2 (by decide)) (inv i).1 z
    have law : S i (E i (S i z) z)=P i z (S i z) := (inv i).2.1 z
    rw [law,sub_self,zero_sub,abs_neg,abs_mul,abs_of_pos (hp i)] at est
    exact (mul_le_mul_iff_right₀ (hp i)).mp (by nlinarith only [est])
  have rateL := cont.tendsto.comp val
  have baseL : Tendsto (fun i => (((rate z (S i z)).1), (0:ℝ))) l (𝓝 ((rate z (Sf z)).1,0)) :=
    ((continuous_fst.tendsto _).comp rateL).prodMk_nhds tendsto_const_nhds
  have evalCont : Continuous (fun b : (Plane→L[ℝ] ℝ) × Plane => b.1 b.2) :=
    continuous_fst.clm_apply continuous_snd
  have evalL := (evalCont.tendsto _).comp (der.prodMk_nhds baseL)
  have diffL := (((continuous_snd.tendsto _).comp rateL).sub evalL).abs
  have smallL : Tendsto (fun i => graphFirstOrderBudget C B*h i) l (𝓝 0) := by
    simpa only [mul_zero] using lim.const_mul (graphFirstOrderBudget C B)
  have eq := le_of_tendsto_of_tendsto diffL smallL (Eventually.of_forall each)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm eq (abs_nonneg _)))

/-- Room for every height used when computing the time jet on the actual
cutoff support. The slice is the physical analytic field, not an
auxiliary extension across the transition. -/
theorem transition_chart_room {ρ Ω : Radii} {G : Set (Data ρ)}
    {F : Family} {U : Uniform} {φ : Data ρ→ℝ→ℝ} {R H A d K η Bt W Kχ : ℝ}
    (hΩ : ∀ j, 0<Ω j ∧ Ω j<ρ j) (hn : normalized G)
    (geo : CollarChartBounds Ω G F U φ R H A d K η Bt W) (valid : U.valid)
    {J : Data ρ} (hj : J∈G) {r : ℝ} (hr : r∈Ioc 0 R)
    {w : Wing} {χ : Plane→ℝ} (cut : ChartCutoff U w χ Kχ)
    {z : Plane} (hz : χ z≠0) {v : ℝ} (band : |v|≤A) :
    ‖chartInput (φ J) (r^2) v z‖≤d/2 ∧
      SliceBounds (vector J (r^2) (r^2*z.2)) (r^2) d K η := by
  have ⟨hx,hL⟩ := cut.support z hz
  have xb : |z.1|≤3*U.δ := by linarith only [hx.1,valid.1]
  have xbound := (geo.graph J hj z.1 xb).1
  have ⟨ν1,room,par⟩ := geo.radii r hr
  have ν0 : 0≤r^2 := sq_nonneg r
  have νd : r^2≤d/8 := (le_mul_of_one_le_right ν0 geo.width).trans par
  have ld : |r^2*z.2|≤d/8 := by
    rw [abs_mul,abs_of_nonneg ν0]
    exact (mul_le_mul_of_nonneg_left (geo.detuning _ hL) ν0).trans par
  have dp := geo.field.radius_pos
  refine ⟨?_,field_slice hΩ hn geo.field geo.tolerance.1 hj ⟨ν0,ν1⟩
    (νd.trans (by linarith only [dp])) (ld.trans (by linarith only [dp]))⟩
  apply norm_prod_le_iff.mpr
  refine ⟨xb.trans geo.room.le,?_⟩
  change |φ J z.1+r^2*v|≤d/2
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg ν0]
  linarith only [xbound,(mul_le_mul_of_nonneg_left (show |v|≤A+2 by linarith only [band]) ν0).trans room,dp]

/-- Convert the recovered tangent equation into the exact quadratic
time jet for the same physical stage solve and cutoff. -/
theorem transition_reference_time_jet {ρ Ω : Radii} {G : Set (Data ρ)}
    {F : Family} {U : Uniform} {φ : Data ρ→ℝ→ℝ} {R H A d K η Bt W Kχ B κ : ℝ}
    (hΩ : ∀ j, 0<Ω j ∧ Ω j<ρ j) (hn : normalized G)
    (geo : CollarChartBounds Ω G F U φ R H A d K η Bt W) (valid : U.valid)
    {J : Data ρ} (hj : J∈G) {r : ℝ} (hr : r∈Ioc 0 R)
    {w : Wing} {χ Sf : Plane→ℝ} (cut : ChartCutoff U w χ Kχ)
    (reg : boundedJointJet 6 B Sf) (band : ∀ z, |Sf z|≤A)
    (tangent : ∀ z, χ z≠0 → transitionTangentDefect J (φ J) w (r^2) κ χ Sf z=0)
    (θ : F.Param) {z : Plane} (hz : χ z≠0) :
    TimeJet2 (completedGraphResidual (F.atParam θ) J (φ J) w d (r^2) κ χ Sf z) 0 0
      (2*transitionQuadratic J (φ J) w (r^2) χ Sf z) := by
  obtain ⟨room,slice⟩ := transition_chart_room hΩ hn geo valid hj hr cut hz (band z)
  have room' : ‖chartInput (φ J) (r^2) (Sf z) z‖<d := room.trans_lt (by linarith only [geo.field.radius_pos])
  have xb : |z.1|≤3*U.δ := by linarith only [(cut.support z hz).1.1,valid.1]
  have curve := (geo.graph J hj z.1 xb).2.2.1
  have jet := completed_graph_residual_jet (κ := κ) (χ := χ) (F.order θ.1 θ.2) (sq_pos_of_pos hr.1)
    room' (zero_le_one.trans geo.field.bound_one) (geo.tables θ w).1 slice.lip
    (slice.regular _ (room'.le)) (curve.of_le (by decide))
    (slice_reg_two (reg.1.contDiffAt.of_le (by decide)))
  rw [tangent z hz] at jet
  exact jet

end
end RKPilot.SmallStep.CompactFold.MatchedCollar

