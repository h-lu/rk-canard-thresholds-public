module
public import RKPilot.GeneralTableau.DotMatchedCollarSelection
public import RKPilot.GeneralTableau.AdmissionGraphBounds
import all RKPilot.GeneralTableau.AdmissionGraphRegular
import all RKPilot.GeneralTableau.GraphTransform
import all InvariantGraphC2

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open MatchedCollar AdmissionJets Filter GraphTangent
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

/-- A finite-regularity alternative to coupledChart. Its exterior
allows a new vertical translation in the transition region. It
requires neither a smooth ambient inverse nor a fixed cutoff formula. -/
structure StripMap (U : Uniform) (E : ℝ → Plane ≃ₜ Plane) (P : Plane → ℝ → ℝ)
    (ν h A κ C : ℝ) : Prop where
  blocks : GraphBlocks E P (C*h*ν) (C*h) (1-κ*h)
  reg : ContDiff ℝ 7 (fun s : Plane × ℝ => (E s.2 s.1,P s.1 s.2))
  exterior : ∀ z, z ∉ chartRectangle U → ∀ v, E v z=z ∧ (|v| ≤ A → P z v=(1-κ*h)*v)

variable {ν h A κ C ℓ K Q B : ℝ} {U : Uniform}
  {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ}
  {S : Plane → ℝ} {e : Plane ≃ₜ Plane}

theorem StripMap.smooth_base (c : StripMap U E P ν h A κ C)
    {u : ℝ} {j : ℕ∞ω} (s : GraphInverse E S u e) (up : 0 ≤ u) (small : u ≤ 1/2)
    (hj : j ≠ 0) (j7 : j ≤ 7) (reg : ContDiff ℝ j S) :
    ContDiff ℝ j (e : Plane → Plane) ∧ ContDiff ℝ j (e.symm : Plane → Plane) := by
  have eq : (e : Plane → Plane) = fun z => E (S z) z := funext s.forward
  have fwd : ContDiff ℝ j (e : Plane → Plane) := by
    rw [eq]; exact (c.reg.fst.of_le j7).comp (contDiff_id.prodMk reg)
  exact ⟨fwd,s.contDiff_symm up small hj fwd⟩


/-- A gap adequate for higher derivatives of the unshifted graph.
The denominator estimate also bounds the inverse-base power uniformly. -/
theorem strip_powers {k b g ℓ : ℝ} (rates : ClosingGap k b (1-g) ℓ g)
    (kp : 0 ≤ k) (lp : 0 ≤ ℓ) (j : ℕ) (hj : j ≤ 13) :
    ((1-k*(1+ℓ))⁻¹)^j ≤ 128 ∧ (1-g+ℓ*k)/(1-k*(1+ℓ))^j ≤ 1-g/2 := by
  let u := k*(1+ℓ)
  have up : 0 ≤ u := by dsimp [u]; positivity
  have bp : 0 < 1-u := by dsimp [u]; linarith only [rates.small]
  have bern := one_add_mul_sub_le_pow (by linarith only [bp] : -(1:ℝ) ≤ 1-u) j
  have jj : (j:ℝ) ≤ 13 := by exact_mod_cast hj
  have den : 1-13*g/28 ≤ (1-u)^j := by
    have sc : u ≤ g/28 := rates.scale
    linarith only [bern,mul_le_mul_of_nonneg_right jj up,sc]
  constructor
  · rw [inv_pow]
    exact (inv_le_comm₀ (pow_pos bp j) (by norm_num : (0:ℝ)<128)).mpr
      (by change (128:ℝ)⁻¹ ≤ (1-u)^j; linarith only [den,rates.gap_cap])
  · apply (div_le_iff₀ (pow_pos bp j)).mpr
    have rate := mul_le_mul_of_nonneg_left den (by linarith only [rates.gap_cap] : 0 ≤ 1-g/2)
    have cost : ℓ*k ≤ g/28 := by linarith only [rates.scale,kp]
    change 1-g+ℓ*k ≤ (1-g/2)*(1-u)^j
    nlinarith only [cost,rate,sq_nonneg g]

theorem smooth_base_at_order {n₀ : ℕ} (high : ContDiff ℝ (n₀:ℕ∞ω) (fun s : Plane × ℝ => (E s.2 s.1,P s.1 s.2)))
    {u : ℝ} {j : ℕ∞ω} (s : GraphInverse E S u e) (up : 0 ≤ u) (small : u ≤ 1/2)
    (hj : j ≠ 0) (j7 : j ≤ n₀) (reg : ContDiff ℝ j S) :
    ContDiff ℝ j (e : Plane → Plane) ∧ ContDiff ℝ j (e.symm : Plane → Plane) := by
  have eq : (e : Plane → Plane) = fun z => E (S z) z := funext s.forward
  have fwd : ContDiff ℝ j (e : Plane → Plane) := by
    rw [eq]; exact (high.fst.of_le j7).comp (contDiff_id.prodMk reg)
  exact ⟨fwd,s.contDiff_symm up small hj fwd⟩

/-- Tangent iteration with the actual predecessor. This version of
the graph_c_succ argument in AdmissionGraphRegular uses only the finite strip blocks. -/
private theorem strip_c_succ (c : StripMap U E P ν h A κ C)
    {n₀ : ℕ} (high : ContDiff ℝ (n₀:ℕ∞ω) (fun s : Plane × ℝ => (E s.2 s.1,P s.1 s.2)))
    (ord : n₀ ≤ 13)
    (rates : ClosingGap (C*h*ν) (C*h) (1-κ*h) ℓ (κ*h))
    (step : GraphStep E P (C*h*ν) (1-κ*h) ℓ S e) {j : ℕ} (jpos : 1 ≤ j) (jcap : j+1 ≤ n₀) (cS : ContDiff ℝ (↑j) S)
    (tangent : invariantTangent (fun p => E p.2 p.1) (fun p => P p.1 p.2) S e (fderiv ℝ S))
    (bound : ∀ z, ‖fderiv ℝ S z‖ ≤ ℓ) (hp : 0 < h) (κp : 0 < κ) (cp : 0 ≤ C)
    (vp : 0 ≤ ν) (lp : 0 < ℓ) : ContDiff ℝ (↑(j+1)) S := by
  have j1 : (1 : ℕ∞ω) ≤ ↑j := by exact_mod_cast jpos
  have jnz : (↑j : ℕ∞ω) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have nzn : (↑(j+1) : ℕ∞ω) ≠ 0 := by exact_mod_cast (show j+1 ≠ 0 by omega)
  have c1 : ContDiff ℝ 1 S := cS.of_le j1
  let k := C*h*ν
  let m := 1-κ*h
  let β := 1-k*(1+ℓ)
  let N := m+ℓ*k
  have kp : 0 ≤ k := mul_nonneg (mul_nonneg cp hp.le) vp
  have mp : 0 ≤ m := by dsimp [m]; linarith only [rates.gap_cap]
  have βp : 0 < β := by dsimp [β,k]; linarith only [rates.small]
  have Np : 0 ≤ N := add_nonneg mp (mul_nonneg lp.le kp)
  have inv1 : 1 ≤ β⁻¹ := (one_le_inv₀ βp).mpr (sub_le_self _ (mul_nonneg kp (by linarith)))
  have gap : N/β*(β⁻¹)^j < 1 := by
    rw [show N/β*(β⁻¹)^j = N/β^(j+1) by
      rw [div_eq_mul_inv,div_eq_mul_inv,← inv_pow,pow_succ]; ring]
    exact ((strip_powers rates kp lp.le (j+1) (by omega)).2).trans_lt (by linarith only [mul_pos κp hp])
  let T₀ := fun s : Plane × ℝ => E s.2 s.1
  let V := fun s : Plane × ℝ => P s.1 s.2
  let inc := fun s : Plane × ℝ => T₀ s-s.1
  have ambient := high.of_le (show (↑(j+1) : ℕ∞ω) ≤ n₀ by
    exact_mod_cast (show j+1 ≤ n₀ by omega))
  have tr : ContDiff ℝ (↑(j+1)) T₀ := ambient.fst
  have vr : ContDiff ℝ (↑(j+1)) V := ambient.snd
  have ur : ContDiff ℝ (↑(j+1)) inc := tr.sub contDiff_fst
  obtain ⟨_,er⟩ := smooth_base_at_order high step.inverse (mul_nonneg kp (by linarith)) rates.small
    jnz (by exact_mod_cast (show j ≤ n₀ by omega)) cS
  let H := fderiv ℝ S
  let source := fun y => (e.symm y,S (e.symm y))
  let data := fun y => (fderiv ℝ inc (source y),fderiv ℝ V (source y))
  have sc : ContDiff ℝ (↑j) source := er.prodMk (cS.comp er)
  have dr : ContDiff ℝ (↑j) data := ((ur.fderiv_right (by simp [Nat.cast_add])).comp sc).prodMk
    ((vr.fderiv_right (by simp [Nat.cast_add])).comp sc)
  have base (y) : Columns (data y).1 k k := columns_of_secants kp kp (ur.differentiable nzn)
    c.blocks.base (fun z t v => by
      simpa only [inc,T₀,sub_sub_sub_cancel_right] using c.blocks.height z t v) _ _
  have normal (y) : Columns (data y).2 (C*h) m :=
    columns_of_secants (mul_nonneg cp hp.le) mp (vr.differentiable nzn)
      c.blocks.normalBase c.blocks.normalHeight _ _
  have slopes (y) := push_bounds (base y) (normal y) rates.small rates.cone kp mp lp
  have compat (y) : H y = pushSlope (data y,H (e.symm y)) := by
    let z := e.symm y
    let s := H z
    have ez : e z = y := e.apply_symm_apply _
    have fixed := tangent z
    change (fderiv ℝ V (z,S z)).comp (graphPlane s) = (H (e z)).comp
      ((fderiv ℝ T₀ (z,S z)).comp (graphPlane s)) at fixed
    have da := ((tr.differentiable nzn (z,S z)).hasFDerivAt.sub hasFDerivAt_fst).fderiv
    have proj : (ContinuousLinearMap.fst ℝ Plane ℝ).comp (graphPlane s) = ContinuousLinearMap.id ℝ Plane :=
      ContinuousLinearMap.ext fun _ => rfl
    have jac : (fderiv ℝ T₀ (z,S z)).comp (graphPlane s) = baseJac (data y) s := by
      unfold baseJac
      rw [row_eq]
      change _ = _ + (fderiv ℝ inc (z,S z)).comp _
      rw [show fderiv ℝ inc (z,S z) = _ from da,ContinuousLinearMap.sub_comp,proj]
      abel
    rw [ez,jac] at fixed
    have inv := (slopes y s (bound z)).1
    change (baseJac (data y) s).IsInvertible at inv
    change H y = (row (data y).2 s).comp (baseJac (data y) s).inverse
    rw [row_eq,show (fderiv ℝ V (source y)).comp (graphPlane s) = _ from fixed,
      ContinuousLinearMap.comp_assoc,inv.self_comp_inverse,ContinuousLinearMap.comp_id]
  have edir (y) : ‖fderiv ℝ (e.symm : Plane → Plane) y‖ ≤ β⁻¹ :=
    norm_fderiv_le_of_lip' ℝ (inv_nonneg.mpr βp.le) (Eventually.of_forall fun t => by
      rw [← div_eq_inv_mul]
      apply (le_div_iff₀ βp).mpr
      rw [mul_comm _ β]
      exact step.inverse.lower t y)
  have compactBox : IsCompact (chartRectangle U) := isCompact_Icc.prod isCompact_Icc
  have hreg : ContDiff ℝ (↑j) H := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    obtain ⟨radius,rx,inside⟩ := compactBox.isBounded.subset_ball_lt ‖x‖ (0:Plane)
    let O := ball (0:Plane) radius
    have own : x ∈ O := mem_ball_zero_iff.mpr rx
    have compact : IsCompact (closure O) := (isBounded_ball (x := (0:Plane)) (r := radius)).isCompact_closure
    have maps : MapsTo e.symm O O := by
      intro y hy
      by_contra outside
      let z := e.symm y
      have id : e z = z := by
        rw [step.inverse.forward,baseOnGraph]
        exact (c.exterior z (fun hz => outside (inside hz)) (S z)).1
      apply outside
      change z ∈ O
      rw [← id]
      exact (e.apply_symm_apply y).symm ▸ hy
    have ext1 {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Plane → Y}
        (r : ContDiff ℝ (↑j) f) : PaperLib.Dynamics.ContDiffExtOn (closure O) O j f :=
      PaperLib.Dynamics.contDiffExtOn_of_contDiffOn isOpen_univ (subset_univ _) subset_closure r.contDiffOn
    have extH := PaperLib.Dynamics.contDiffExtOn_compFixedPoint (ψ := (e.symm : Plane → Plane))
      (p := data) (F := pushSlope) (u := H) (W := invertiblePlanes) (k := j) (R := ℓ) (C := β⁻¹)
      (κ := N/β) isOpen_ball compact open_planes
      (by rintro ⟨_,s⟩ ⟨⟨y,_,rfl⟩,hs⟩; exact (slopes y s (mem_closedBall_zero_iff.mp hs)).1)
      lp.le inv1 (div_nonneg Np βp.le) gap maps (ext1 er) (fun _ y _ => edir y) (ext1 dr)
      (fun q hq => (push_smooth_infty hq).of_le (by simp) |>.contDiffWithinAt)
      (fun y _ s hs => mem_closedBall_zero_iff.mpr (slopes y s (mem_closedBall_zero_iff.mp hs)).2.1)
      (fun _ y _ s hs => (slopes y s (mem_closedBall_zero_iff.mp hs)).2.2)
      (c1.continuous_fderiv one_ne_zero).continuousOn (fun y _ => mem_closedBall_zero_iff.mpr (bound y)) (fun y _ => compat y)
    exact (extH.contDiffOn isOpen_ball subset_closure).contDiffAt (isOpen_ball.mem_nhds own)
  rw [Nat.cast_add,Nat.cast_one]
  exact contDiff_succ_iff_fderiv.mpr ⟨c1.differentiable one_ne_zero,by simp,hreg⟩

theorem StripMap.smooth_graph (c : StripMap U E P ν h A κ C)
    {n₀ : ℕ} (hpos : 1 ≤ n₀) (high : ContDiff ℝ (n₀:ℕ∞ω) (fun s : Plane × ℝ => (E s.2 s.1,P s.1 s.2)))
    (ord : n₀ ≤ 13)
    (rates : ClosingGap (C*h*ν) (C*h) (1-κ*h) ℓ (κ*h))
    (step : GraphStep E P (C*h*ν) (1-κ*h) ℓ S e) (slope : graphSlope ℓ S)
    (fixed : invariantStripGraph E P A S) (hp : 0 < h) (κp : 0 < κ) (cp : 0 ≤ C)
    (vp : 0 ≤ ν) (lp : 0 < ℓ) :
    ContDiff ℝ (n₀:ℕ∞ω) S ∧ ∀ z, ‖fderiv ℝ S z‖ ≤ ℓ := by
  have ch := mul_nonneg cp hp.le
  have k0 := mul_nonneg ch vp
  have m0 : 0 ≤ 1-κ*h := by linarith only [rates.gap_cap]
  have gap : (1-κ*h)+ℓ*(C*h*ν) < 1-(C*h*ν)*(1+ℓ) := by
    linarith only [rates.normal,rates.scale,mul_pos κp hp]
  have reg := c.reg.of_le (show (1 : ℕ∞ω) ≤ 7 by decide)
  have lip : LipschitzWith ⟨ℓ,lp.le⟩ S := LipschitzWith.of_dist_le_mul fun z x => by
    change |S z-S x| ≤ ℓ*dist z x
    rw [dist_eq_norm]
    exact slope z x
  have fw (z) : S (e z) = P z (S z) := by rw [step.inverse.forward]; exact fixed.2.1 z
  obtain ⟨H,cont,bound,compat⟩ := GraphTangent.exists_section c.blocks reg.fst reg.snd
    lip.continuous e k0 ch m0 lp.le rates.cone (by linarith only [gap])
  have derivative := GraphTangent.hasFDerivAt_of_invariantTangent c.blocks
    (reg.fst.differentiable one_ne_zero) (reg.snd.differentiable one_ne_zero)
    step.inverse fw slope bound compat k0 m0 lp.le gap
  have diff : Differentiable ℝ S := fun z => (derivative z).differentiableAt
  have dH : fderiv ℝ S = H := funext fun z => (derivative z).fderiv
  have c1 := contDiff_one_iff_fderiv.mpr ⟨diff,dH ▸ cont⟩
  have cone (z) : ‖fderiv ℝ S z‖ ≤ ℓ := dH ▸ bound z
  have regular (j : ℕ) (h1 : 1≤j) (h7 : j≤n₀) : ContDiff ℝ (↑j) S := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases j0 : j=0
      · subst j; exact c1
      · exact strip_c_succ c high ord rates step (by omega) (by omega)
          (ih (by omega) (by omega)) (by rw [dH]; exact compat) cone hp κp cp vp lp
  exact ⟨regular n₀ hpos le_rfl,cone⟩

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
