module
public import RKPilot.GeneralTableau.AdmissionStripJets
public import InvariantGraphC2
import all InvariantGraphC2
import all RKPilot.GeneralTableau.GraphTransform

/-! Higher regularity of the same invariant tangent section on the
actual completed collar. The original ClosingGap inequalities through
order seven suffice. In particular these are not higher-regularity
assumptions on the selected graph. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.GraphTangent
open Set Metric Filter Physical
open scoped Topology ContDiff
noncomputable section

private theorem row_smooth_infty {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ContDiff ℝ ∞ (fun q : (Plane × ℝ →L[ℝ] Y) × (Plane →L[ℝ] ℝ) => row q.1 q.2) := by
  unfold row
  exact (contDiff_fst.clm_comp contDiff_const).add ((contDiff_fst.clm_comp contDiff_const).clm_comp contDiff_snd)

private theorem baseJac_smooth_infty :
    ContDiff ℝ ∞ (fun q : Blocks × Slope => baseJac q.1 q.2) :=
  contDiff_const.add (row_smooth_infty.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))

private theorem push_smooth_infty {q : Blocks × Slope} (inv : q ∈ invertiblePlanes) :
    ContDiffAt ℝ ∞ pushSlope q := by
  have J : (baseJac q.1 q.2).IsInvertible := inv
  have base := J.contDiffAt_map_inverse (n := ∞)
  exact (row_smooth_infty.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contDiffAt.clm_comp
    (show ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse ∘ (fun t : Blocks × Slope => baseJac t.1 t.2)) q
      from ContDiffAt.comp (g := ContinuousLinearMap.inverse) q base baseJac_smooth_infty.contDiffAt)

/-- Upgrade the unique tangent section one full joint derivative at a
time, at the same positive step. Its fiber contraction constant is
N/β and the predecessor differential has norm at most 1/β. -/
theorem graph_c_succ {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
    {w : Wing} {d ν h A κ C ℓ K : ℝ} {a1 : 1 ≤ A} {χ : Plane → ℝ}
    {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ} {D : (Plane × ℝ) ≃ₜ (Plane × ℝ)}
    {S : Plane → ℝ} {e : Plane ≃ₜ Plane} (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    (cut : ChartCutoff U w χ K) (rates : ClosingGap (C*h*ν) (C*h) (1-κ*h) ℓ (κ*h))
    (step : GraphStep E P (C*h*ν) (1-κ*h) ℓ S e) {j : ℕ} (jpos : 1 ≤ j) (jcap : j ≤ 6) (cS : ContDiff ℝ (↑j) S)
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
    exact (rates.powers (j+1) (by omega)).trans_lt (by linarith only [mul_pos κp hp])
  let T₀ := fun s : Plane × ℝ => E s.2 s.1
  let V := fun s : Plane × ℝ => P s.1 s.2
  let inc := fun s : Plane × ℝ => T₀ s-s.1
  have eq : (D : _ → _) = fun s => (T₀ s,V s) := funext fun s => c.forward s.1 s.2
  have ambient := c.smooth.of_le (show (↑(j+1) : ℕ∞ω) ≤ ∞ by simp)
  rw [eq] at ambient
  have tr : ContDiff ℝ (↑(j+1)) T₀ := ambient.fst
  have vr : ContDiff ℝ (↑(j+1)) V := ambient.snd
  have ur : ContDiff ℝ (↑(j+1)) inc := tr.sub contDiff_fst
  obtain ⟨_,er,_⟩ := c.graph_regularity step.inverse (mul_nonneg kp (by linarith)) rates.small
    jnz (by simp) cS
  let H := fderiv ℝ S
  let source := fun y => (e.symm y,S (e.symm y))
  let data := fun y => (fderiv ℝ inc (source y),fderiv ℝ V (source y))
  have sc : ContDiff ℝ (↑j) source := er.prodMk (cS.comp er)
  have dr : ContDiff ℝ (↑j) data := ((ur.fderiv_right (by simp [Nat.cast_add])).comp sc).prodMk
    ((vr.fderiv_right (by simp [Nat.cast_add])).comp sc)
  have base (y) : Columns (data y).1 k k := columns_of_secants kp kp (ur.differentiable nzn)
    c.graphBlocks.base (fun z t v => by
      simpa only [inc,T₀,sub_sub_sub_cancel_right] using c.graphBlocks.height z t v) _ _
  have normal (y) : Columns (data y).2 (C*h) m :=
    columns_of_secants (mul_nonneg cp hp.le) mp (vr.differentiable nzn)
      c.graphBlocks.normalBase c.graphBlocks.normalHeight _ _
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
      have zero : χ z = 0 := by
        by_contra nz
        obtain ⟨hx,hL⟩ := cut.support z nz
        exact outside (inside ⟨abs_le.mp hx.1,hL⟩)
      have id : e z = z := by rw [step.inverse.forward,baseOnGraph,c.fixed.cutoff,zero]; simp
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


/-- All base derivatives needed for the mixed norm of Definition 3.3
exist on the actual invariant strip, with order seven available. -/
theorem graph_c7 {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
    {w : Wing} {d ν h A κ C ℓ K : ℝ} {a1 : 1 ≤ A} {χ : Plane → ℝ}
    {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ} {D : (Plane × ℝ) ≃ₜ (Plane × ℝ)}
    {S : Plane → ℝ} {e : Plane ≃ₜ Plane} (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    (cut : ChartCutoff U w χ K) (rates : ClosingGap (C*h*ν) (C*h) (1-κ*h) ℓ (κ*h))
    (step : GraphStep E P (C*h*ν) (1-κ*h) ℓ S e) (c1 : ContDiff ℝ 1 S)
    (tangent : invariantTangent (fun p => E p.2 p.1) (fun p => P p.1 p.2) S e (fderiv ℝ S))
    (bound : ∀ z, ‖fderiv ℝ S z‖ ≤ ℓ) (hp : 0 < h) (κp : 0 < κ) (cp : 0 ≤ C)
    (vp : 0 ≤ ν) (lp : 0 < ℓ) : ContDiff ℝ 7 S := by
  have C (j : ℕ) (h1 : 1≤j) (h7 : j≤7) : ContDiff ℝ (↑j) S := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases j0 : j=0
      · subst j; exact c1
      · exact graph_c_succ c cut rates step (by omega) (by omega)
          (ih (by omega) (by omega)) tangent bound hp κp cp vp lp
  exact C 7 (by decide) le_rfl

end
end RKPilot.SmallStep.CompactFold.GraphTangent
