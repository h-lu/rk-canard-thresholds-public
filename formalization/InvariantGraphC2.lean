module
public import RKPilot.GeneralTableau.GraphSecondEquation
public import PaperLib.Dynamics.Flow.Fenichel.FiberContraction
import all RKPilot.GeneralTableau.GraphTangent
import all RKPilot.GeneralTableau.GraphTransform

/-! Regularity of the existing tangent section at a fixed positive RK step. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter Physical
open scoped Topology ContDiff
noncomputable section

namespace GraphTangent
private abbrev Slope := Plane →L[ℝ] ℝ
private abbrev Blocks := (Plane × ℝ →L[ℝ] Plane) × (Plane × ℝ →L[ℝ] ℝ)

/-- The base differential on a trial tangent plane and the corresponding
slope at its target. The first block is the derivative of the base increment. -/
private def baseJac (p : Blocks) (s : Slope) := ContinuousLinearMap.id ℝ Plane + row p.1 s
private def pushSlope (q : Blocks × Slope) := (row q.1.2 q.2).comp (baseJac q.1 q.2).inverse
private def invertiblePlanes : Set (Blocks × Slope) := {q | (baseJac q.1 q.2).IsInvertible}

private theorem row_smooth {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ContDiff ℝ 2 (fun q : (Plane × ℝ →L[ℝ] Y) × Slope => row q.1 q.2) := by
  unfold row
  exact (contDiff_fst.clm_comp contDiff_const).add ((contDiff_fst.clm_comp contDiff_const).clm_comp contDiff_snd)

private theorem baseJac_smooth : ContDiff ℝ 2 (fun q : Blocks × Slope => baseJac q.1 q.2) :=
  contDiff_const.add (row_smooth.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))

private theorem open_planes : IsOpen invertiblePlanes :=
  ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage baseJac_smooth.continuous

private theorem push_smooth {q : Blocks × Slope} (inv : q ∈ invertiblePlanes) :
    ContDiffAt ℝ 2 pushSlope q := by
  have J : (baseJac q.1 q.2).IsInvertible := inv
  have base := J.contDiffAt_map_inverse (n := 2)
  exact (row_smooth.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contDiffAt.clm_comp
    (show ContDiffAt ℝ 2 (ContinuousLinearMap.inverse ∘ (fun t : Blocks × Slope => baseJac t.1 t.2)) q
      from ContDiffAt.comp (g := ContinuousLinearMap.inverse) q base baseJac_smooth.contDiffAt)

private theorem jac_inverse {p : Blocks} {s : Slope} {u : ℝ}
    (small : u ≤ 1/2) (bd : ‖row p.1 s‖ ≤ u) :
    (baseJac p s).IsInvertible ∧ ‖(baseJac p s).inverse‖ ≤ (1-u)⁻¹ := by
  have pos : 0 < 1-u := by linarith
  obtain ⟨L,hL,_⟩ := A06.inverse_of_half (-row p.1 s) (by simpa only [norm_neg] using bd.trans small)
  have eq : L.toContinuousLinearMap = baseJac p s := by change L.toContinuousLinearMap = 1+row p.1 s; simpa only [sub_neg_eq_add] using hL
  refine ⟨⟨L,eq⟩,?_⟩
  rw [← eq,ContinuousLinearMap.inverse_equiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr pos.le)
  intro y
  let x := L.symm y
  have fw : x+row p.1 s x = y := by
    change baseJac p s x = y
    rw [← eq]
    exact L.apply_symm_apply y
  have iden : x = y-row p.1 s x := by rw [← fw,add_sub_cancel_right]
  have tri : ‖x‖ ≤ ‖y‖+‖row p.1 s x‖ := calc
    ‖x‖ = ‖y-row p.1 s x‖ := congrArg norm iden
    _ ≤ _ := norm_sub_le ..
  change ‖x‖ ≤ (1-u)⁻¹*‖y‖
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ pos).mpr
  linarith only [tri,(row p.1 s).le_of_opNorm_le bd x]

private theorem push_identity {p : Blocks} {s : Slope} (inv : (baseJac p s).IsInvertible) :
    (pushSlope (p,s)).comp (baseJac p s) = row p.2 s := by
  rw [pushSlope,ContinuousLinearMap.comp_assoc,inv.inverse_comp_self,ContinuousLinearMap.comp_id]

set_option maxHeartbeats 1200000 in
/-- The derivative of the slope update in its slope argument costs N/β.
Comparison first uses the target slope, then the inverse at the source. -/
private theorem push_bounds {p : Blocks} {k b m ℓ : ℝ} (base : Columns p.1 k k)
    (normal : Columns p.2 b m) (small : k*(1+ℓ) ≤ 1/2) (cone : b+m*ℓ ≤ ℓ*(1-k*(1+ℓ)))
    (kp : 0 ≤ k) (mp : 0 ≤ m) (lp : 0 < ℓ) :
    let β := 1-k*(1+ℓ)
    ∀ s : Slope, ‖s‖ ≤ ℓ → (p,s) ∈ invertiblePlanes ∧ ‖pushSlope (p,s)‖ ≤ ℓ ∧
      ‖(fderiv ℝ pushSlope (p,s)).comp (.inr ℝ Blocks Slope)‖ ≤ (m+ℓ*k)/β := by
  let u := k*(1+ℓ)
  let β := 1-u
  let N := m+ℓ*k
  have βp : 0 < β := by dsimp [β,u]; linarith
  have Np : 0 ≤ N := add_nonneg mp (mul_nonneg lp.le kp)
  have J {s : Slope} (hs : ‖s‖ ≤ ℓ) := jac_inverse (p := p) (s := s) small
    ((base.bound hs).trans_eq (by ring : k+k*ℓ = u))
  have image {s : Slope} (hs : ‖s‖ ≤ ℓ) : ‖pushSlope (p,s)‖ ≤ ℓ := by
    have d := (ContinuousLinearMap.opNorm_comp_le (row p.2 s) (baseJac p s).inverse).trans
      (mul_le_mul ((normal.bound hs).trans cone) (J hs).2 (norm_nonneg _) (mul_nonneg lp.le βp.le))
    exact d.trans_eq (by change ℓ*β*β⁻¹ = ℓ; field_simp)
  have compare {s t : Slope} (hs : ‖s‖ ≤ ℓ) (ht : ‖t‖ ≤ ℓ) :
      ‖pushSlope (p,s)-pushSlope (p,t)‖ ≤ N/β*‖s-t‖ := by
    let Y := pushSlope (p,s)-pushSlope (p,t)
    have changeBase : baseJac p s-baseJac p t = row p.1 s-row p.1 t := add_sub_add_left_eq_sub ..
    have eq : Y.comp (baseJac p s) = (row p.2 s-row p.2 t) -
        (pushSlope (p,t)).comp (baseJac p s-baseJac p t) := by
      dsimp only [Y]
      rw [ContinuousLinearMap.sub_comp,push_identity (J hs).1,ContinuousLinearMap.comp_sub,
        push_identity (J ht).1]
      abel
    have undo : (Y.comp (baseJac p s)).comp (baseJac p s).inverse = Y := by
      rw [ContinuousLinearMap.comp_assoc,(J hs).1.self_comp_inverse,ContinuousLinearMap.comp_id]
    have cost := (ContinuousLinearMap.opNorm_comp_le (pushSlope (p,t)) (baseJac p s-baseJac p t)).trans
      (mul_le_mul (image ht) (changeBase ▸ base.change (le_refl ‖s-t‖)) (norm_nonneg _) lp.le)
    have src : ‖Y.comp (baseJac p s)‖ ≤ N*‖s-t‖ := by
      rw [eq]
      exact (norm_sub_le ..).trans ((add_le_add (normal.change (le_refl ‖s-t‖)) cost).trans_eq (by dsimp [N]; ring))
    change ‖Y‖ ≤ _
    rw [← undo]
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans
      ((mul_le_mul src (J hs).2 (norm_nonneg _) (mul_nonneg Np (norm_nonneg _))).trans_eq (by
        change N*‖s-t‖*β⁻¹ = N/β*‖s-t‖; ring))
  let f := fun s => pushSlope (p,s)
  let D := closedBall (0:Slope) ℓ
  have reg {s : Slope} (hs : s ∈ D) : ContDiffAt ℝ 2 f s :=
    (push_smooth (J (mem_closedBall_zero_iff.mp hs)).1).comp s (contDiffAt_const.prodMk contDiffAt_id)
  have ext : closure (ball (0:Slope) ℓ) = D := closure_ball _ lp.ne'
  have onBall (s) (hs : s ∈ ball (0:Slope) ℓ) : ‖fderiv ℝ f s‖ ≤ N/β :=
    norm_fderiv_le_of_lip' ℝ (div_nonneg Np βp.le) (by
      filter_upwards [isOpen_ball.mem_nhds hs] with t ht
      exact compare (mem_closedBall_zero_iff.mp (ball_subset_closedBall ht))
        (mem_closedBall_zero_iff.mp (ball_subset_closedBall hs)))
  have cont : ContinuousOn (fun s => ‖fderiv ℝ f s‖) D :=
    fun s hs => ((reg hs).continuousAt_fderiv (by decide)).norm.continuousWithinAt
  dsimp only
  intro s hs
  have mem : s ∈ D := mem_closedBall_zero_iff.mpr hs
  have inv := (J hs).1
  have bound := le_on_closure onBall (ext ▸ cont) continuousOn_const (ext ▸ mem)
  have df := ((push_smooth (q := (p,s)) inv).differentiableAt (by decide)).hasFDerivAt.comp s
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p s)
  exact ⟨inv,image hs,by change ‖_‖ ≤ N/β; rw [← df.fderiv]; exact bound⟩

/-- The previous graph theorem already identifies the continuous section H
with DS. At a fixed step the compact-domain fiber theorem differentiates H
over the very same predecessor. -/
theorem graph_c2 {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
    {w : Wing} {d ν h A κ C ℓ K : ℝ} {a1 : 1 ≤ A} {χ : Plane → ℝ}
    {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ} {D : (Plane × ℝ) ≃ₜ (Plane × ℝ)}
    {S : Plane → ℝ} {e : Plane ≃ₜ Plane} (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    (cut : ChartCutoff U w χ K) (rates : ClosingGap (C*h*ν) (C*h) (1-κ*h) ℓ (κ*h))
    (step : GraphStep E P (C*h*ν) (1-κ*h) ℓ S e) (c1 : ContDiff ℝ 1 S)
    (tangent : invariantTangent (fun p => E p.2 p.1) (fun p => P p.1 p.2) S e (fderiv ℝ S))
    (bound : ∀ z, ‖fderiv ℝ S z‖ ≤ ℓ) (hp : 0 < h) (κp : 0 < κ) (cp : 0 ≤ C)
    (vp : 0 ≤ ν) (lp : 0 < ℓ) : ContDiff ℝ 2 S := by
  let k := C*h*ν
  let m := 1-κ*h
  let β := 1-k*(1+ℓ)
  let N := m+ℓ*k
  have kp : 0 ≤ k := mul_nonneg (mul_nonneg cp hp.le) vp
  have mp : 0 ≤ m := by dsimp [m]; linarith only [rates.gap_cap]
  have βp : 0 < β := by dsimp [β,k]; linarith only [rates.small]
  have Np : 0 ≤ N := add_nonneg mp (mul_nonneg lp.le kp)
  have inv1 : 1 ≤ β⁻¹ := (one_le_inv₀ βp).mpr (sub_le_self _ (mul_nonneg kp (by linarith)))
  have gap : N/β*(β⁻¹)^1 < 1 := by
    rw [pow_one,show N/β*β⁻¹ = N/β^2 by rw [div_eq_mul_inv,div_eq_mul_inv,← inv_pow,pow_two,mul_assoc]]
    exact (rates.powers 2 (by decide)).trans_lt (by linarith only [mul_pos κp hp])
  let T₀ := fun s : Plane × ℝ => E s.2 s.1
  let V := fun s : Plane × ℝ => P s.1 s.2
  let inc := fun s : Plane × ℝ => T₀ s-s.1
  have eq : (D : _ → _) = fun s => (T₀ s,V s) := funext fun s => c.forward s.1 s.2
  have ambient := c.smooth.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  rw [eq] at ambient
  have tr : ContDiff ℝ 2 T₀ := ambient.fst
  have vr : ContDiff ℝ 2 V := ambient.snd
  have ur : ContDiff ℝ 2 inc := tr.sub contDiff_fst
  obtain ⟨_,er,_⟩ := c.graph_regularity step.inverse (mul_nonneg kp (by linarith)) rates.small
    one_ne_zero (by simp) c1
  let H := fderiv ℝ S
  let source := fun y => (e.symm y,S (e.symm y))
  let data := fun y => (fderiv ℝ inc (source y),fderiv ℝ V (source y))
  have sc : ContDiff ℝ 1 source := er.prodMk (c1.comp er)
  have dr : ContDiff ℝ 1 data := ((ur.fderiv_right (by norm_num)).comp sc).prodMk
    ((vr.fderiv_right (by norm_num)).comp sc)
  have base (y) : Columns (data y).1 k k := columns_of_secants kp kp (ur.differentiable (by decide))
    c.graphBlocks.base (fun z t v => by
      simpa only [inc,T₀,sub_sub_sub_cancel_right] using c.graphBlocks.height z t v) _ _
  have normal (y) : Columns (data y).2 (C*h) m :=
    columns_of_secants (mul_nonneg cp hp.le) mp (vr.differentiable (by decide))
      c.graphBlocks.normalBase c.graphBlocks.normalHeight _ _
  have slopes (y) := push_bounds (base y) (normal y) rates.small rates.cone kp mp lp
  have compat (y) : H y = pushSlope (data y,H (e.symm y)) := by
    let z := e.symm y
    let s := H z
    have ez : e z = y := e.apply_symm_apply _
    have fixed := tangent z
    change (fderiv ℝ V (z,S z)).comp (graphPlane s) = (H (e z)).comp
      ((fderiv ℝ T₀ (z,S z)).comp (graphPlane s)) at fixed
    have da := ((tr.differentiable (by decide) (z,S z)).hasFDerivAt.sub hasFDerivAt_fst).fderiv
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
  have hreg : ContDiff ℝ 1 H := by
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
        (r : ContDiff ℝ 1 f) : PaperLib.Dynamics.ContDiffExtOn (closure O) O 1 f :=
      PaperLib.Dynamics.contDiffExtOn_of_contDiffOn isOpen_univ (subset_univ _) subset_closure r.contDiffOn
    have extH := PaperLib.Dynamics.contDiffExtOn_compFixedPoint (ψ := (e.symm : Plane → Plane))
      (p := data) (F := pushSlope) (u := H) (W := invertiblePlanes) (k := 1) (R := ℓ) (C := β⁻¹)
      (κ := N/β) isOpen_ball compact open_planes
      (by rintro ⟨_,s⟩ ⟨⟨y,_,rfl⟩,hs⟩; exact (slopes y s (mem_closedBall_zero_iff.mp hs)).1)
      lp.le inv1 (div_nonneg Np βp.le) gap maps (ext1 er) (fun _ y _ => edir y) (ext1 dr)
      (fun q hq => (push_smooth hq).of_le (by norm_num) |>.contDiffWithinAt)
      (fun y _ s hs => mem_closedBall_zero_iff.mpr (slopes y s (mem_closedBall_zero_iff.mp hs)).2.1)
      (fun _ y _ s hs => (slopes y s (mem_closedBall_zero_iff.mp hs)).2.2)
      (c1.continuous_fderiv one_ne_zero).continuousOn (fun y _ => mem_closedBall_zero_iff.mpr (bound y)) (fun y _ => compat y)
    exact (extH.contDiffOn isOpen_ball subset_closure).contDiffAt (isOpen_ball.mem_nhds own)
  exact contDiff_succ_iff_fderiv.mpr ⟨c1.differentiable one_ne_zero,by simp,hreg⟩

end GraphTangent

variable {n : ℕ} {ρ Ω : Radii} {G : Set (Data ρ)}

/-- At a fixed positive step the graph vanishes outside the compact cutoff
rectangle. Its continuous Hessian therefore has a finite global supremum. -/
theorem coupledChart.graph_curvature_bounded {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
    {w : Wing} {d ν h A κ C K : ℝ} {a1 : 1 ≤ A} {χ : Plane → ℝ} {E P D} {S : Plane → ℝ}
    (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D) (cut : ChartCutoff U w χ K)
    (fixed : invariantStripGraph E P A S) (reg : ContDiff ℝ 2 S) (gap : 0 < κ*h) :
    ∃ M ≥ (0:ℝ), ∀ z, ‖iteratedFDeriv ℝ 2 S z‖ ≤ M := by
  have compact : IsCompact (chartRectangle U) := isCompact_Icc.prod isCompact_Icc
  have supp : HasCompactSupport S := by
    apply HasCompactSupport.intro' compact compact.isClosed
    intro z hz
    have zero : χ z = 0 := by
      by_contra nz
      obtain ⟨hx,hL⟩ := cut.support z nz
      exact hz ⟨abs_le.mp hx.1,hL⟩
    have fw : E (S z) z = z := by rw [c.fixed.cutoff,zero]; simp
    have eq_z := fixed.2.1 z
    change S (E (S z) z) = P z (S z) at eq_z
    rw [fw,(c.normal_formula z).1 (S z) ((fixed.1 z).trans (by linarith))] at eq_z
    simp only [zero,zero_mul,add_zero] at eq_z
    exact (mul_eq_zero.mp (by linarith only [eq_z] : κ*h*S z = 0)).resolve_left gap.ne'
  obtain ⟨M,hm⟩ := reg.continuous_iteratedFDeriv'.bounded_above_of_compact_support (supp.iteratedFDeriv 2)
  exact ⟨M,(norm_nonneg _).trans (hm 0),hm⟩

/-- The second jet of the selected strip graph and its actual RK step, at a
fixed positive pair of parameters. Only the transverse forcing has a uniform
estimate here. The other entries still satisfy the exact invariance equation. -/
structure collarSecondGraph (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform) (w : Wing)
    (d ν h A κ C C₂ ℓ : ℝ) (a1 : 1 ≤ A) (χ : Plane → ℝ) (E : ℝ → Plane ≃ₜ Plane)
    (P : Plane → ℝ → ℝ) (D : (Plane × ℝ) ≃ₜ (Plane × ℝ)) (S : Plane → ℝ) (e : Plane ≃ₜ Plane) : Prop where
  chart : coupledChart T J φ U w d ν h A κ C a1 χ E P D
  step : GraphStep E P (C*h*ν) (1-κ*h) ℓ S e
  strip : ∀ z, |S z| ≤ A-h
  invariant : invariantStripGraph E P A S
  unique : ∀ Q, invariantStripGraph E P A Q → Q = S
  regular : ContDiff ℝ 2 S
  bounded_curvature : ∃ M ≥ (0:ℝ), ∀ z, ‖iteratedFDeriv ℝ 2 S z‖ ≤ M
  slope : ∀ z, ‖fderiv ℝ S z‖ ≤ min ℓ (4*C/κ)
  equation : invariantSecondJet (fun t => E t.2 t.1) (fun t => P t.1 t.2) S e
  raw : rawSecondOnBox T J φ U w d ν h A C₂
  physical : ∀ z ∈ collar U.δ w ×ˢ Icc U.Llo U.Lhi,
    let y := e z
    let height := fun t : Plane => φ t.1+ν*S t
    ContDiffAt ℝ 2 height z ∧ y.2 = z.2 ∧ e.symm (y.1,z.2) = z ∧
    (∀ q, branch (oriented T w) (vector J ν (ν*z.2)) U.stageRegion w.sign h (z.1,height z) q ↔
      q = (y.1,height y)) ∧
    transverseSecondJet (fun t : Plane × ℝ => (E t.2 t.1).1) (fun t => P t.1 t.2) (z,S z) ν h C₂ ∧
    ∀ a b : Plane, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → b.1 = 0 →
      |secondJetForcing (fun t => E t.2 t.1) (fun t => P t.1 t.2) (z,S z)
        (fderiv ℝ S z) (fderiv ℝ S y) a b| ≤ C₂*(1+ℓ)^3*h*(|a.1|+ν)

/-- The same positive-step graph and predecessor used by the C¹ theorem.
The two upper faces, all constants and the physical collar geometry are
chosen before the data, tableau member, positive radius, step and wing. -/
theorem uniform_invariant_graph_c2 (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∃ C₂ > (0:ℝ), ∃ ℓ > max 1 ℓ₀,
      ∃ A : ℝ, ∃ ap : max 1 A₀ < A, ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ,
      ∃ d > (0:ℝ), ∃ χ : Wing → Plane → ℝ,
      U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H, ∀ w,
        ∃ E P D S e, collarSecondGraph (F.atParam θ) J (φ J) U w d (r^2) h A κ C C₂ ℓ
          ((le_max_left 1 A₀).trans ap.le) (χ w) E P D S e := by
  obtain ⟨R,rp,H,hp,κ,kp,C,cp,C₂,c₂p,A,ap,U,φ,d,dp,χ,K,_,valid,region,crit,creg,cut,win,dom,family⟩ :=
    uniform_coupled_transverse_second hΩ hn F CW A₀
  let ℓ := max 1 ℓ₀+2*C/κ
  have large : max 1 ℓ₀ < ℓ := lt_add_of_pos_right _ (by positivity)
  have lp : 0 ≤ ℓ := (by norm_num : (0:ℝ) ≤ 1).trans ((le_max_left ..).trans large.le)
  have slack : 2*C ≤ κ*ℓ := by
    dsimp [ℓ]
    rw [mul_add,show κ*(2*C/κ) = 2*C by field_simp]
    linarith only [mul_nonneg kp.le ((by norm_num : (0:ℝ) ≤ 1).trans (le_max_left 1 ℓ₀))]
  let R' := min R (min 1 (κ/(28*C*(1+ℓ))))
  let H' := min H (1/(2*κ))
  have rp' : 0 < R' := lt_min rp (lt_min zero_lt_one (by positivity))
  have hp' : 0 < H' := lt_min hp (by positivity)
  have radius {r : ℝ} (hr : r ∈ Ioc 0 R') : r ∈ Ioc 0 R := ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  refine ⟨R',rp',H',hp',κ,kp,C,cp,C₂,c₂p,ℓ,large,A,ap,U,φ,d,dp,χ,valid,region,crit,
    fun J hj r hr => win J hj r (radius hr),fun r hr => dom r (radius hr),?_⟩
  intro J hJ θ r hr h hh w
  obtain ⟨jets,E,P,D,c⟩ := family J hJ θ r (radius hr) h ⟨hh.1.le,hh.2.trans (min_le_left ..)⟩ w
  have gsmall : κ*h ≤ 1/2 := by
    have cap := (le_div_iff₀ (by positivity : 0 < 2*κ)).mp (hh.2.trans (min_le_right .. : H' ≤ 1/(2*κ)))
    linarith only [cap]
  have bound := hr.2.trans (min_le_right .. : R' ≤ min 1 (κ/(28*C*(1+ℓ))))
  have r1 := bound.trans (min_le_left ..)
  have r2 : r^2 ≤ r := by nlinarith only [mul_le_mul_of_nonneg_left r1 hr.1.le]
  have cr := (le_div_iff₀ (by positivity : 0 < 28*C*(1+ℓ))).mp (r2.trans (bound.trans (min_le_right ..)))
  let k := C*h*r^2
  let m := 1-κ*h
  have k0 : 0 ≤ k := mul_nonneg (mul_nonneg cp.le hh.1.le) (sq_nonneg r)
  have m0 : 0 ≤ m := by dsimp [m]; linarith only [gsmall]
  have budget : k*(1+ℓ) ≤ κ*h/28 := by
    dsimp [k]; linarith only [mul_le_mul_of_nonneg_right cr hh.1.le]
  have rates := closing_gap k0 lp (mul_nonneg kp.le hh.1.le) gsmall budget
    (show C*h ≤ κ*h*ℓ/2 by linarith only [mul_le_mul_of_nonneg_right slack hh.1.le])
  have steps (S : Plane → ℝ) := c.graphBlocks.regraph k0 m0 lp
    (by linarith only [rates.small] : k*(1+ℓ) < 1) rates.cone (S := S)
  have contraction : m+ℓ*k < 1 := by linarith only [rates.normal,mul_pos kp hh.1]
  obtain ⟨S,slope,strip,fixed,unique⟩ := invariant_of_graph_steps
    ((by norm_num : (0:ℝ) ≤ 1).trans ((le_max_left ..).trans ap.le)) lp hh.1.le
    (add_nonneg m0 (mul_nonneg lp k0)) contraction (fun z => (c.fixed.normal.2.2.2 z).2.2.2) steps
  obtain ⟨e,step⟩ := steps S slope
  obtain ⟨c1,tangent,_,bound⟩ := c.invariant_graph_c1 rates step slope fixed hh.1 kp cp.le (sq_nonneg r) lp
  have boundℓ (z) := (bound z).trans (min_le_left ..)
  have reg := GraphTangent.graph_c2 c (cut w) rates step c1 tangent boundℓ hh.1 kp cp.le (sq_nonneg r)
    (zero_lt_one.trans_le ((le_max_left ..).trans large.le))
  let T := fun t : Plane × ℝ => E t.2 t.1
  let V := fun t : Plane × ℝ => P t.1 t.2
  have eq : (D : _ → _) = fun t => (T t,V t) := funext fun t => c.forward t.1 t.2
  have ambient := c.smooth.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  rw [eq] at ambient
  have fw (z) : e z = T (z,S z) := step.inverse.forward z
  have inv (z) : S (e z) = V (z,S z) := by rw [fw]; exact fixed.2.1 z
  have law := invariantSecondJet_of_invariance ambient.fst ambient.snd reg fw inv
  refine ⟨E,P,D,S,e,c,step,strip,fixed,unique,reg,c.graph_curvature_bounded (cut w) fixed reg (mul_pos kp hh.1),
    bound,law,jets,?_⟩
  intro z hz
  have near := (cut w).collar_base hz
  have phys := c.transverse_at_graph (cut w) jets near (fixed.1 z)
  obtain ⟨p,branchEq,fw',back,height⟩ := c.graph_agreement step.inverse z near ((fixed.1 z).trans (by linarith))
  have link : imageGraph P S e (p.1,z.2) = S (p.1,z.2) := by
    rw [← fw',imageGraph_at,step.inverse.forward,fixed.2.1]
  rw [link] at height
  change S (p.1,z.2) = (p.2-φ J p.1)/r^2 at height
  have value : (p.1,φ J p.1+r^2*S (p.1,z.2)) = p := Prod.ext rfl
    (by linarith only [(eq_div_iff (pow_ne_zero 2 hr.1.ne')).mp height])
  have cx := (collar_near valid.1 w hz.1).1
  have graphReg := creg J hJ z.1 (cx.trans (by linarith only [valid.1]))
  have heightReg := (graphReg.comp z contDiffAt_fst).add (reg.contDiffAt.const_smul (r^2))
  refine ⟨heightReg,by rw [fw'],by simpa only [fw'] using back,?_,phys,?_⟩
  · intro q
    rw [fw']
    exact (branchEq q).trans (by rw [value])
  intro a b ha hb bx
  exact phys.graph_forcing (T := T) (fun t => by change (E t.2 t.1).2 = _; rw [c.fixed.cutoff])
    ambient.fst.contDiffAt (boundℓ z) (boundℓ (e z)) ⟨sq_nonneg r,r2.trans r1⟩ hh.1.le c₂p.le ha hb bx

end
end RKPilot.SmallStep.CompactFold
