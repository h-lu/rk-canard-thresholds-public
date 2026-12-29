module
public import RKPilot.GeneralTableau.DotMatchedShiftedPaths
import all RKPilot.GeneralTableau.ActualInnerTube

/-! A strict upper drift margin for the clipped final step, calculated
from the raw selected step at a retained positive source. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning AdmissionJets ActualDetuningReadback
open scoped ContDiff Topology
noncomputable section

variable {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ→ℝ}
  {U : Uniform} {w : Wing} {d r h A E M W C K Q B : ℝ}
  {S : Plane→ℝ} {e : Plane≃ₜ Plane} {a : ℝ→ℝ} {N : ℝ→ℕ} {y : ℝ→ℝ}

theorem ShiftedSeed.drift (g : ShiftedSeed T J φ U w d r h A E M C K Q B S e a N y)
    (valid : U.valid) (δ1 : U.δ ≤ 1) (rp : 0<r) (hp : 0<h)
    (E0 : 0 ≤ E) (M0 : 0 ≤ M) (capν : E*r^2 ≤ 1/32) (caph : E*h ≤ 1/32)
    (cap : M*(1+W)+1 ≤ A) (width : ∀ l ∈ Icc U.Llo U.Lhi, |l| ≤ W)
    {L : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) {i : ℕ} (hi : i ≤ N L) {t : ℝ}
    (ht : t ∈ Icc (3*U.δ/4) (a L)) :
    let p := point T J φ w d r h S i (t,L)
    let q := point T J φ w d r h S (i+1) (t,L)
    OverlapOrbit.radius w p - OverlapOrbit.radius w q ∈ Icc (h*r^2/8) (9/4*(h*r^2)) := by
  intro p q
  let u := OverlapOrbit.radius w p
  let z := (p.1,L)
  let v := dividedHeight φ (r^2) p
  let b := v-collarGamma J φ z
  obtain ⟨loc,vb,ex⟩ := g.source_bounds valid rp hp M0 cap width hl ht hi
  have range : u ∈ Ioc 0 U.δ := ⟨loc.1,loc.2.trans (by linarith only [valid.1])⟩
  have hx := (radius_abs w p range.1.le).trans_le range.2
  have nx : p.1 ≠ 0 := by
    intro e
    have a := radius_abs w p range.1.le
    rw [e,abs_zero] at a
    exact range.1.ne a
  have be : |b| ≤ 1/64 := ex.trans (min_le_left ..)
  have src : chartInput φ (r^2) v z = p := by
    refine Prod.ext rfl ?_
    change φ p.1+r^2*((p.2-φ p.1)/r^2)=p.2
    field_simp [rp.ne']; ring
  have out : rawOutput T J φ w d (r^2) h (z,v) = q := by
    change _ = (advance T J d (r^2) h L w)^[i+1] _
    rw [Function.iterate_succ_apply']
    simp only [rawOutput,chartOutput,chartStages,advance,src]; rfl
  have step := (g.raw.step z hx hl v (vb.trans (by linarith))).fast
  rw [out] at step
  have vel := g.reference.speed p.1 hx nx
  have vert := g.reference.vertical p.1 hx
  let c := InnerReference.transverse J φ p.1
  have ca : |c| ≤ 2 := abs_le.mpr ⟨vert.1,vert.2.trans (by norm_num)⟩
  have wc : |c*b| ≤ 2*(1/64) := by
    rw [abs_mul]; exact mul_le_mul ca be (abs_nonneg _) (by norm_num)
  have fast : (leadingRate J φ z v).1 = collarReducedSpeed J φ p.1 + c*b := by
    have eq : collarGamma J φ z + b = v := by dsimp [b]; ring
    exact eq ▸ g.reference.fast p.1 L b hx nx
  have normal : |imbalance J φ z v| ≤ 1 := by
    obtain ⟨k,kr,law⟩ := normal_rate g.reference w L range
    have eq : base w L u = z := by ext <;> cases w <;> simp [base,z,u,OverlapOrbit.radius,outward]
    have e := law v
    rw [eq] at e
    have k0 : 0 ≤ k := (by norm_num : (0:ℝ) ≤ 1/2).trans kr.1
    have ku : k*u ≤ 6 := (mul_le_mul kr.2 (range.2.trans δ1) range.1.le (by norm_num)).trans_eq (by ring)
    have sig : |w.sign| = 1 := by cases w <;> norm_num [Wing.sign]
    have mass : |imbalance J φ z v| = k*u*|b| := by
      simpa only [abs_mul,sig,one_mul,abs_neg,abs_of_nonneg k0,abs_of_pos range.1,b] using congrArg abs e
    rw [mass]
    exact (mul_le_mul ku be (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have orient : (q.1-z.1)/(w.sign*h*r^2) = (u-OverlapOrbit.radius w q)/(h*r^2) := by
    cases w <;> simp [Wing.sign,u,OverlapOrbit.radius,outward,z] <;> ring
  rw [orient,fast] at step
  have err := step.trans (show E*(r^2+h*|imbalance J φ z v|) ≤ 1/16 by
    nlinarith only [capν,caph,mul_le_of_le_one_right (mul_nonneg E0 hp.le) normal])
  have div : (u-OverlapOrbit.radius w q)/(h*r^2) ∈ Icc (1/8) (9/4) := by
    constructor <;> linarith only [(abs_le.mp err).1,(abs_le.mp err).2,(abs_le.mp wc).1,(abs_le.mp wc).2,vel.1,vel.2]
  have hv := mul_pos hp (sq_pos_of_pos rp)
  exact ⟨by linarith only [(le_div_iff₀ hv).mp div.1],(div_le_iff₀ hv).mp div.2⟩

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
