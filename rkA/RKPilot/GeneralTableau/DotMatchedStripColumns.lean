module
public import RKPilot.GeneralTableau.DotMatchedStripInverse
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open CommonCompletion MatchedCollar AdmissionJets Filter GraphTangent OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

variable {ν h A κ C ℓ Q B : ℝ} {U : Uniform}
  {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ} {p : Plane × ℝ}
  {W S : Plane → ℝ} {e : Plane ≃ₜ Plane}

def stripStep (E : ℝ → Plane ≃ₜ Plane) (P : Plane → ℝ → ℝ) : CollarStep :=
  fun s => (E s.2 s.1,P s.1 s.2)

def vertColumn {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : Plane × ℝ → Y) :=
  fun p => fderiv ℝ f p (0,1)

def normalColumn (E : ℝ → Plane ≃ₜ Plane) (P : Plane → ℝ → ℝ) (W : Plane → ℝ) :=
  fun p : Plane × ℝ => vertColumn (fun s => P s.1 s.2) p -
    fderiv ℝ W (E p.2 p.1) (vertColumn (fun s => E s.2 s.1) p)

theorem vertColumn_four {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Plane × ℝ → Y} (rf : ContDiff ℝ 7 f) :
    ContDiff ℝ 4 (vertColumn f) :=
  (rf.fderiv_right (m:=4) (by decide)).clm_apply contDiff_const

theorem vertColumn_bound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Plane × ℝ → Y} (rf : ContDiff ℝ 7 f)
    (b : ∀ i, 2 ≤ i → i ≤ 7 → ‖iteratedFDeriv ℝ i f p‖ ≤ Q) :
    positiveFour (vertColumn f) p Q := by
  intro k kp k4
  have q := norm_iteratedFDeriv_clm_apply_const (x:=p) (c:=((0,1) : Plane × ℝ))
    (rf.fderiv_right (m:=4) (by decide)).contDiffAt (by exact_mod_cast k4 : (↑k : ℕ∞ω) ≤ 4)
  rw [norm_iteratedFDeriv_fderiv,show ‖((0,1) : Plane × ℝ)‖ = 1 by simp [Prod.norm_def],one_mul] at q
  exact q.trans (b _ (by omega) (by omega))

theorem StripMap.trial_derivative (c : StripMap U E P ν h A κ C) (reg : ContDiff ℝ 5 W)
    (z : Plane) (t : ℝ) :
    HasDerivAt (trialNormal (stripStep E P) W z) (normalColumn E P W (z,t)) t := by
  let f := fun s : Plane × ℝ => E s.2 s.1
  let g := fun s : Plane × ℝ => P s.1 s.2
  have pf : DifferentiableAt ℝ f (z,t) := c.reg.fst.differentiable (by decide) _
  have pg : DifferentiableAt ℝ g (z,t) := c.reg.snd.differentiable (by decide) _
  have d := pg.hasFDerivAt.sub ((reg.differentiable (by decide) _).hasFDerivAt.comp
    (z,t) pf.hasFDerivAt)
  exact (d.comp t (hasFDerivAt_prodMk_right (𝕜:=ℝ) z t)).hasDerivAt

theorem StripMap.normal_four (c : StripMap U E P ν h A κ C) (reg : ContDiff ℝ 5 W) :
    ContDiff ℝ 4 (normalColumn E P W) :=
  (vertColumn_four c.reg.snd).sub (((reg.fderiv_right (m:=4) (by decide)).comp
    (c.reg.fst.of_le (by decide))).clm_apply (vertColumn_four c.reg.fst))

theorem StripMap.normal_gap (c : StripMap U E P ν h A κ C)
    (cp : 0 ≤ C) (hp : 0 < h) (vp : 0 ≤ ν) (cap : κ*h ≤ 1/2)
    (lp : 0 ≤ ℓ) (slope : ∀ z, ‖fderiv ℝ W z‖ ≤ ℓ) (p : Plane × ℝ) :
    |normalColumn E P W p| ≤ 1-κ*h+ℓ*(C*h*ν) := by
  have a := vertical_derivative_bound (c.reg.fst.differentiable (by decide) p)
    (by positivity : 0 ≤ C*h*ν) (c.blocks.height p.1) 1
  have b := vertical_derivative_bound (c.reg.snd.differentiable (by decide) p)
    (by linarith only [cap] : 0 ≤ 1-κ*h) (c.blocks.normalHeight p.1) 1
  rw [abs_one,mul_one] at a b
  exact (abs_sub ..).trans (add_le_add b
    (((fderiv ℝ W (E p.2 p.1)).le_of_opNorm_le (slope _) _).trans
      (mul_le_mul_of_nonneg_left a lp)))

def columnCost (B C Q : ℝ) : ℝ :=
  Q+16*(24*B*(1+(2*C+Q))^4)*(C+Q)

set_option maxHeartbeats 800000 in
theorem StripMap.column_four (c : StripMap U E P ν h A κ C) (j : boundedJointJet 5 B W)
    (jets : stripHigher (fun s => E s.2 s.1) (fun s => P s.1 s.2) A ν h Q 7)
    (cp : 0 ≤ C) (qp : 0 ≤ Q) (bp : 0 ≤ B) (hp : 0 < h) (h1 : h ≤ 1)
    (v : ν ∈ Icc 0 1) (hv : |p.2| ≤ A) :
    positiveFour (normalColumn E P W) p (columnCost B C Q*h) := by
  let X := fun s : Plane × ℝ => E s.2 s.1
  let Y := fun s : Plane × ℝ => P s.1 s.2
  let D := 1+(2*C+Q)
  have d1 : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have k0 := v.1
  have dx : positiveFour X p D := by
    intro k kp k4
    have a := c.increment_four jets cp qp hp v hv k kp k4
    let pr := ContinuousLinearMap.fst ℝ Plane ℝ
    change ‖iteratedFDeriv ℝ k (X - (pr : Plane × ℝ → Plane)) p‖ ≤ _ at a
    rw [iteratedFDeriv_sub_apply (c.reg.fst.contDiffAt.of_le
      (by exact_mod_cast (show k ≤ 7 by omega) : (↑k : ℕ∞ω) ≤ 7)) pr.contDiff.contDiffAt] at a
    have prn : ‖iteratedFDeriv ℝ k pr p‖ ≤ 1 := by
      by_cases k1 : k=1
      · subst k
        rw [norm_iteratedFDeriv_one,pr.fderiv]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => by rw [one_mul]; exact norm_fst_le y)
      rw [linear_high_zero _ _ (by omega : 1 < k),norm_zero]
      exact zero_le_one
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add a prn).trans
      (by dsimp [D]; linarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*C+Q)]))
  have rX : ContDiff ℝ 4 X := c.reg.fst.of_le (by decide)
  have rW := j.1.fderiv_right (m:=4) (by decide)
  have ca := positiveFour.comp rX rW bp d1 dx (fun k _ k4 => by
    rw [norm_iteratedFDeriv_fderiv]; exact j.2 _ _ (by omega))
  have acap : ∀ i ≤ 4, ‖iteratedFDeriv ℝ i (fderiv ℝ W ∘ X) p‖ ≤ 24*B*D^4 := by
    intro i i4
    by_cases iz : i=0
    · subst i
      rw [norm_iteratedFDeriv_zero,Function.comp_apply,← norm_iteratedFDeriv_one]
      exact (j.2 _ _ (by decide)).trans
        ((show B ≤ 24*B by linarith only [bp]).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ d1)))
    exact ca i (by omega) i4
  have vcap : ∀ i ≤ 4, ‖iteratedFDeriv ℝ i (vertColumn X) p‖ ≤ (C+Q)*h := by
    intro i i4
    by_cases iz : i=0
    · subst i
      rw [norm_iteratedFDeriv_zero]
      have a := vertical_derivative_bound (c.reg.fst.differentiable (by decide) p)
        (by positivity : 0 ≤ C*h*ν) (c.blocks.height p.1) 1
      rw [abs_one,mul_one] at a
      exact a.trans ((mul_le_of_le_one_right (by positivity) v.2).trans
        (by linarith only [mul_nonneg qp hp.le]))
    exact (vertColumn_bound (p:=p) c.reg.fst (fun k k2 k7 =>
      (jets p.1 p.2 hv k k2 k7).1) i (by omega) i4).trans
      ((mul_le_of_le_one_right (by positivity) v.2).trans (by linarith only [mul_nonneg cp hp.le]))
  have prod := positiveFour.eval (rW.comp rX) (vertColumn_four c.reg.fst)
    (by positivity : 0 ≤ 24*B*D^4) (by positivity : 0 ≤ (C+Q)*h) acap vcap
  have vy := vertColumn_bound (p:=p) c.reg.snd (fun k k2 k7 => (jets p.1 p.2 hv k k2 k7).2)
  intro i ip i4
  let b := fun q => (fderiv ℝ W ∘ X) q (vertColumn X q)
  have br : ContDiff ℝ 4 b := (rW.comp rX).clm_apply (vertColumn_four c.reg.fst)
  change ‖iteratedFDeriv ℝ i (vertColumn Y - b) p‖ ≤ _
  have ord : (↑i : ℕ∞ω) ≤ 4 := by exact_mod_cast i4
  rw [iteratedFDeriv_sub_apply ((vertColumn_four c.reg.snd).contDiffAt.of_le ord)
    (br.contDiffAt.of_le ord)]
  exact (norm_sub_le ..).trans ((add_le_add (vy i ip i4) (prod i ip i4)).trans_eq
    (by dsimp [columnCost,D]; ring))

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
