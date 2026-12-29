module
public import RKPilot.GeneralTableau.DotMatchedPhysicalStages
import all RKPilot.GeneralTableau.Collar
import all RKPilot.GeneralTableau.Field

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)} {U : Uniform} {φ : Data ρ → ℝ → ℝ}
  {J : Data ρ} {f m : Selection} {R b K r L t s : ℝ} {w : Wing}

def traceJet (U : Uniform) (f : Selection) (w : Wing) (L : ℝ) (i : ℕ) (t : ℝ) :=
  mixed (bridge U.δ w) (Icc U.Llo U.Lhi) i 0 (f.u w) (outward w*t) L * outward w^i

theorem traceJet_deriv (hf : admittedGraphs U (φ J) r f 4 U.graphBound)
    (w : Wing) (hl : L ∈ Icc U.Llo U.Lhi) (i : ℕ) (hi : i < 4) (ht : t ∈ Icc 0 U.δ) :
    HasDerivWithinAt (traceJet U f w L i) (traceJet U f w L (i+1) t) (Icc 0 U.δ) t := by
  let I := bridge U.δ w
  let g := mixed I (Icc U.Llo U.Lhi) i 0 (f.u w)
  have dif : DifferentiableWithinAt ℝ (g · L) I (outward w*t) :=
    (((hf w).2.2.2 i hi.le 0 (by decide)).2 _ (outward_bridge w ht) L hl).2.1 hi
  have line : HasDerivWithinAt (fun v => outward w*v) (outward w) (Icc 0 U.δ) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (outward w)).hasDerivWithinAt
  have h := (dif.hasDerivWithinAt.comp t line (fun _ h => outward_bridge w h)).mul_const (outward w^i)
  rw [mul_assoc,← pow_succ'] at h
  simp only [traceJet,mixed,Function.iterate_succ_apply',dx]
  exact h

theorem traceJet_size (hf : admittedGraphs U (φ J) r f 4 U.graphBound)
    (w : Wing) (hl : L ∈ Icc U.Llo U.Lhi) (i : ℕ) (hi : i ≤ 4) (ht : t ∈ Icc 0 U.δ) :
    |traceJet U f w L i t| ≤ U.graphBound/r^(i-2) := by
  unfold traceJet
  rw [abs_mul,abs_pow,outward_abs,one_pow,mul_one]
  exact (((hf w).2.2.2 i hi 0 (by decide)).2 _ (outward_bridge w ht) L hl).1

theorem traceJet_slope (valid : U.valid) (hf : admittedGraphs U (φ J) r f 4 U.graphBound)
    (w : Wing) (hl : L ∈ Icc U.Llo U.Lhi) (ht : t ∈ Icc 0 U.δ) :
    traceJet U f w L 1 t = traceSlope U f w L t := by
  rw [trace_slope_read valid hf w hl ht]
  simp [traceJet,mixed,dx]

theorem trace_chord (valid : U.valid) (hf : admittedGraphs U (φ J) r f 4 U.graphBound)
    (rp : 0 < r) (r1 : r ≤ 1) (w : Wing) (hl : L ∈ Icc U.Llo U.Lhi)
    (ht : t ∈ Icc 0 U.δ) (hs : s ∈ Icc 0 U.δ) (ts : t ≤ s) :
    let P := traceSlope U f w L
    |traceY f w L s-traceY f w L t-(s-t)/2*(P t+P s)| ≤ 2*(U.graphBound/r)*(s-t)^3 := by
  have sub : Icc t s ⊆ Icc 0 U.δ := Icc_subset_Icc ht.1 hs.2
  have gp := valid.2.2.1
  have g := le_div_iff₀ rp |>.mpr (mul_le_of_le_one_right gp.le r1)
  have jet : IntervalJet (Icc t s) 2 (traceJet U f w L 1) (U.graphBound/r) := by
    refine ⟨?_,traceJet U f w L 2,fun z hz =>
      (traceJet_deriv hf w hl 1 (by decide) (sub hz)).mono sub,?_,traceJet U f w L 3,fun z hz =>
      (traceJet_deriv hf w hl 2 (by decide) (sub hz)).mono sub,?_⟩
    · intro z hz
      exact le_trans (by simpa using traceJet_size hf w hl 1 (by decide) (sub hz)) g
    · intro z hz
      exact le_trans (by simpa using traceJet_size hf w hl 2 (by decide) (sub hz)) g
    · intro z hz
      simpa using traceJet_size hf w hl 3 (by decide) (sub hz)
  have d (z : ℝ) (hz : z ∈ Icc t s) :
      HasDerivWithinAt (traceY f w L) (traceJet U f w L 1 z) (Icc t s) z := by
    have e : traceJet U f w L 0 = traceY f w L := by ext; simp [traceJet,mixed,traceY]
    rw [← e]
    exact (traceJet_deriv hf w hl 0 (by decide) (sub hz)).mono sub
  have res := IntervalJet.second_trapezoid ts (by positivity) jet d
  rw [traceJet_slope valid hf w hl ht,traceJet_slope valid hf w hl hs] at res
  exact res


def traceDefectBudget (U : Uniform) (B K D : ℝ) :=
  2*(2*U.graphBound*U.driftHi^3+physicalTrapBudget B K D+
    U.graphBound*physicalTrapBudget B K D+physicalSpeedBudget B K D*U.graphBound*U.driftHi)

theorem trace_budget_nonneg {B D : ℝ} (v : U.valid) (B0 : 0 ≤ B) (K0 : 0 ≤ K) (D0 : 0 ≤ D) :
    0 ≤ traceDefectBudget U B K D := by
  have gb := v.2.2.1
  have hi := v.2.2.2.2.1
  unfold traceDefectBudget physicalTrapBudget trapezoidBudget physicalSpeedBudget
  positivity

private theorem residual_cost {p q x y z a A d h T M : ℝ} (v : U.valid)
    (hp : 0 < h) (T0 : 0 ≤ T) (M0 : 0 ≤ M)
    (den : 1/2 ≤ 1+h*a/2) (xp : |x| ≤ T*h^3) (yp : |y| ≤ T*h^3)
    (zp : |z| ≤ 2*U.graphBound*U.driftHi^3*h^3)
    (pp : |p| ≤ U.graphBound) (qp : |q| ≤ U.graphBound)
    (speed : |A-d| ≤ M*h) (slopes : |q-p| ≤ U.graphBound*U.driftHi*h) :
    |alignedDefect h a d A p q x y z| ≤
      2*(2*U.graphBound*U.driftHi^3+T+U.graphBound*T+M*U.graphBound*U.driftHi)*h^3 := by
  have gb := v.2.2.1
  have hi := v.2.2.2.2.1
  have e : |(p+q)/2*x| ≤ U.graphBound*(T*h^3) := by
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (by linarith only [abs_add_le p q,pp,qp]) xp (abs_nonneg _) gb.le
  have f : |h/4*(A-d)*(q-p)| ≤ h*(M*h)*(U.graphBound*U.driftHi*h) := by
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < h/4)]
    exact mul_le_mul (mul_le_mul (by linarith only [hp]) speed (abs_nonneg _) hp.le)
      slopes (abs_nonneg _) (by positivity)
  let C := 2*U.graphBound*U.driftHi^3+T+U.graphBound*T+M*U.graphBound*U.driftHi
  have cp : 0 ≤ 2*C*h^3 := by unfold C; positivity
  unfold alignedDefect
  have dp : 0 < 1+h*a/2 := by linarith only [den]
  rw [abs_div,abs_of_pos dp,div_le_iff₀ dp]
  refine (abs_sub ..).trans ((add_le_add (abs_add_le ..) f).trans ?_)
  refine (add_le_add (add_le_add ((abs_sub ..).trans (add_le_add zp yp)) e) le_rfl).trans ?_
  exact le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_left den cp)

set_option maxHeartbeats 800000 in
theorem StageTaylor.defect {n : ℕ} {T : Table n} {h B D a : ℝ}
    (tay : StageTaylor J U w r L K D) (valid : U.valid)
    (K0 : 0 ≤ K) (B1 : 1 ≤ B) (D0 : 0 ≤ D)
    (ord : orderTwo T) (row : A06.RowBound T.1 B) (wt : ∑ j, |T.2.1 j| ≤ B)
    (rp : 0 < r) (r1 : r ≤ 1) (hp : 0 < h) (h1 : h ≤ 1)
    (hl : L ∈ Icc U.Llo U.Lhi) (hf : flowOK U (φ J) J r f) (hm : admittedGraphs U (φ J) r m 4 U.graphBound)
    (ht : t ∈ Icc 0 U.δ) (hs : s ∈ Icc 0 U.δ)
    (mesh : s-t ∈ Icc (U.driftLo*h*r^2) (U.driftHi*h*r^2))
    (br : branch T (vector J (r^2) (r^2*L)) U.stageRegion (outward w) h
      (tracePoint m w L t) (tracePoint m w L s)) (den : 1/2 ≤ 1+h*a/2) :
    let V := traceRate J w r L m
    let P := traceSlope U f w L
    let Ex := s-t-h/2*((V t).1+(V s).1)
    let Ey := traceY m w L s-traceY m w L t-h/2*(outward w*(V t).2+outward w*(V s).2)
    let Ef := traceY f w L s-traceY f w L t-(s-t)/2*(P t+P s)
    |alignedDefect h a (V t).1 (V s).1 (P t) (P s) Ex Ey Ef| ≤ traceDefectBudget U B K D*h^3 := by
  obtain ⟨ex,ey,ax⟩ := tay.endpoint K0 B1 D0 ord row wt hp h1
    (trace_in_stage valid hm w hl ht) (trace_in_stage valid hm w hl hs) br
  have B0 := zero_le_one.trans B1
  have gb := valid.2.2.1
  have hi := valid.2.2.2.2.1
  have lo := valid.2.2.2.1
  have ts : t ≤ s := sub_nonneg.mp ((by positivity : 0 ≤ U.driftLo*h*r^2).trans mesh.1)
  have sf := admitted_bridge_slice hf.1 valid gb.le w hl
  refine residual_cost valid hp (trapezoidBudget_nonneg B0 (by positivity) D0)
    (by unfold physicalSpeedBudget; positivity) den ex ey ?_ (sf.1 t ht).2 (sf.1 s hs).2 ax ?_
  · calc
      _ ≤ 2*(U.graphBound/r)*(s-t)^3 := trace_chord valid hf.1 rp r1 w hl ht hs ts
      _ ≤ 2*(U.graphBound/r)*(U.driftHi*h*r^2)^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr ts) mesh.2 3) (by positivity)
      _ = 2*U.graphBound*U.driftHi^3*h^3*r^5 := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ rp.le r1)
  · have e := sf.2 s hs t ht
    rw [abs_of_nonneg (sub_nonneg.mpr ts)] at e
    exact e.trans ((mul_le_mul_of_nonneg_left mesh.2 gb.le).trans
      (by rw [← mul_assoc,← mul_assoc]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ rp.le r1)))


end
end RKPilot.SmallStep.CompactFold.CommonGeometry
