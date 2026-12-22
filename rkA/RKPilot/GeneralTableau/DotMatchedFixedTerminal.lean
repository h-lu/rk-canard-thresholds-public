module
public import RKPilot.GeneralTableau.DotMatchedBridgeTransport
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

variable {n k : ℕ} {T : Table n} {u a : ℕ → ℝ} {B h D C : ℝ}

/-- Read the literal matching conditions at a fixed overlap point, using
the overshoot of this chain alone. -/
theorem fixed_overlap_terminal {coeff : Graph}
    (valid : U.valid) (rp : 0 < r) (r1 : r ≤ 1) (hp : 0 < h)
    (hl : L ∈ Icc U.Llo U.Lhi) (hf : flowOK U (φ J) J r f)
    (hm : mapOK U (φ J) J T r h m) (chain : AdmittedExit J T U w r h L m k u)
    (Bp : 0 < B)
    (jet : jetBounds coeff (collar U.δ w) (Icc U.Llo U.Lhi) 3 1 (fun _ => B))
    (rem : jetBounds (fun x L => m.m w x L-f.m w x L-h^2*r^4*coeff x L)
      (collar U.δ w) (Icc U.Llo U.Lhi) 3 1 (fun _ => B*h^3*r^4)) :
    let x := outward w*(3*U.δ/4)
    let z := traceGap f m w L (u k)/h^2
    |coeff x L| ≤ B ∧
    |z-r^4*coeff x L| ≤ B*(1+U.driftHi)*h*r^4 ∧
    |z| ≤ B*(1+h)*r^4 := by
  let I := collar U.δ w
  let x := outward w*(3*U.δ/4)
  let y := outward w*u k
  let z := traceGap f m w L (u k)/h^2
  have hx : x ∈ I := by
    cases w <;> simp only [x,I,outward,collar,one_mul,neg_one_mul,mem_Icc] <;>
      constructor <;> linarith only [valid.1]
  have hy := chain.overlap.1
  have b (v : ℝ) (hv : v ∈ I) : |coeff v L| ≤ B :=
    ((jet 0 (by decide) 0 (by decide)).2 v hv L hl).1
  have d (v : ℝ) (hv : v ∈ I) : DifferentiableWithinAt ℝ (coeff · L) I v :=
    ((jet 0 (by decide) 0 (by decide)).2 v hv L hl).2.1 (by decide)
  have db (v : ℝ) (hv : v ∈ I) : ‖derivWithin (coeff · L) I v‖ ≤ B :=
    ((jet 1 (by decide) 0 (by decide)).2 v hv L hl).1
  have cv : Convex ℝ I := by cases w <;> exact convex_Icc ..
  have e : |coeff y L-coeff x L| ≤ B*|y-x| :=
    cv.norm_image_sub_le_of_norm_derivWithin_le d db hx hy
  have eqm := (hm.1 w).1 y chain.overlap L hl
  have eqf := (hf.1 w).1 y chain.overlap L hl
  have eq : traceGap f m w L (u k) = m.m w y L-f.m w y L := by rw [eqm,eqf]; rfl
  have err : |m.m w y L-f.m w y L-h^2*r^4*coeff y L| ≤ B*h^3*r^4 :=
    ((rem 0 (by decide) 0 (by decide)).2 y hy L hl).1
  have close : |z-r^4*coeff y L| ≤ B*h*r^4 := by
    rw [show z-r^4*coeff y L = (m.m w y L-f.m w y L-h^2*r^4*coeff y L)/h^2 by
      unfold z; rw [eq]; field_simp,abs_div,abs_of_pos (sq_pos_of_pos hp),
      div_le_iff₀ (sq_pos_of_pos hp)]
    exact err.trans_eq (by ring)
  have speed := valid.2.2.2.2.1
  have over : |y-x| ≤ U.driftHi*h := by
    dsimp [x,y]
    rw [← mul_sub,abs_mul,outward_abs,one_mul,abs_of_nonneg (sub_nonneg.mpr chain.terminal.1)]
    have prev : k-1 < k := by have := chain.positive; omega
    have step := (chain.mesh _ prev).2
    rw [Nat.sub_add_cancel chain.positive] at step
    exact le_trans (by linarith only [step,chain.first _ prev])
      (mul_le_of_le_one_right (mul_pos speed hp).le (pow_le_one₀ rp.le r1 : r^2 ≤ 1))
  refine ⟨b x hx,?_,?_⟩
  · have est := e.trans (mul_le_mul_of_nonneg_left over Bp.le)
    have diff : |r^4*coeff y L-r^4*coeff x L| ≤ r^4*(B*(U.driftHi*h)) := by
      rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < r^4)]
      exact mul_le_mul_of_nonneg_left est (by positivity)
    exact ((abs_sub_le z (r^4*coeff y L) (r^4*coeff x L)).trans (add_le_add close diff)).trans_eq
      (by ring)
  · have val : |r^4*coeff y L| ≤ r^4*B := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < r^4)]
      exact mul_le_mul_of_nonneg_left (b y hy) (by positivity)
    exact (abs_le.mpr ⟨by linarith only [(abs_le.mp close).1,(abs_le.mp val).1],
      by linarith only [(abs_le.mp close).2,(abs_le.mp val).2]⟩)


open ParallelWeightedTransport

theorem TraceEvolution.matched_estimate (ev : TraceEvolution J U w r L h f m k u a K C)
    (chain : AdmittedExit J T U w r h L m k u) (valid : U.valid) (kp : 0 ≤ K)
    (cp : 0 ≤ C) (rp : 0 < r) (r1 : r ≤ 1) (hp : 0 < h) (h1 : h ≤ 1)
    (Bp : 0 < B) (term : |traceGap f m w L (u k)/h^2| ≤ B*(1+h)*r^4) :
    let b := exitRates valid kp
    ∀ i ≤ k, |traceGap f m w L (u i)/h^2| ≤
      (exitBulkCost b C+2*B*transportAmplitude b)/r := by
  let b := exitRates valid kp
  have bp : 0 < b.exponent := div_pos b.decay_pos (mul_pos (by norm_num) b.upper_pos)
  have Ap : 0 < transportAmplitude b := Real.exp_pos _
  have h2 := sq_pos_of_pos hp
  have endpt : |traceGap f m w L (u k)| ≤ (2*B/r)*h^2 := by
    rw [abs_div,abs_of_pos h2,div_le_iff₀ h2] at term
    refine term.trans (mul_le_mul_of_nonneg_right ?_ h2.le)
    rw [le_div_iff₀ rp,mul_assoc,← pow_succ]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ rp.le r1)).trans
      (by linarith only [mul_le_mul_of_nonneg_left h1 Bp.le])
  intro _ i hi
  rw [abs_div,abs_of_pos h2,div_le_iff₀ h2]
  have e := ev.gap chain valid kp cp rp r1 hp h1 hi
  have eb : Real.exp (-b.exponent*((u k-u i)/r)^2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr bp.le) (sq_nonneg _))
  exact e.trans ((add_le_add le_rfl (mul_le_mul (mul_le_of_le_one_right Ap.le eb)
    endpt (abs_nonneg _) Ap.le)).trans_eq (by dsimp only [b]; ring))


end
end RKPilot.SmallStep.CompactFold.CommonGeometry
