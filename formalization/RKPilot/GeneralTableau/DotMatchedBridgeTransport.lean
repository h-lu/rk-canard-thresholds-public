module
public import RKPilot.GeneralTableau.DotMatchedOwnChain
import all RKPilot.GeneralTableau.Collar
import all RKPilot.GeneralTableau.Field

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open OverlapOrbit ParallelWeightedTransport
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)} {U : Uniform} {φ : Data ρ → ℝ → ℝ}
  {J : Data ρ} {f m : Selection} {R b K r L t s : ℝ} {w : Wing}

variable {n k : ℕ} {T : Table n} {u a : ℕ → ℝ} {B h D C : ℝ}

def exitRates (valid : U.valid) (kp : 0 ≤ K) : Rates where
  lower := U.driftLo
  upper := U.driftHi
  decay := (1/4608)/U.driftHi
  loss := 3*columnLoss U K/2
  lower_pos := valid.2.2.2.1
  upper_pos := valid.2.2.2.2.1
  decay_pos := div_pos (by norm_num) valid.2.2.2.2.1
  loss_nonneg := by have := columnLoss_nonneg valid kp; positivity

def exitWeight (h : ℝ) (a : ℕ → ℝ) (i N : ℕ) :=
  ∏ j ∈ Finset.range N, alignedFactor h (a (i+j)) (a (i+j+1))

def exitBulk (J : Data ρ) (U : Uniform) (w : Wing) (r L h : ℝ)
    (f m : Selection) (u a : ℕ → ℝ) (i N : ℕ) :=
  ∑ j ∈ Finset.range N, exitWeight h a i j*
    traceResidual J U w r L h f m (u (i+j)) (u (i+j+1)) (a (i+j))

theorem TraceEvolution.green (ev : TraceEvolution J U w r L h f m k u a K C)
    {i N : ℕ} (le : i+N ≤ k) :
    traceGap f m w L (u i) = exitWeight h a i N*traceGap f m w L (u (i+N))+
      exitBulk J U w r L h f m u a i N := by
  apply endpoint_green (d := fun j => traceGap f m w L (u (i+j)))
    (m := fun j => alignedFactor h (a (i+j)) (a (i+j+1)))
    (rho := fun j => traceResidual J U w r L h f m (u (i+j)) (u (i+j+1)) (a (i+j)))
  intro j hj
  rw [← Nat.add_assoc]
  exact (ev.step (i+j) (by omega)).2.2.1

theorem exit_distance (chain : AdmittedExit J T U w r h L m k u)
    {i N : ℕ} (le : i+N ≤ k) :
    (N:ℝ)*(U.driftLo*h*r^2) ≤ u (i+N)-u i := by
  induction N with
  | zero => simp
  | succ N ih =>
    have step := (chain.mesh (i+N) (by omega)).1
    rw [← Nat.add_assoc]
    push_cast
    linarith only [ih (by omega),step]

theorem TraceEvolution.gaussian (ev : TraceEvolution J U w r L h f m k u a K C)
    (chain : AdmittedExit J T U w r h L m k u) (valid : U.valid) (kp : 0 ≤ K)
    (rp : 0 < r) (r1 : r ≤ 1) (hp : 0 < h) {i N : ℕ} (le : i+N ≤ k) :
    let b := exitRates valid kp
    0 < exitWeight h a i N ∧ exitWeight h a i N ≤
      transportAmplitude b*Real.exp (-b.exponent*((u (i+N)-u i)/r)^2) := by
  let b := exitRates valid kp
  let z := fun j => (u (i+j)-u i)/r
  let M := fun j => alignedFactor h (a (i+j)) (a (i+j+1))
  have zero : z 0 = 0 := by simp [z]
  have pr := mul_pos hp rp
  have mesh (j) (hj : j ∈ Finset.Ico 0 N) :
      b.lower*(h*r) ≤ z (j+1)-z j ∧ z (j+1)-z j ≤ b.upper*(h*r) := by
    have hj' := (Finset.mem_Ico.mp hj).2
    obtain ⟨lo,hi⟩ := chain.mesh (i+j) (by omega)
    dsimp only [z]
    rw [← Nat.add_assoc,← sub_div,sub_sub_sub_cancel_right]
    exact ⟨(le_div_iff₀ rp).mpr (by change U.driftLo*_ * _ ≤ _; linarith only [lo]),
      (div_le_iff₀ rp).mpr (by change _ ≤ U.driftHi*_ * _; linarith only [hi])⟩
  have damp (j) (hj : j ∈ Finset.Ico 0 N) :
      0 < M j ∧ Real.log (M j) ≤ -b.decay*(h*r)*z (j+1)+b.loss*(h*r) := by
    have hj' := (Finset.mem_Ico.mp hj).2
    have step := ev.step (i+j) (by omega)
    refine ⟨step.1,step.2.1.trans ?_⟩
    have hi := valid.2.2.2.2.1
    have ui := (chain.nodes i (by omega)).1
    have ep := columnLoss_nonneg valid kp
    dsimp only [z,b,exitRates]
    rw [← Nat.add_assoc,show -((1/4608)/U.driftHi)*(h*r)*((u (i+j+1)-u i)/r) =
      -(1/4608)*h*(u (i+j+1)/U.driftHi)+h*u i/(4608*U.driftHi) by field_simp; ring]
    have lo : 0 ≤ h*u i/(4608*U.driftHi) := by positivity
    linarith only [lo,mul_le_mul_of_nonneg_left (show r^2 ≤ r by nlinarith only [mul_le_of_le_one_right rp.le r1])
      (show 0 ≤ 3*columnLoss U K/2*h by positivity)]
  have e := gaussian_segment b pr (z := z) (M := M) (Nat.zero_le N) zero.ge mesh damp
  rw [Nat.Ico_zero_eq_range,zero] at e
  unfold Rates.envelope at e
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,sub_eq_add_neg,Real.exp_add,← neg_mul] at e
  exact e


def exitBulkCost (b : Rates) (C : ℝ) :=
  32*(transportAmplitude b*gaussianPowerBudget b.exponent*C)/min b.lower 1

theorem exitBulkCost_nonneg (b : Rates) (cp : 0 ≤ C) : 0 ≤ exitBulkCost b C := by
  have := b.lower_pos
  have e : 0 < b.exponent := div_pos b.decay_pos (mul_pos (by norm_num) b.upper_pos)
  unfold exitBulkCost transportAmplitude gaussianPowerBudget
  positivity

set_option maxHeartbeats 800000 in
theorem TraceEvolution.bulk (ev : TraceEvolution J U w r L h f m k u a K C)
    (chain : AdmittedExit J T U w r h L m k u) (valid : U.valid) (kp : 0 ≤ K)
    (cp : 0 ≤ C) (rp : 0 < r) (r1 : r ≤ 1) (hp : 0 < h) (h1 : h ≤ 1)
    {i N : ℕ} (le : i+N ≤ k) :
    |exitBulk J U w r L h f m u a i N| ≤ exitBulkCost (exitRates valid kp) C*h^2/r := by
  let b := exitRates valid kp
  let l := min b.lower 1
  have l0 : 0 < l := lt_min b.lower_pos zero_lt_one
  let H := l*h*r
  have H0 : 0 < H := by unfold H; positivity
  have H1 : H ≤ 1 := (mul_le_of_le_one_right (mul_pos l0 hp).le r1).trans
    ((mul_le_of_le_one_right l0.le h1).trans (min_le_right ..))
  let z := fun j : ℕ => (j:ℝ)*H
  have count := reciprocal_mesh_sum (z := z) (N := N) H0 H1 (by simp [z])
    (fun j _ => by unfold z; positivity) (fun j _ => by
      dsimp [z]; push_cast; constructor <;> linarith only [H0])
  let A := transportAmplitude b
  let G₀ := gaussianPowerBudget b.exponent
  have bp : 0 < b.exponent := div_pos b.decay_pos (mul_pos (by norm_num) b.upper_pos)
  have Ap : 0 < A := Real.exp_pos _
  have gp : 0 < G₀ := by unfold G₀ gaussianPowerBudget; positivity
  let d := fun j => traceResidual J U w r L h f m (u (i+j)) (u (i+j+1)) (a (i+j))
  have cell (j : ℕ) (hj : j ∈ Finset.range N) :
      |exitWeight h a i j*d j| ≤ A*G₀*C*h^3*(1/(1+z j)^2) := by
    have lt := Finset.mem_range.mp hj
    have ld : i+j ≤ k := by omega
    have g := ev.gaussian chain valid kp rp r1 hp ld
    have D₀ : |d j| ≤ C*h^3 := (ev.step (i+j) (by omega)).2.2.2
    let x := (u (i+j)-u i)/r
    have z0 : 0 ≤ z j := by unfold z; positivity
    have zx : z j ≤ x := by
      apply (le_div_iff₀ rp).mpr
      refine le_trans ?_ (exit_distance chain ld)
      have l' : l ≤ U.driftLo := min_le_left ..
      dsimp only [z,H]
      linarith only [mul_le_mul_of_nonneg_left l' (show 0 ≤ (j:ℝ)*h*r^2 by positivity)]
    have bound : Real.exp (-b.exponent*x^2) ≤ G₀/(1+z j)^2 := by
      refine le_trans ?_ (gaussian_power_bound bp z0)
      refine le_trans (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_right (Real.exp_pos _).le
        (one_le_pow₀ (by linarith only [z0])))
      exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ z0 zx 2) (neg_nonpos.mpr bp.le)
    rw [abs_mul,abs_of_pos g.1]
    calc
      _ ≤ A*(G₀/(1+z j)^2)*(C*h^3) :=
        mul_le_mul (g.2.trans (mul_le_mul_of_nonneg_left bound Ap.le)) D₀ (abs_nonneg _) (by positivity)
      _ = _ := by ring
  unfold exitBulk
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum cell).trans ?_)
  rw [← Finset.mul_sum]
  let S := ∑ j ∈ Finset.range N, 1/(1+z j)^2
  have id : A*G₀*C*h^3*S = (A*G₀*C*h^2/(l*r))*(H*S) := by unfold H; field_simp
  exact id.le.trans ((mul_le_mul_of_nonneg_left count (by positivity : 0 ≤ A*G₀*C*h^2/(l*r))).trans_eq
    (by change _ = 32*(A*G₀*C)/l*h^2/r; ring))

theorem TraceEvolution.gap (ev : TraceEvolution J U w r L h f m k u a K C)
    (chain : AdmittedExit J T U w r h L m k u) (valid : U.valid) (kp : 0 ≤ K)
    (cp : 0 ≤ C) (rp : 0 < r) (r1 : r ≤ 1) (hp : 0 < h) (h1 : h ≤ 1)
    {i : ℕ} (hi : i ≤ k) :
    let b := exitRates valid kp
    |traceGap f m w L (u i)| ≤ exitBulkCost b C*h^2/r+
      transportAmplitude b*Real.exp (-b.exponent*((u k-u i)/r)^2)*|traceGap f m w L (u k)| := by
  have le := (Nat.add_sub_of_le hi).le
  have eq := ev.green le
  have g := ev.gaussian chain valid kp rp r1 hp le
  rw [Nat.add_sub_of_le hi] at eq g
  rw [eq]
  refine (abs_add_le ..).trans ?_
  rw [add_comm,abs_mul,abs_of_pos g.1]
  exact add_le_add (ev.bulk chain valid kp cp rp r1 hp h1 le)
    (mul_le_mul_of_nonneg_right g.2 (abs_nonneg _))


end
end RKPilot.SmallStep.CompactFold.CommonGeometry
