module
public import RKPilot.GeneralTableau.DotMatchedPhysicalCell
import all RKPilot.GeneralTableau.Collar
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)} {U : Uniform} {φ : Data ρ → ℝ → ℝ}
  {J : Data ρ} {f m : Selection} {R b K r L t s : ℝ} {w : Wing}

variable {n k : ℕ} {T : Table n} {u : ℕ → ℝ} {B h D : ℝ}

def traceGap (f m : Selection) (w : Wing) (L t : ℝ) :=
  traceY m w L t-traceY f w L t

def traceResidual (J : Data ρ) (U : Uniform) (w : Wing) (r L h : ℝ)
    (f m : Selection) (t s a : ℝ) :=
  let V := traceRate J w r L m
  let P := traceSlope U f w L
  let Ex := s-t-h/2*((V t).1+(V s).1)
  let Ey := traceY m w L s-traceY m w L t-h/2*(outward w*(V t).2+outward w*(V s).2)
  let Ef := traceY f w L s-traceY f w L t-(s-t)/2*(P t+P s)
  alignedDefect h a (V t).1 (V s).1 (P t) (P s) Ex Ey Ef

/-- Signed normal evolution at all the physical nodes of one exit.
The variable endpoint and its incident value are retained. -/
structure TraceEvolution (J : Data ρ) (U : Uniform) (w : Wing) (r L h : ℝ)
    (f m : Selection) (k : ℕ) (u a : ℕ → ℝ) (K C : ℝ) : Prop where
  normal : ∀ i ≤ k,
    let V := traceRate J w r L m (u i)
    outward w*V.2-traceSlope U f w L (u i)*V.1 = a i*traceGap f m w L (u i)
  size : ∀ i ≤ k, |a i| ≤ K+2*U.graphBound
  lower : ∀ i ≤ k, u i/U.driftHi/2304-columnLoss U K*r^2 ≤ a i
  step : ∀ i < k,
    let z := alignedFactor h (a i) (a (i+1))
    let d := traceResidual J U w r L h f m (u i) (u (i+1)) (a i)
    0 < z ∧ Real.log z ≤ -(1/4608)*h*(u (i+1)/U.driftHi)+(3*columnLoss U K/2)*h*r^2 ∧
    traceGap f m w L (u i) = z*traceGap f m w L (u (i+1))+d ∧ |d| ≤ C*h^3

theorem exit_node (valid : U.valid) (chain : AdmittedExit J T U w r h L m k u)
    {i : ℕ} (hi : i ≤ k) : u i ∈ Ico 0 U.δ :=
  ⟨(chain.nodes i hi).1,(chain.nodes i hi).2.trans_lt (by linarith only [valid.1])⟩

set_option maxHeartbeats 800000 in
theorem PhysicalBox.evolution (box : PhysicalBox Ω G U φ R b K) (hj : J ∈ G)
    (hr : r ∈ Ioc 0 R) (r1 : r ≤ 1) (hp : 0 < h) (h1 : h ≤ 1)
    (small : h*(K+2*U.graphBound) ≤ 1)
    (hl : L ∈ Icc U.Llo U.Lhi) (hf : flowOK U (φ J) J r f)
    (hm : mapOK U (φ J) J T r h m) (chain : AdmittedExit J T U w r h L m k u)
    (tay : StageTaylor J U w r L K D) (B1 : 1 ≤ B) (D0 : 0 ≤ D)
    (ord : orderTwo T) (row : A06.RowBound T.1 B) (inv : A06.RowBound (inverseTable T).1 B)
    (wt : ∑ j, |T.2.1 j| ≤ B) :
    ∃ a, TraceEvolution J U w r L h f m k u a K (traceDefectBudget U B K D) := by
  classical
  have valid := box.valid
  have hi := valid.2.2.2.2.1
  have kp := zero_le_one.trans box.field.bound_one
  have ep := columnLoss_nonneg valid kp
  have node := fun i (hi : i ≤ k) => exit_node valid chain hi
  choose! a normal low size using fun i (hi : i ≤ k) =>
    box.trace_normal hj hr r1 hf hm.1 w hl (node i hi)
  have sm (i : ℕ) (hi : i ≤ k) : |h*a i/2| ≤ 1/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_of_pos hp]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (size i hi) hp.le).trans small)
      (by norm_num)
  refine ⟨a,normal,size,low,?_⟩
  intro i lt
  have l : -columnLoss U K*r^2 ≤ a i := by
    have z := div_nonneg (node i lt.le).1 hi.le
    linarith only [z,low i lt.le]
  have u1 : 1/2304*(u (i+1)/U.driftHi)-columnLoss U K*r^2 ≤ a (i+1) :=
    by linarith only [low (i+1) lt]
  obtain ⟨den,pos,log⟩ := aligned_factor_damping (k := 1/2304)
    (z := u (i+1)/U.driftHi) hp zero_lt_one le_rfl (mul_nonneg ep (sq_nonneg r))
    (sm i lt.le) (sm (i+1) lt) (by linarith only [l]) (by linarith only [u1])
  obtain ⟨o,bnd,we⟩ := outward_table ord row inv wt w
  have br := ((chain.steps i lt).1 _).mpr rfl
  have bound := tay.defect valid kp B1 D0 o bnd we hr.1 r1 hp h1 hl hf hm.1
    (Ico_subset_Icc_self (node i lt.le)) (Ico_subset_Icc_self (node (i+1) lt)) (chain.mesh i lt) br den
  refine ⟨pos,log.trans_eq (by ring),?_,bound⟩
  exact aligned_cell (t := u i) (s := u (i+1)) (normal i lt.le) (normal (i+1) lt)
    (by linarith only [den])

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
