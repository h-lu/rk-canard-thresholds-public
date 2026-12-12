module
public import RKPilot.GeneralTableau.DotMatchedNodePair
import all RKPilot.GeneralTableau.Collar
import all RKPilot.GeneralTableau.StageMap

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open OverlapOrbit
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)} {U : Uniform} {φ : Data ρ → ℝ → ℝ}
  {J : Data ρ} {f m : Selection} {R b K r L t s : ℝ} {w : Wing}

variable {g : CellScale} {D P x : ℝ}

def verticalRate (J : Data ρ) (U : Uniform) (w : Wing) (r L : ℝ) (f : Selection) (x : ℝ) :=
  let Y := tracePoint f w L x
  let b := physicalJac J w r L Y (0,1)
  b.2-traceSlope U f w L x*(outward w*b.1)

def clippedRate (J : Data ρ) (U : Uniform) (w : Wing) (r L K : ℝ) (f : Selection) (x : ℝ) :=
  max (-(columnLoss U K)*r^2) (verticalRate J U w r L f x)

theorem outward_unit (g : CellScale) (w : Wing) : g.Near 0 (outward w) (outward w) :=
  g.unitBound (outward_abs w).le

private theorem clip_bound {a v z b l S E : ℝ} (low : l ≤ a)
    (err : |a*z-v*b| ≤ E) (self : |a*z-a*b| ≤ E)
    (right : |v*b| ≤ S) (other : |a*b| ≤ S) :
    |a*z-max l v*b| ≤ E ∧ |max l v*b| ≤ S := by
  rcases le_total l v with e|e
  · rw [max_eq_right e]; exact ⟨err,right⟩
  rw [max_eq_left e]
  have split : v*b ≤ l*b ∧ l*b ≤ a*b ∨ a*b ≤ l*b ∧ l*b ≤ v*b := by
    rcases le_total 0 b with p|p
    · exact Or.inl ⟨mul_le_mul_of_nonneg_right e p,mul_le_mul_of_nonneg_right low p⟩
    · exact Or.inr ⟨mul_le_mul_of_nonpos_right low p,mul_le_mul_of_nonpos_right e p⟩
  rcases split with ⟨m,n⟩|⟨m,n⟩
  all_goals
    rw [abs_le] at err self right other
    constructor <;> rw [abs_le] <;> constructor <;> linarith only [m,n,err,self,right,other]

theorem CellInterval.vertical_pair (c : CellInterval g U r t s x) (j : CellJets g J U w r L K D P)
    (hf : flowOK U (φ J) J r f) (hm : admittedGraphs U (φ J) r m 4 U.graphBound)
    (hl : L ∈ Icc U.Llo U.Lhi) {z : ℝ} (hz : z ∈ Icc t s)
    (dz : |dividedGap f m w L g.h z| ≤ g.M) {y : ℝ}
    (dy : |dividedGap f m w L g.h z-y| ≤ g.M^3*g.h) :
    let V := physicalField J w r L
    let Y := tracePoint f w L x
    let X := tracePoint m w L z
    let F := tracePoint f w L z
    g.Near 17 ((g.h^2)⁻¹ • (V X-V F)) (y • physicalJac J w r L Y (0,1)) := by
  let V := physicalField J w r L
  let Y := tracePoint f w L x
  let X := tracePoint m w L z
  let F := tracePoint f w L z
  let A := physicalJac J w r L
  let G := dividedGap f m w L g.h z
  have near : g.Near 5 G y := ((g.bounded (show ‖G‖ ≤ g.M from dz)).replace
    (z := y) (j := 3) (by rw [Real.norm_eq_abs,abs_sub_comm]; exact dy)).symm
  have sub : Icc t s ⊆ Icc 0 U.δ := Icc_subset_Icc c.left.1 c.right.2.le
  have xs := trace_in_stage c.valid hm w hl (sub hz)
  have fs := trace_in_stage c.valid hf.1 w hl (sub hz)
  have ys := trace_in_stage c.valid hf.1 w hl (sub c.middle)
  have ad := (j.compare fs ys (c.position hf.1 w hl hz dz).2).2.1
  have unit : g.Near 0 ((0,1):Plane) ((0,1):Plane) := g.same (by simp [Prod.norm_def])
  have lead := near.smul (ad.run unit)
  have hp := g.pos
  have mp := g.mp
  have form : G • A F (0,1) = (g.h^2)⁻¹ • A F (X-F) := by
    have eq : X-F = traceGap f m w L z • ((0,1):Plane) := by
      ext <;> simp [X,F,tracePoint,traceGap,traceY]
    rw [eq,map_smul,smul_smul,← div_eq_inv_mul]; rfl
  have size : ‖X-F‖ ≤ g.M*g.h^2 := by
    unfold dividedGap at dz
    rw [abs_div,abs_of_pos (sq_pos_of_pos hp),div_le_iff₀ (sq_pos_of_pos hp)] at dz
    simpa [X,F,tracePoint,Prod.norm_def,Real.norm_eq_abs,traceGap] using dz
  refine lead.replace (j := 3) ?_
  rw [form,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (g.h^2)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((j.jet.rem _ fs _ xs).trans
    (mul_le_mul j.d (pow_le_pow_left₀ (norm_nonneg _) size 2) (sq_nonneg _) mp.le))
    (by positivity)).trans ?_
  have h1 := g.small
  exact le_trans (show (g.h^2)⁻¹*(g.M*(g.M*g.h^2)^2) ≤ g.M^3*g.h^2 by
    apply le_of_eq; field_simp) (mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_of_le_one_right hp.le h1) (by positivity))


set_option maxHeartbeats 700000 in
theorem CellInterval.column_pair (c : CellInterval g U r t s x) (j : CellJets g J U w r L K D P)
    (hf : flowOK U (φ J) J r f) (hm : admittedGraphs U (φ J) r m 4 U.graphBound)
    (hl : L ∈ Icc U.Llo U.Lhi) {z : ℝ} (hz : z ∈ Icc t s)
    (dz : |dividedGap f m w L g.h z| ≤ g.M) {y : ℝ}
    (dy : |dividedGap f m w L g.h z-y| ≤ g.M^3*g.h)
    {a : ℝ} (size : |a| ≤ g.M) (low : -columnLoss U K*r^2 ≤ a)
    (normal : outward w*(traceRate J w r L m z).2-
      traceSlope U f w L z*(traceRate J w r L m z).1 = a*traceGap f m w L z) :
    g.Near 39 (a*dividedGap f m w L g.h z) (clippedRate J U w r L K f x*y) := by
  let V := physicalField J w r L
  let F := tracePoint f w L z
  let X := tracePoint m w L z
  let Y := tracePoint f w L x
  let p := traceSlope U f w L
  let σ := outward w
  let B := physicalJac J w r L Y (0,1)
  let G := dividedGap f m w L g.h z
  have pr := c.slope_near hf.1 w hl hz
  have e := c.vertical_pair j hf hm hl hz dz dy
  have raw := e.snd.sub (pr.mul ((outward_unit g w).mul e.fst))
  have hz' : z ∈ Ico 0 U.δ := ⟨c.left.1.trans hz.1,hz.2.trans_lt c.right.2⟩
  have tan := (trace_tangent c.valid hf w hl hz').1
  have sqσ : σ*σ = 1 := by cases w <;> norm_num [σ,outward]
  have lhs : ((g.h^2)⁻¹ • (V X-V F)).2-p z*(σ*((g.h^2)⁻¹ • (V X-V F)).1) = a*G := by
    let m' := traceRate J w r L m z
    let f' := traceRate J w r L f z
    change (g.h^2)⁻¹*(σ*m'.2-σ*f'.2)-p z*(σ*((g.h^2)⁻¹*(σ*m'.1-σ*f'.1))) =
      a*(traceGap f m w L z/g.h^2)
    change σ*m'.2-p z*m'.1 = a*traceGap f m w L z at normal
    change σ*f'.2 = p z*f'.1 at tan
    rw [div_eq_mul_inv]
    linear_combination (g.h^2)⁻¹*normal - (g.h^2)⁻¹*tan -
      (g.h^2)⁻¹*p z*(m'.1-f'.1)*sqσ
  have rhs : (y • B).2-p x*(σ*(y • B).1) = verticalRate J U w r L f x*y := by
    change y*B.2-p x*(σ*(y*B.1))=(B.2-p x*(σ*B.1))*y
    ring
  change g.Near 39 (((g.h^2)⁻¹ • (V X-V F)).2-p z*(σ*((g.h^2)⁻¹ • (V X-V F)).1))
    ((y • B).2-p x*(σ*(y • B).1)) at raw
  rw [lhs,rhs] at raw
  have gy : g.Near 5 G y := ((g.bounded (show ‖G‖ ≤ g.M from dz)).replace
    (z := y) (j := 3) (by rw [Real.norm_eq_abs,abs_sub_comm]; exact dy)).symm
  have ay := ((g.bounded (show ‖a‖ ≤ g.M from size)).mul gy).weaken (show 7 ≤ 39 by decide)
  have clip := clip_bound low (show |a*G-verticalRate J U w r L f x*y| ≤ g.M^39*g.h from raw.err)
    ay.err raw.right ay.right
  exact ⟨raw.left,clip.2,clip.1⟩


end
end RKPilot.SmallStep.CompactFold.CommonGeometry
