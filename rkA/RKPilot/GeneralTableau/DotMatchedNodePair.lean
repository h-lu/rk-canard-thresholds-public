module
public import RKPilot.GeneralTableau.DotMatchedJetPair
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

variable {g : CellScale} {D P x : ℝ} {n : ℕ} {T : Table n}

def dividedGap (f m : Selection) (w : Wing) (L h t : ℝ) := traceGap f m w L t/h^2

def chordSlope (v : ℝ → ℝ) (t s : ℝ) := (v s-v t)/(s-t)
def chordValue (v : ℝ → ℝ) (t s x : ℝ) := v t+(x-t)*chordSlope v t s

theorem chordValue_left (v : ℝ → ℝ) (t s : ℝ) : chordValue v t s t = v t := by
  simp [chordValue]

theorem chordValue_right {t s : ℝ} (v : ℝ → ℝ) (ts : t < s) : chordValue v t s s = v s := by
  rw [chordValue,chordSlope,mul_div_cancel₀ _ (sub_pos.mpr ts).ne']
  ring

theorem chordValue_error {v : ℝ → ℝ} (ts : t < s) (hx : x ∈ Icc t s) :
    |v t-chordValue v t s x| ≤ |v s-v t| ∧ |v s-chordValue v t s x| ≤ |v s-v t| := by
  have right (y : ℝ) (h : |y-x| ≤ s-t) :
      |chordValue v t s y-chordValue v t s x| ≤ |v s-v t| := by
    rw [chordValue,chordValue,add_sub_add_left_eq_sub,← sub_mul,sub_sub_sub_cancel_right,
      abs_mul,chordSlope,abs_div,abs_of_pos (sub_pos.mpr ts)]
    exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ |v s-v t|/(s-t))).trans_eq
      (mul_div_cancel₀ _ (sub_pos.mpr ts).ne')
  have l := right t (by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith only [hx.2])
  have r := right s (by rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]; linarith only [hx.1])
  rw [chordValue_left] at l
  rw [chordValue_right _ ts] at r
  exact ⟨l,r⟩

theorem gap_increment {a b d u v : ℝ}
    (au : |a| ≤ g.M) (bu : |b| ≤ g.M) (du : |d| ≤ g.M*g.h^3)
    (pu : |u/g.h^2| ≤ g.M) (pv : |v/g.h^2| ≤ g.M)
    (den : |g.h*a| ≤ 1)
    (eq : u = alignedFactor g.h a b*v+d) :
    |v/g.h^2-u/g.h^2| ≤ g.M^3*g.h := by
  have hp := g.pos
  have mp := g.mp
  have dp : 0 < 1+g.h*a/2 := by linarith only [(abs_le.mp den).1]
  have id : v/g.h^2-u/g.h^2 =
      g.h/2*(a*(u/g.h^2)+b*(v/g.h^2))-(1+g.h*a/2)*(d/g.h^2) := by
    have clear := sub_eq_iff_eq_add.mpr eq
    rw [alignedFactor,div_mul_eq_mul_div] at clear
    have cross := (eq_div_iff dp.ne').mp clear
    field_simp
    linarith only [cross]
  have term : |d/g.h^2| ≤ g.M*g.h := by
    rw [abs_div,abs_of_pos (sq_pos_of_pos hp),div_le_iff₀ (sq_pos_of_pos hp)]
    exact du.trans_eq (by ring)
  have first : |g.h/2*(a*(u/g.h^2)+b*(v/g.h^2))| ≤ g.M^2*g.h := by
    rw [abs_mul,abs_of_pos (half_pos hp)]
    refine (mul_le_mul_of_nonneg_left ((abs_add_le ..).trans ?_) (half_pos hp).le).trans_eq
      (show g.h/2*(g.M*g.M+g.M*g.M) = _ by ring)
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul au pu (abs_nonneg _) mp.le) (mul_le_mul bu pv (abs_nonneg _) mp.le)
  have second : |(1+g.h*a/2)*(d/g.h^2)| ≤ g.M^2*g.h := by
    rw [abs_mul,abs_of_pos dp]
    exact (mul_le_mul (by linarith only [g.two,(abs_le.mp den).2] : 1+g.h*a/2 ≤ g.M) term
      (abs_nonneg _) mp.le).trans_eq (by ring)
  rw [id]
  exact (abs_sub ..).trans ((add_le_add first second).trans
    (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (g.twice 2) hp.le))

theorem CellInterval.slope_near (c : CellInterval g U r t s x)
    (hf : admittedGraphs U (φ J) r f 4 U.graphBound) (w : Wing)
    (hl : L ∈ Icc U.Llo U.Lhi) {z : ℝ} (hz : z ∈ Icc t s) :
    g.Near 2 (traceSlope U f w L z) (traceSlope U f w L x) := by
  have v := c.valid
  have sub : Icc t s ⊆ Icc 0 U.δ := Icc_subset_Icc c.left.1 c.right.2.le
  have e := admitted_bridge_slice hf v v.2.2.1.le w hl
  have d : |z-x| ≤ g.M*g.h :=
    (abs_le.mpr ⟨by linarith only [hz.1,c.middle.2],by linarith only [hz.2,c.middle.1]⟩ :
      |z-x| ≤ s-t).trans c.width
  have M := c.graph.trans (show g.M ≤ g.M^2 by simpa using g.inc (show 1 ≤ 2 by decide))
  exact ⟨((e.1 _ (sub hz)).2.trans M),((e.1 _ (sub c.middle)).2.trans M),
    (e.2 z (sub hz) x (sub c.middle)).trans ((mul_le_mul c.graph d (abs_nonneg _) g.mp.le).trans_eq
      (by ring))⟩

theorem CellInterval.position (c : CellInterval g U r t s x)
    (hf : admittedGraphs U (φ J) r f 4 U.graphBound) (w : Wing)
    (hl : L ∈ Icc U.Llo U.Lhi) {z : ℝ} (hz : z ∈ Icc t s)
    (dz : |dividedGap f m w L g.h z| ≤ g.M) :
    ‖tracePoint m w L z-tracePoint f w L x‖ ≤ g.M^5*g.h ∧
    ‖tracePoint f w L z-tracePoint f w L x‖ ≤ g.M^5*g.h := by
  have v := c.valid
  have sub : Icc t s ⊆ Icc 0 U.δ := Icc_subset_Icc c.left.1 c.right.2.le
  have e := admitted_bridge_slice hf v v.2.2.1.le w hl
  have d : |z-x| ≤ g.M*g.h :=
    (abs_le.mpr ⟨by linarith only [hz.1,c.middle.2],by linarith only [hz.2,c.middle.1]⟩ :
      |z-x| ≤ s-t).trans c.width
  have mp := g.mp
  have hp := g.pos
  have bd : g.M*g.h ≤ g.M^2*g.h :=
    mul_le_mul_of_nonneg_right (by simpa using g.inc (show 1 ≤ 2 by decide)) hp.le
  have large := mul_le_mul_of_nonneg_right (g.inc (show 3 ≤ 5 by decide)) hp.le
  have add : g.M^2*g.h+g.M^2*g.h ≤ g.M^5*g.h := by
    rw [← add_mul]; exact (mul_le_mul_of_nonneg_right (g.twice 2) hp.le).trans large
  have lift : g.M^2*g.h ≤ g.M^5*g.h := mul_le_mul_of_nonneg_right (g.inc (by decide)) hp.le
  have xd : |outward w*z-outward w*x| ≤ g.M^5*g.h := by
    rw [← mul_sub,abs_mul,outward_abs,one_mul]
    exact d.trans (bd.trans lift)
  have fd : |traceY f w L z-traceY f w L x| ≤ g.M^2*g.h :=
    ((convex_Icc (0:ℝ) U.δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (e.1 y hy).1) (fun y hy => (e.1 y hy).2) (sub c.middle) (sub hz)).trans
      ((mul_le_mul c.graph d (abs_nonneg _) mp.le).trans_eq (by ring))
  unfold dividedGap at dz
  rw [abs_div,abs_of_pos (sq_pos_of_pos hp),div_le_iff₀ (sq_pos_of_pos hp)] at dz
  have dd : |traceY m w L z-traceY f w L z| ≤ g.M^2*g.h :=
    dz.trans ((mul_le_mul_of_nonneg_left
      (show g.h^2 ≤ g.h by rw [sq]; exact mul_le_of_le_one_right hp.le g.small) mp.le).trans bd)
  exact ⟨norm_prod_le_iff.mpr ⟨xd,(abs_sub_le _ (traceY f w L z) _).trans
    ((add_le_add dd fd).trans add)⟩,norm_prod_le_iff.mpr ⟨xd,fd.trans lift⟩⟩

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
