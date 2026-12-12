module
public import RKPilot.Finite.RKStageMoment
public import RKPilot.Finite.FlowTrial

/-! The common trial height at the fold, including the stagewise k² correction. No step-dependent physical root is assumed. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace RK
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

def shape (U : ℝ) := 9/40*(1-U)
def coef (k U : ℝ) := correction U - k*k*shape U*shape U/24
def target (η k U : ℝ) := leading U + η*coef k U
def test (w : Wing) (η k D : ℝ) := target η k (startU w D)
abbrev nearU := Icc (35/100:ℝ) (45/100)
abbrev short := Icc (-1/10^5:ℝ) (1/20)

variable {U V η k D : ℝ}

theorem start_near (w : Wing) (h : D ∈ short) : startU w D ∈ nearU := by
  cases w <;> unfold startU u <;> constructor <;> norm_num [Wing.sign] <;>
    linarith [h.1,h.2]

theorem near_rat (h : U ∈ nearU) : U ∈ box (35/100) (45/100) := by
  norm_num [box,IntervalRat.mem_def,nearU] at h ⊢; exact h

theorem near_prey (h : U ∈ nearU) : prey U ∈ box (357/1000) (36/100) := by
  rw [prey_eq]
  norm_num [box,IntervalRat.mem_def,u]
  constructor <;> nlinarith [h.1,h.2,sq_nonneg (U-2/5),
    mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]

theorem near_P (h : U ∈ nearU) : response U ∈ box (636/1000) (693/1000) := by
  have b := near_rat h
  rw [response_eq (lt_of_lt_of_le (by norm_num) h.1)]
  unfold Physical.b; flow_bound

theorem near_lead (h : U ∈ nearU) : leading U ∈ box (178/1000) (232/1000) := by
  have u := near_rat h
  have f := near_prey h
  unfold leading; flow_bound

theorem near_shape (h : U ∈ nearU) : shape U ∈ box (123/1000) (147/1000) := by
  have u := near_rat h
  unfold shape; flow_bound

theorem near_corr (h : U ∈ nearU) : correction U ∈ box 0 (67/100) := by
  have u := near_rat h
  have f := near_prey h
  unfold correction
  simp only [show U^3 = U*U*U by ring,sq]
  flow_bound

theorem near_coef (h : U ∈ nearU) (hk : k ∈ Icc 0 (5/2)) :
    coef k U ∈ box (-6/1000) (67/100) := by
  have a := near_corr h
  have b := near_shape h
  have c : k ∈ box 0 (5/2) := by norm_num [box,IntervalRat.mem_def]; exact hk
  unfold coef; flow_bound

theorem near_target (h : U ∈ nearU) (he : η ∈ Ioo 0 (1/500000)) (hk : k ∈ Icc 0 (5/2)) :
    target η k U ∈ box (17/100) (24/100) := by
  have a := near_lead h
  have b := near_coef h hk
  have c : η ∈ box 0 (1/500000) := by
    norm_num [box,IntervalRat.mem_def]; exact ⟨he.1.le,he.2.le⟩
  unfold target; flow_bound

theorem near_leadD (h : U ∈ nearU) : leadingD U ∈ box (-6/10) 0 := by
  have a := near_rat h
  unfold leadingD b
  rw [sq]; flow_bound

theorem coef_lip (hu : U ∈ nearU) (hv : V ∈ nearU) (hk : k ∈ Icc 0 (5/2)) :
    |coef k V - coef k U| ≤ 5*|V-U| := by
  let G := fun t => correctionD t + k*k*(9/20)*shape t/24
  have d (t) (h : t ∈ nearU) : HasDerivAt (coef k) (G t) t := by
    have s : HasDerivAt shape (-(9/40)) t := by
      simpa only [mul_neg,mul_one] using!
        (((hasDerivAt_id' t).const_sub 1).const_mul (9/40))
    have p := (((s.const_mul (k*k)).mul s).div_const 24)
    convert (correction_deriv (lt_of_lt_of_le (by norm_num) h.1)).sub p using 1
    · rfl
    · unfold G; ring
  have b (t) (ht : t ∈ nearU) : ‖G t‖ ≤ 5 := by
    have a := near_rat ht
    have g := near_shape ht
    have c : k ∈ box 0 (5/2) := by norm_num [box,IntervalRat.mem_def]; exact hk
    have v : G t ∈ box (-5) 5 := by
      unfold G correctionD
      simp only [show t^4 = t*t*t*t by ring,sq]
      flow_bound
    norm_num [box,IntervalRat.mem_def] at v; exact abs_le.mpr v
  exact (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (d t ht).hasDerivWithinAt) b hu hv

theorem lead_div (hu : U ∈ nearU) (hv : V ∈ nearU) :
    leading V - leading U = -(9/40)*(1+b/(V*U))*(V-U) := by
  have up : 0 < U := lt_of_lt_of_le (by norm_num) hu.1
  have vp : 0 < V := lt_of_lt_of_le (by norm_num) hv.1
  unfold leading prey; field_simp; ring

theorem target_lip (hu : U ∈ nearU) (hv : V ∈ nearU) (he : η ∈ Ioo 0 (1/500000))
    (hk : k ∈ Icc 0 (5/2)) : |target η k V-target η k U| ≤ |V-U| := by
  have a := near_rat hu
  have c := near_rat hv
  have g : -(9/40)*(1+b/(V*U)) ∈ box (-6/10) 0 := by unfold b; flow_bound
  norm_num [box,IntervalRat.mem_def] at g
  have l : |-(9/40)*(1+b/(V*U))| ≤ 6/10 := by rw [abs_le]; constructor <;> linarith [g.1,g.2]
  rw [target,target,add_sub_add_comm,lead_div hu hv,← mul_sub]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul η,abs_of_pos he.1]
  exact (add_le_add (mul_le_mul_of_nonneg_right l (abs_nonneg _))
    (mul_le_mul he.2.le (coef_lip hu hv hk) (abs_nonneg _) (by norm_num))).trans
      (by linarith [abs_nonneg (V-U)])

theorem target_linear (hu : U ∈ nearU) (hv : V ∈ nearU) (he : η ∈ Ioo 0 (1/500000))
    (hk : k ∈ Icc 0 (5/2)) (hm : |V-U| ≤ 11/10*η) :
    |target η k V-target η k U - leadingD U*(V-U)| ≤ 7*η*|V-U| := by
  have up : 0 < U := lt_of_lt_of_le (by norm_num) hu.1
  have vp : 0 < V := lt_of_lt_of_le (by norm_num) hv.1
  have a := near_rat hu
  have c := near_rat hv
  let L := 9/40*b/(V*U*U)
  have b' : L ∈ box 0 (11/10) := by unfold L b; flow_bound
  norm_num [box,IntervalRat.mem_def] at b'
  have eq : -(9/40)*(1+b/(V*U)) - leadingD U = L*(V-U) := by
    unfold L leadingD; field_simp; ring
  rw [target,target,add_sub_add_comm,lead_div hu hv,← mul_sub,add_sub_right_comm,
    ← sub_mul,eq]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul L,abs_of_nonneg b'.1,abs_mul η,abs_of_pos he.1]
  have g := mul_le_mul b'.2 hm (abs_nonneg _) (by norm_num)
  exact (add_le_add (mul_le_mul_of_nonneg_right g (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (coef_lip hu hv hk) he.1.le)).trans
      (by linarith only [mul_nonneg he.1.le (abs_nonneg (V-U))])

end RK
end
end RKPilot.Physical.Finite
