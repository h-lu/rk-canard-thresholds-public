module
public import RKPilot.Finite.RKBox

/-! Rates of the simultaneous original stages. The second component of the rate vector carries a factor of thirty for the product norm. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace RK
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

def stageU (w : Wing) (η k D d : ℝ) := startU w D - w.sign * η * k * d
def stageY (w : Wing) (η k D z e : ℝ) := prey (startU w D) + η * (z + k * e/30)
def excess (η k D z d e : ℝ) := z + k*e/30 - 2*D*k*d + η*k*k*d*d
def rate (w : Wing) (η p k D z : ℝ) (x : Plane) : Plane :=
  let P := response (stageU w η k D x.1)
  (P * excess η k D z x.1 x.2,
    30*w.sign*(chartAttack η p * P - m) * stageY w η k D z x.2)

def product (v : Vec) (X : Rate) : Plane :=
  (sumRow v (fun j => (X j).1), sumRow v (fun j => (X j).2))
def iterate (w : Wing) (T : Method) (η p k D z : ℝ) (X : Rate) : Rate :=
  fun i => rate w η p k D z (product ((orient T w).1 i) X)

variable {η p k D z d e : ℝ} {w : Wing} {T : Method} {X Y : Rate}

theorem product_eq (v : Vec) (X : Rate) :
    product v X = ∑ j, v j • X j := by
  ext <;> simp [product,sumRow,Prod.fst_sum,Prod.snd_sum]
theorem product_le {v : Vec} (hv : ∑ i, |v i| ≤ 1001/1000) (X : Rate) :
    ‖product v X‖ ≤ 1001/1000 * ‖X‖ := by
  rw [product_eq]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ i, |v i| * ‖X‖ := Finset.sum_le_sum fun i _ => by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm X i) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hv (norm_nonneg X)

theorem product_sub (v : Vec) (X Y : Rate) :
    product v X - product v Y = product v (X-Y) := by
  simp only [product_eq,Pi.sub_apply,smul_sub,Finset.sum_sub_distrib]

theorem dot_mem {x : Plane} (hx : ‖x‖ ≤ 3003/1000) :
    x.1 ∈ box (-3003/1000) (3003/1000) ∧ x.2 ∈ box (-3003/1000) (3003/1000) := by
  norm_num [box,IntervalRat.mem_def,Prod.norm_def,Real.norm_eq_abs,abs_le] at hx ⊢
  exact hx

namespace Domain

theorem bounds (h : Domain w T η p k D z) :
    η ∈ box 0 (1/500000) ∧ p ∈ box (28/100) (29/100) ∧
    k ∈ box (-2501/1000) (2501/1000) ∧ D ∈ box (-206/1000) (206/1000) ∧
    z ∈ box (-55/100) (55/100) := by
  norm_num [box,IntervalRat.mem_def]
  have a := abs_lt.mp h.dist
  have b := abs_lt.mp h.high
  have c := abs_lt.mp h.step
  refine ⟨⟨h.slow.1.le,h.slow.2.le⟩,⟨?_,h.param.2.le⟩,⟨?_,c.2.le⟩,⟨?_,?_⟩,?_,?_⟩ <;>
    linarith [a.1,a.2,b.1,b.2,h.param.1,c.1]

theorem start (h : Domain w T η p k D z) :
    startU w D ∈ box (194/1000) (606/1000) := by
  have hw := sign_mem w
  have hd := h.bounds.2.2.2.1
  unfold startU u
  flow_bound

theorem f_box (h : Domain w T η p k D z) :
    prey (startU w D) ∈ box (31/100) (36/100) := by
  have a := abs_lt.mp h.dist
  rw [prey_eq,startU,add_sub_cancel_left,sq,mul_mul_mul_comm,sign_sq,one_mul]
  norm_num [box,IntervalRat.mem_def]
  constructor <;> nlinarith [sq_nonneg D,mul_nonneg (sub_nonneg.mpr a.1.le) (sub_nonneg.mpr a.2.le)]

theorem attack (h : Domain w T η p k D z) :
    chartAttack η p ∈ box (135/100) (1351/1000) := by
  obtain ⟨he,hp,_⟩ := h.bounds
  unfold chartAttack
  flow_bound

theorem attack_pos (h : Domain w T η p k D z) : 0 < chartAttack η p :=
  lt_of_lt_of_le (by norm_num [box]) h.attack.1

theorem stage_U (h : Domain w T η p k D z) (hd : d ∈ box (-3003/1000) (3003/1000)) :
    stageU w η k D d ∈ box (1939/10000) (6061/10000) := by
  obtain ⟨he,_,hk,_⟩ := h.bounds
  have hu := h.start
  have hs := sign_mem w
  unfold stageU
  flow_bound

theorem stage_P (h : Domain w T η p k D z) (hd : d ∈ box (-3003/1000) (3003/1000)) :
    response (stageU w η k D d) ∈ box (49/100) (753/1000) := by
  have hu := h.stage_U hd
  rw [response_eq (lt_of_lt_of_le (by norm_num [box]) hu.1)]
  unfold b
  flow_bound

theorem stage_Y (h : Domain w T η p k D z) (he : e ∈ box (-3003/1000) (3003/1000)) :
    stageY w η k D z e ∈ box (309/1000) (361/1000) := by
  obtain ⟨hs,_,hk,_,hz⟩ := h.bounds
  have hf := h.f_box
  unfold stageY
  flow_bound

theorem excess_box (h : Domain w T η p k D z)
    (hd : d ∈ box (-3003/1000) (3003/1000)) (he : e ∈ box (-3003/1000) (3003/1000)) :
    excess η k D z d e ∈ box (-391/100) (391/100) := by
  obtain ⟨hs,_,hk,hD,hz⟩ := h.bounds
  unfold excess
  flow_bound

theorem rate_bound (h : Domain w T η p k D z) {x : Plane} (hx : ‖x‖ ≤ 3003/1000) :
    ‖rate w η p k D z x‖ ≤ 299/100 := by
  obtain ⟨hd,he⟩ := dot_mem hx
  have hp := h.stage_P hd
  have hy := h.stage_Y he
  have hx' := h.excess_box hd he
  have ha := h.attack
  have hw := sign_mem w
  have a : (rate w η p k D z x).1 ∈ box (-299/100) (299/100) := by
    dsimp only [rate]
    flow_bound
  have b : (rate w η p k D z x).2 ∈ box (-299/100) (299/100) := by
    dsimp only [rate,m]
    flow_bound
  norm_num [Prod.norm_def,Real.norm_eq_abs,abs_le,box,IntervalRat.mem_def] at a b ⊢
  exact ⟨a,b⟩

theorem row (h : Domain w T η p k D z) (hx : ‖X‖ ≤ 3) (i : Index) :
    ‖product ((orient T w).1 i) X‖ ≤ 3003/1000 :=
  (product_le (h.rows i).le X).trans (by linarith)

theorem into (h : Domain w T η p k D z) (hx : ‖X‖ ≤ 3) :
    ‖iterate w T η p k D z X‖ ≤ 299/100 :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun i => h.rate_bound (h.row hx i))
end Domain

end RK
end
end RKPilot.Physical.Finite
