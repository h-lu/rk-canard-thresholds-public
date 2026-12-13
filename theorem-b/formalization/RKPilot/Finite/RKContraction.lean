module
public import RKPilot.Finite.RKRate

/-! Explicit uniform contraction estimates for the two nonlinear stage systems. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace RK
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

variable {η p k D z d e : ℝ} {w : Wing} {T : Method} {X Y : Rate} {x y : Plane}

def secP (w : Wing) (η k D d e : ℝ) :=
  -w.sign * η * k * b / ((b+stageU w η k D d)*(b+stageU w η k D e))

theorem Domain.secP_eq (h : Domain w T η p k D z)
    (hd : d ∈ box (-3003/1000) (3003/1000)) (he : e ∈ box (-3003/1000) (3003/1000)) :
    response (stageU w η k D d) - response (stageU w η k D e) =
    secP w η k D d e * (d - e) := by
  have dp : 0 < b+stageU w η k D d := add_pos (by norm_num [b])
    (lt_of_lt_of_le (by norm_num [box]) (h.stage_U hd).1)
  have ep : 0 < b+stageU w η k D e := add_pos (by norm_num [b])
    (lt_of_lt_of_le (by norm_num [box]) (h.stage_U he).1)
  unfold response secP
  field_simp
  unfold stageU
  ring

theorem Domain.secP_mem (h : Domain w T η p k D z)
    (hd : d ∈ box (-3003/1000) (3003/1000)) (he : e ∈ box (-3003/1000) (3003/1000)) :
    secP w η k D d e ∈ box (-7/10^6) (7/10^6) := by
  have hd' := h.stage_U hd
  have he' := h.stage_U he
  obtain ⟨hs,_,hk,_⟩ := h.bounds
  have hw := sign_mem w
  unfold secP b
  flow_bound

theorem row_secant {a b c d A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B)
    {M : ℝ} (hc : |c| ≤ M) (hd : |d| ≤ M) :
    |a*c + b*d| ≤ (A+B)*M := by
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add
    ((abs_mul ..).trans_le (mul_le_mul ha hc (abs_nonneg _) ((abs_nonneg _).trans ha)))
    ((abs_mul ..).trans_le (mul_le_mul hb hd (abs_nonneg _) ((abs_nonneg _).trans hb))))

theorem Domain.rate_secant (h : Domain w T η p k D z)
    (hx : ‖x‖ ≤ 3003/1000) (hy : ‖y‖ ≤ 3003/1000) :
    ‖rate w η p k D z x - rate w η p k D z y‖ ≤ 86/100 * ‖x-y‖ := by
  obtain ⟨d,e⟩ := dot_mem hx
  obtain ⟨d',e'⟩ := dot_mem hy
  have hr := h.secP_mem d d'
  have hp := h.stage_P d'
  have ha := h.attack
  have hn := h.excess_box d e
  have hv := h.stage_Y e
  have hj := sign_mem w
  obtain ⟨hs,_,hk,hD,_⟩ := h.bounds
  let P := response (stageU w η k D y.1)
  let R := secP w η k D x.1 y.1
  let A := R * excess η k D z x.1 x.2 + P * (-2*D*k + η*k*k*(x.1+y.1))
  let B := P*k/30
  let C := 30*w.sign*chartAttack η p*R*stageY w η k D z x.2
  let E := w.sign*(chartAttack η p*P-m)*η*k
  have bA : A ∈ box (-79/100) (79/100) := by unfold A R P; flow_bound
  have bB : B ∈ box (-7/100) (7/100) := by unfold B P; flow_bound
  have bC : C ∈ box (-1/100) (1/100) := by unfold C R; flow_bound
  have bE : E ∈ box (-1/100) (1/100) := by unfold E P m; flow_bound
  have eq : response (stageU w η k D x.1) = P + R * (x.1-y.1) := by
    unfold P R; linarith only [h.secP_eq d d']
  have v : (rate w η p k D z x - rate w η p k D z y).1 =
      A*(x.1-y.1) + B*(x.2-y.2) := by
    simp only [Prod.fst_sub,rate,eq]
    unfold A B P excess
    ring
  have t : (rate w η p k D z x - rate w η p k D z y).2 =
      C*(x.1-y.1) + E*(x.2-y.2) := by
    simp only [Prod.snd_sub,rate,eq]
    unfold C E P stageY
    ring
  have dx : |x.1-y.1| ≤ ‖x-y‖ := le_max_left ..
  have dy : |x.2-y.2| ≤ ‖x-y‖ := le_max_right ..
  norm_num [box,IntervalRat.mem_def] at bA bB bC bE
  rw [Prod.norm_def,v,t,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  exact ⟨(row_secant (abs_le.mpr bA) (abs_le.mpr bB) dx dy).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)),
    (row_secant (abs_le.mpr bC) (abs_le.mpr bE) dx dy).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))⟩

theorem Domain.contract (h : Domain w T η p k D z) (hx : ‖X‖ ≤ 3) (hy : ‖Y‖ ≤ 3) :
    ‖iterate w T η p k D z X - iterate w T η p k D z Y‖ ≤ 9/10 * ‖X-Y‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have r := h.rate_secant (h.row hx i) (h.row hy i)
  rw [product_sub] at r
  exact r.trans (by linarith only [product_le (h.rows i).le (X-Y),norm_nonneg (X-Y)])

def solved (w : Wing) (T : Method) (η p k D z : ℝ) :=
  Classical.epsilon fun X => ‖X‖ ≤ 3 ∧ iterate w T η p k D z X = X

theorem Domain.solution (h : Domain w T η p k D z) :
    let X := solved w T η p k D z
    ‖X‖ ≤ 299/100 ∧ iterate w T η p k D z X = X ∧
    ∀ Y, ‖Y‖ ≤ 3 → iterate w T η p k D z Y = Y → Y = X := by
  let S := closedBall (0 : Rate) 3
  have mem (X : Rate) : X ∈ S ↔ ‖X‖ ≤ 3 := by simp [S,mem_closedBall]
  let F : S → S := fun X => ⟨iterate w T η p k D z X.val, (mem _).mpr
    ((h.into ((mem _).mp X.2)).trans (by norm_num))⟩
  have cf : ContractingWith (9/10 : ℝ≥0) F := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun X Y => ?_⟩
    change Dist.dist (iterate w T η p k D z X.val) (iterate w T η p k D z Y.val) ≤
      ((9/10:ℝ≥0):ℝ) * Dist.dist X.val Y.val
    simpa [dist_eq_norm] using h.contract ((mem _).mp X.2) ((mem _).mp Y.2)
  have ex : ∃ X, ‖X‖ ≤ 3 ∧ iterate w T η p k D z X = X := by
    let : Nonempty S := ⟨⟨0,mem_closedBall_self (by norm_num)⟩⟩
    let u := cf.fixedPoint F
    exact ⟨u.val,(mem _).mp u.2,congrArg Subtype.val cf.fixedPoint_isFixedPt⟩
  let Z := solved w T η p k D z
  have hz : ‖Z‖ ≤ 3 ∧ iterate w T η p k D z Z = Z := Classical.epsilon_spec ex
  have m := h.into hz.1
  rw [hz.2] at m
  refine ⟨m,hz.2,fun Y hy e => ?_⟩
  have c := h.contract hy hz.1
  rw [e,hz.2] at c
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

end RK
end
end RKPilot.Physical.Finite
