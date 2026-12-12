module
public import RKPilot.Finite.RKSmooth

/-! Affine reconstruction and exact identities with the original physical stage equations. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace RK
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

def move (w : Wing) (η p k D z : ℝ) (x : Plane) : Plane :=
  (stageU w η k D x.1,stageY w η k D z x.2 / chartAttack η p)
def reconstruct (w : Wing) (T : Method) (η p k D z : ℝ) (X : Rate) : Rate :=
  fun i => move w η p k D z (product ((orient T w).1 i) X)
def decode (w : Wing) (η p : ℝ) (S : Rate) : Rate := fun j =>
  let f := field η (chartAttack η p) (S j)
  (-f.1/η,30*w.sign*chartAttack η p*f.2/η)
def selected (w : Wing) (T : Method) (η p k D z : ℝ) :=
  reconstruct w T η p k D z (solved w T η p k D z)

variable {η p k D z : ℝ} {w : Wing} {T : Method} {X S : Rate}

theorem move_chart (w : Wing) (η p k D z : ℝ) (x : Plane) :
    move w η p k D z x = atSource w η p (D-η*k*x.1) (excess η k D z x.1 x.2) := by
  ext
  · simp only [move,stageU,atSource,startU]; ring
  · simp only [move,stageY,atSource,prey_eq,startU,add_sub_cancel_left,mul_pow,
      show w.sign ^ 2 = 1 from (sq _).trans (sign_sq w),excess]
    ring

theorem Domain.decode_reconstruct (h : Domain w T η p k D z) (X : Rate) :
    decode w η p (reconstruct w T η p k D z X) = iterate w T η p k D z X := by
  have ha := h.attack_pos.ne'
  have he := h.slow.1.ne'
  funext i
  let x := product ((orient T w).1 i) X
  have m : prey (stageU w η k D x.1) - stageY w η k D z x.2 =
      -η * excess η k D z x.1 x.2 := by
    simp only [stageU,startU,stageY,prey_eq,excess]
    cases w <;> simp only [Wing.sign] <;> ring
  change (-(field η _ (move w η p k D z x)).1/η,
    30*w.sign*chartAttack η p*(field η _ (move w η p k D z x)).2/η) = rate w η p k D z x
  ext
  · simp only [field,move,rate,mul_div_cancel₀ _ ha,m]
    field_simp
  · simp only [field,move,rate]
    field_simp

theorem Domain.output_eq (h : Domain w T η p k D z) (v : Vec) (S : Rate) :
    stepOutput v (field η (chartAttack η p)) (w.sign*k) (atSource w η p D z) S =
      move w η p k D z (product v (decode w η p S)) := by
  have ha := h.attack_pos.ne'
  have he := h.slow.1.ne'
  ext <;> simp only [stepOutput,atSource,move,stageU,stageY,product,sumRow,decode,
    Fin.sum_univ_three,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    <;> field_simp <;> ring

theorem Domain.stages_iff (h : Domain w T η p k D z) (S : Rate) :
    Stages (orient T w).1 (field η (chartAttack η p)) (w.sign*k) (atSource w η p D z) S ↔
      S = reconstruct w T η p k D z (decode w η p S) := by
  unfold Stages
  conv_rhs => rw [funext_iff]
  exact forall_congr' fun i => iff_of_eq (congrArg (S i = ·) (h.output_eq ((orient T w).1 i) S))

theorem Domain.decode_selected (h : Domain w T η p k D z) :
    decode w η p (selected w T η p k D z) = solved w T η p k D z :=
  (h.decode_reconstruct _).trans h.solution.2.1

theorem Domain.satisfies (h : Domain w T η p k D z) :
    Stages (orient T w).1 (field η (chartAttack η p)) (w.sign*k) (atSource w η p D z)
      (selected w T η p k D z) := by
  rw [h.stages_iff,h.decode_selected]
  rfl

theorem Domain.fixed (h : Domain w T η p k D z)
    (hs : Stages (orient T w).1 (field η (chartAttack η p)) (w.sign*k) (atSource w η p D z) S) :
    iterate w T η p k D z (decode w η p S) = decode w η p S := by
  rw [← h.decode_reconstruct, ← (h.stages_iff _).mp hs]

theorem Domain.unique (h : Domain w T η p k D z)
    (hs : Stages (orient T w).1 (field η (chartAttack η p)) (w.sign*k) (atSource w η p D z) S)
    (hx : ‖decode w η p S‖ ≤ 3) : S = selected w T η p k D z := by
  have e := h.solution.2.2 _ hx (h.fixed hs)
  exact ((h.stages_iff _).mp hs).trans (congrArg _ e)

end RK
end
end RKPilot.Physical.Finite
