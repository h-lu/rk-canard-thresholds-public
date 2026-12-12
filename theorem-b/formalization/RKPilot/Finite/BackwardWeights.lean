module
public import RKPilot.Finite.RecurrenceSmooth
public import RKPilot.StatementB

/-! Exponential weights on phase and height, with complementary slopes for one and two derivatives. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Backward
open Recurrence
open scoped ContDiff Matrix.Norms.Elementwise
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

structure Scale where
  a : ℝ
  K : ℝ
  pos : 0 < a
  le : a ≤ 1
  one : 1 ≤ K

namespace Scale
variable (r : Scale)

theorem kp : 0 < r.K := zero_lt_one.trans_le r.one

def stretch : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (r.K • ContinuousLinearMap.snd ℝ ℝ ℝ)

def weight : Weight Plane := fun n =>
  { toFun := fun X => (r.a^n*X.1,r.a^n*X.2/r.K)
    invFun := fun X => (X.1/r.a^n,r.K*X.2/r.a^n)
    map_add' := fun X Y => by ext <;> simp [mul_add,add_div]
    map_smul' := fun t X => by ext <;> simp <;> ring
    left_inv := fun X => by
      have a := r.pos
      have k := r.kp
      ext <;> dsimp <;> field_simp
    right_inv := fun X => by
      have a := r.pos
      have k := r.kp
      ext <;> dsimp <;> field_simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

theorem inv (n : ℕ) (X : Plane) :
    (r.weight n).symm X = r.stretch (X.1/r.a^n,X.2/r.a^n) := by
  change (X.1/r.a^n,r.K*X.2/r.a^n) = (_,r.K*(X.2/r.a^n))
  rw [mul_div_assoc]; rfl

theorem norm (n : ℕ) (X : Plane) : ‖r.weight n X‖ ≤ r.a^n * ‖X‖ := by
  have a := r.pos
  have k := r.kp
  change max |r.a^n*X.1| |r.a^n*X.2/r.K| ≤ _
  rw [abs_div,abs_mul,abs_mul,abs_of_pos (pow_pos a n),abs_of_pos k]
  exact max_le (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity))
    ((div_le_self (by positivity) r.one).trans
      (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)))

theorem small (n : ℕ) (X : Plane) : ‖r.weight n X‖ ≤ ‖X‖ :=
  (r.norm n X).trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ r.pos.le r.le))

theorem norm_inv (n : ℕ) (X : Plane) : ‖(r.weight n).symm X‖ ≤ r.K*‖X‖/r.a^n := by
  have a := r.pos
  have k := r.kp
  change max |X.1/r.a^n| |r.K*X.2/r.a^n| ≤ _
  rw [abs_div,abs_div,abs_mul,abs_of_pos (pow_pos a n),abs_of_pos k]
  exact max_le
    (div_le_div_of_nonneg_right ((le_max_left ..).trans
      (le_mul_of_one_le_left (norm_nonneg X) r.one)) (by positivity))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right ..) k.le)
      (by positivity))

end Scale

def light {k : ℝ} (h : k ∈ stepRange) : Scale :=
  ⟨1-7/1000*k,1300,by linarith [h.2],by linarith [h.1],by norm_num⟩
def heavy {k : ℝ} (h : k ∈ stepRange) : Scale :=
  ⟨(light h).a^2,2400,sq_pos_of_pos (light h).pos,
    pow_le_one₀ (light h).pos.le (light h).le,by norm_num⟩

theorem balance {k : ℝ} (h : k ∈ stepRange) :
    Balance (light h).weight (heavy h).weight (fun n => 1/(light h).a^n) 3000 := by
  let a := (light h).a
  have p : 0 < a := (light h).pos
  refine ⟨by norm_num,fun i => (one_le_div (pow_pos p i)).mpr (pow_le_one₀ p.le (light h).le),
    ?_,?_⟩
  · intro i j _ hj X
    refine ((light h).norm_inv j X).trans ?_
    have u : (light h).K ≤ 3000*a := by
      change (1300:ℝ) ≤ 3000*(1-7/1000*k)
      linarith [h.2]
    have v := pow_le_pow_of_le_one p.le (light h).le hj
    rw [pow_succ] at v
    have e : (light h).K*a^i ≤ 3000*a^j := by
      linarith only [v,mul_le_mul_of_nonneg_right u (pow_pos p i).le]
    change _/a^j ≤ 3000*(1/a^i)*‖X‖
    field_simp
    linarith only [mul_le_mul_of_nonneg_right e (norm_nonneg X)]
  · intro i X
    refine (mul_le_mul_of_nonneg_left ((heavy h).norm i X) (sq_nonneg _)).trans_eq ?_
    change (1/a^i)^2 * ((a^2)^i * ‖X‖) = _
    rw [← pow_mul,mul_comm 2 i,pow_mul]
    field_simp

end Backward

end
end RKPilot.Physical.Finite
