module
public import RKPilot.Finite.FlightField

/-! Difference bounds preserving the small abscissa motion when only the input height changes. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner.Flight
open Series

variable {a : Data ℂ} {x y s B C : ℂ} {p q v w : Pair} {X Y : Rates}

theorem square_delta (x y : ℂ) :
    ‖x^2-y^2‖ ≤ (‖x‖+‖y‖)*‖x-y‖ := by
  rw [sq_sub_sq,norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le ..) (norm_nonneg _)

theorem factor_delta (h : Tube p) (j : Tube q) (k : ‖s‖ ≤ 23/10^7) :
    ‖factor s p-factor s q‖ ≤ ‖p.1-q.1‖+23/10^7*‖p.2-q.2‖ := by
  rw [show factor s p-factor s q = s*(p.2-q.2)-(p.1^2-q.1^2) by unfold factor; ring]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul]
  linarith only [mul_le_mul_of_nonneg_right k (norm_nonneg (p.2-q.2)),
    square_delta p.1 q.1,mul_le_mul_of_nonneg_right
      (show ‖p.1‖+‖q.1‖ ≤ 1 by linarith only [h.x,j.x]) (norm_nonneg (p.1-q.1))]

theorem velocity_delta (h : Tube p) (j : Tube q) (k : ‖s‖ ≤ 23/10^7)
    (b : ‖B‖ ≤ 2/100) (c : ‖C‖ ≤ 2/100) :
    ‖velocity s B p-velocity s C q‖ ≤
      40*‖p.1-q.1‖+6/5*‖p.2-q.2‖+15*‖B-C‖ := by
  rw [Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub]
  constructor
  · refine (mul_delta (gain p.1) (gain q.1) p.2 q.2).trans ?_
    linarith only [mul_le_mul (gain_delta h.x j.x) h.height (norm_nonneg _) (norm_nonneg _),
      mul_le_mul_of_nonneg_right (gain_le j.x) (norm_nonneg (p.2-q.2)),
      norm_nonneg (p.1-q.1),norm_nonneg (B-C)]
  simp only [velocity,mul_assoc,← mul_sub]
  rw [norm_mul,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (mul_delta ..) (by norm_num : (0:ℝ) ≤ 10)).trans ?_
  linarith only [mul_le_mul (drift_delta (C := C) h.x j.x b) (factor_le h k) (norm_nonneg _)
    (by positivity),mul_le_mul (drift_le j.x c) (factor_delta h j k) (norm_nonneg _) (by norm_num),
    norm_nonneg (p.1-q.1),norm_nonneg (p.2-q.2),norm_nonneg (B-C)]

theorem rise_delta (a : ‖x‖ ≤ 55/1000) (b : ‖s‖ ≤ 23/10^7)
    (h : ‖v‖ ≤ 13) (j : ‖w‖ ≤ 13) :
    ‖rise x s v-rise x s w‖ ≤ 211/1000 * ‖v-w‖ := by
  rw [show rise x s v-rise x s w =
    2*x*(v.1-w.1)-(v.2-w.2)/10+s*(v.1^2-w.1^2) by unfold rise; ring]
  refine (norm_add_le ..).trans ((add_le_add (norm_sub_le ..) le_rfl).trans ?_)
  simp only [norm_mul,norm_div,Complex.norm_ofNat]
  have l : ‖v.1-w.1‖ ≤ ‖v-w‖ := fst (v-w)
  have r : ‖v.2-w.2‖ ≤ ‖v-w‖ := snd (v-w)
  have u : ‖v.1^2-w.1^2‖ ≤ 26*‖v-w‖ :=
    (square_delta ..).trans (mul_le_mul
      (by linarith only [(fst v).trans h,(fst w).trans j]) l (norm_nonneg _) (by norm_num))
  calc
    _ ≤ (2:ℝ)*(55/1000)*‖v-w‖+‖v-w‖/10+(23/10^7)*(26*‖v-w‖) := by gcongr
    _ ≤ _ := by linarith [norm_nonneg (v-w)]

theorem move_delta (a : ‖x‖ ≤ 55/1000) (b : ‖s‖ ≤ 23/10^7)
    (h : ‖v‖ ≤ 13) (j : ‖w‖ ≤ 13) (Z T : ℂ) :
    ‖(advance s (x,Z) v).1-(advance s (x,T) w).1‖ ≤ 23/10^7 * ‖v-w‖ ∧
    ‖(advance s (x,Z) v).2-(advance s (x,T) w).2‖ ≤ ‖Z-T‖+211/1000 * ‖v-w‖ := by
  constructor
  · simp only [advance,add_sub_add_left_eq_sub,← mul_sub,norm_mul]
    exact mul_le_mul b (fst (v-w)) (norm_nonneg _) (by norm_num)
  simp only [advance,add_sub_add_comm]
  exact (norm_add_le ..).trans (add_le_add le_rfl (rise_delta a b h j))
end Inner.Flight


end
end RKPilot.Physical.Finite
