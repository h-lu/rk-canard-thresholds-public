module
public import RKPilot.Finite.FlightForward

/-! The complementary matrix reverses a step with the same stages. The projection estimate works in both directions. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner.Flight
open Series

variable {a : Data ℂ} {x y s B C : ℂ} {p q v w : Pair} {X Y : Rates}

def inverse (a : Data ℂ) : Data ℂ := ⟨a.c,-a.h,fun i j => weights j-a.A i j⟩
def inward (w : Wing) (a : Data ℂ) : Data ℂ := match w with
  | .attracting => a
  | .repelling => inverse a

theorem advance_add (s : ℂ) (p v w : Pair) :
    advance s (advance s p v) w = advance s p (v+w) := by
  ext <;> simp [advance,rise] <;> ring

theorem mix_inverse (a : Data ℂ) (X : Rates) (i : Stage) :
    mix (inverse a) X i = mix a X i - total a X := by
  simp only [mix,total,inverse,combine,sub_smul,Finset.sum_sub_distrib,neg_smul,smul_sub]
  abel

theorem total_inverse (a : Data ℂ) (X : Rates) :
    total (inverse a) X = -total a X := by simp [total,inverse,combine]

theorem act_back (a : Data ℂ) (s B : ℂ) (p : Pair) (X : Rates) :
    act a s B (output (inverse a) s p X) X = act (inverse a) s B p X := by
  funext i
  simp only [act,stage,output,advance_add,mix_inverse,total_inverse,sub_eq_add_neg,add_comm]

theorem output_back (a : Data ℂ) (s : ℂ) (p : Pair) (X : Rates) :
    output a s (output (inverse a) s p X) X = p := by
  rw [output,output,advance_add,total_inverse,neg_add_cancel]
  simp [advance,rise]

structure Valid (a : Data ℂ) : Prop extends Params a where
  back : Params (inverse a)
  size : ‖a.h‖ ≤ 1

theorem Valid.direction (j : Valid a) (w : Wing) : Params (inward w a) := by
  cases w
  · exact j.toParams
  exact j.back

set_option exponentiation.threshold 300

theorem back_step (b : Valid a) (l : Room s B p) (v : ‖p.1‖ ≤ 5/100) (j : ‖p.2‖ ≤ 2) :
    ‖gap a s p-gap a s (step (inverse a) s B p)‖ ≤
      ‖a.h‖*(1/2*‖gap a s (step (inverse a) s B p)‖+6*‖B-a.column s‖+1/10^255) := by
  let X := solve (inverse a) s B p
  let q := output (inverse a) s p X
  have d : ‖X‖ ≤ 12 := l.bound b.back
  have k : Room s B q := ⟨l.slow,l.attack,
    (shift_le l.slow (total_cap b.back d) p).trans (by linarith only [v]),
    (l.step_height b.back j).trans (by norm_num)⟩
  have e : act a s B q X = X := (act_back ..).trans (l.fixed b.back)
  have m := forward b.toParams k d e
  rw [show output a s q X = p from output_back ..] at m
  exact m

theorem local_error (w : Wing) (b : Valid a) (l : Room s B p)
    (v : ‖p.1‖ ≤ 5/100) (j : ‖p.2‖ ≤ 2) :
    ‖gap a s (step (inward w a) s B p)‖ ≤
      2*‖gap a s p‖ + ‖a.h‖*(12*‖B-a.column s‖+2/10^255) := by
  cases w
  · change ‖gap a s (step a s B p)‖ ≤ _
    linarith only [forward_step b.toParams l,
      norm_sub_norm_le (gap a s (step a s B p)) (gap a s p),
      mul_le_mul_of_nonneg_right b.size (norm_nonneg (gap a s p)),norm_nonneg (gap a s p),
      mul_nonneg (norm_nonneg a.h) (norm_nonneg (B-a.column s)),norm_nonneg a.h]
  let q := step (inverse a) s B p
  have m := back_step b l v j
  have n := norm_sub_norm_le (gap a s q) (gap a s p)
  rw [norm_sub_rev] at n
  change ‖gap a s q‖ ≤ _
  change ‖gap a s p-gap a s q‖ ≤ ‖a.h‖*(1/2*‖gap a s q‖+6*‖B-a.column s‖+1/10^255) at m
  linarith only [n,m,mul_le_mul_of_nonneg_right b.size (norm_nonneg (gap a s q))]
end Inner.Flight


end
end RKPilot.Physical.Finite
