module
public import RKPilot.Finite.FlightDefect

/-! A posteriori stage and landing tolerances for the finite high-order trial. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner.Flight
open Series

variable {a : Data ℂ} {x y s B C : ℂ} {p q v w : Pair} {X Y : Rates}

set_option exponentiation.threshold 300
attribute [local irreducible] Data.trial

theorem divide_small (h : ‖x‖ ≤ 56/1000) (y : ℂ) (b : ‖(1-x)*y‖ ≤ 2/10^259) :
    ‖y‖ ≤ 1/10^258 := by
  rw [norm_mul] at b
  linarith only [mul_le_mul_of_nonneg_right (denom h) (norm_nonneg y),b]

theorem sample_error (b : Params a) (l : Window x s) :
    let Y := sample a x s (a.trial depth)
    ‖act a s (a.column s) (x,sheet a s x) Y-Y‖ ≤ 1/10^258 := by
  let Y := sample a x s (a.trial depth)
  let p := (x,sheet a s x)
  have k : a.c = 1/4 := by linear_combination (1/4:ℂ)*b.unit
  have t : sheet a s x = atPoint x s ((a.rule depth).W (a.trial depth)) := a.height_eq x s
  have h := sample_cap a x s _ (budget.trial b) l
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  let P := stage a s p Y i
  have u : Tube P := (sheet_room b l).shift (mix_cap b h i)
  have n := denom_ne u.x
  have f : ‖(1-P.1)*(Y i).1-top P.1*P.2‖ ≤ 2/10^260 := by
    unfold P p Y
    rw [t,fast_eq _ _ _ _ _ k]
    exact l.fast b i
  have g : ‖(1-P.1)*(Y i).2-10*(P.1-a.column s*top P.1)*factor s P‖ ≤ 2/10^259 := by
    unfold P p Y
    rw [t,a.column_eq x,slow_eq _ _ _ _ _ k,norm_mul,Complex.norm_ofNat]
    linarith only [l.slow_rate b i]
  change ‖velocity s (a.column s) P-Y i‖ ≤ _
  rw [Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub]
  constructor
  · apply divide_small u.x
    rw [show (1-P.1)*((velocity s (a.column s) P).1-(Y i).1) =
        -((1-P.1)*(Y i).1-top P.1*P.2) by
          simp only [velocity,gain]; field_simp; ring,norm_neg]
    exact f.trans (by norm_num)
  apply divide_small u.x
  rw [show (1-P.1)*((velocity s (a.column s) P).2-(Y i).2) =
      -((1-P.1)*(Y i).2-10*(P.1-a.column s*top P.1)*factor s P) by
        simp only [velocity,drift]; field_simp; ring,norm_neg]
  exact g

theorem sample_gap (b : Params a) (l : Window x s) :
    ‖gap a s (output a s (x,sheet a s x) (sample a x s (a.trial depth)))‖ ≤
      ‖a.h‖*(2/10^260) := by
  have k : a.c = 1/4 := by linear_combination (1/4:ℂ)*b.unit
  simp only [gap,sheet,Data.height_eq]
  rw [landed _ _ _ _ k,norm_mul,norm_neg]
  exact mul_le_mul_of_nonneg_left (l.descent b) (norm_nonneg _)
end Inner.Flight


end
end RKPilot.Physical.Finite
