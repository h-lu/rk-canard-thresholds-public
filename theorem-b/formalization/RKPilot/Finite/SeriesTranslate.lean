module
public import RKPilot.Finite.SeriesNodes

/-! The translated stationary solution satisfies both stage equations modulo the weighted truncation ideal. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra

variable {K : Type} [CommRing K] {p q d : Poly K} {a : Data K} {b : Vector K} {n m : ℕ}

namespace Station
variable (z : Station n a) (u : Nil a)
include u

theorem tick_sq (i : Stage) (p : Poly K) : (tick a i*p)^2 = 0 := by
  unfold tick
  linear_combination (C (a.node i)*p)^2*nil u

theorem position (i : Stage) : (a.rule n).shift z.trial i = move (z.advance i) X := by
  rw [Rule.shift,z.mix_f u i,move_X]; rfl

theorem translate_top (i : Stage) :
    (a.rule n).top z.trial i = move (z.advance i) a.numerator := by
  rw [Rule.top,z.position u i,Data.numerator,map_sub,map_sub,map_mul,map_one,move_C,C_add]; rfl

omit u in
theorem line_eq : (a.rule n).W z.trial = z.W := by
  change C a.c+C a.c+(C a.c+C a.c+C a.c)*X+z.V = _
  rw [W,Data.line,C_add,C_add,C_add]

theorem translate_gap (i : Stage) :
    Same n ((a.rule n).W z.trial+(a.rule n).gap z.trial i) (move (z.advance i) z.W) := by
  rw [z.line_eq,Rule.gap,z.mix_n u,z.mix_f u,tick_sq u,mul_zero,add_zero,
    nil_move (z.nil_advance u i),advance]
  apply (Same.rfl _ _).add
  have d := z.steady.mul_left (tick a i)
  rw [show tick a i * (S*z.F*diff (a.line+z.V) 0) =
    S*(tick a i*z.F)*diff z.W 0 by unfold W; ring] at d
  exact d

theorem translate_factor (i : Stage) :
    Same n ((a.rule n).factor z.trial i)
      (move (z.advance i) (1-X^2+S*z.W)) := by
  have j := z.translate_gap u i
  rw [z.line_eq,Rule.gap,z.mix_n u,z.mix_f u,tick_sq u,mul_zero,add_zero] at j
  rw [Rule.factor,z.line_eq,z.mix_g u,map_add,map_sub,map_one,map_pow,map_mul,move_S,move_X,
    show (a.rule n).x = X from rfl,show (a.rule n).s = S from rfl]
  refine Same.trans (q := 1-(X+z.advance i)^2+S*(z.W+tick a i*z.N))
    ?_ ((Same.rfl _ _).add (j.mul_left S))
  have e : 1-(X:Poly K)^2+S*(z.W-tick a i*z.G) =
      1-(X+z.advance i)^2+S*(z.W+tick a i*z.N) := by
    have l := z.nil_advance u i
    unfold advance at l
    unfold advance N
    linear_combination l
  rw [e]
  exact Same.rfl _ _

theorem translateF (i : Stage) : High n ((a.rule n).residualF z.trial i) := by
  apply Same.trans _ (move_high (z.high_shift i) z.fast)
  rw [Rule.residualF,z.position u,z.translate_top u,map_sub,map_mul,map_sub,map_one,map_mul]
  exact (Same.rfl _ _).sub ((z.translate_gap u i).mul_left _)

theorem translateG (i : Stage) : High n ((a.rule n).residualG z.trial i) := by
  apply Same.trans _ (move_high (z.high_shift i) z.slow)
  have b : move (z.advance i) z.B = z.B := by rw [← z.axis_eq,move_axis]
  rw [Rule.residualG,z.position u,z.translate_top u,z.slow_trial,map_sub,map_mul,map_sub,
    map_one,map_mul,map_sub,map_mul,b]
  exact (Same.rfl _ _).sub ((z.translate_factor u i).mul_left _)

end Station

end Series

end
end RKPilot.Physical.Finite
