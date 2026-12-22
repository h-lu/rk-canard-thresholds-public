module
public import RKPilot.Finite.FlightSample

/-! Translate the two cleared stage residuals and the divided graph equation back to the step solver. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner.Flight
open Series

variable (a : Data ℂ) (x s : ℂ) (b : Series.Vector ℂ)
local notation "ev" => atPoint x s

theorem fast_eq (i : Stage) (k : a.c = 1/4) :
    let P := stage a s (x,ev ((a.rule depth).W b)) (sample a x s b) i
    (1-P.1)*(sample a x s b i).1-top P.1*P.2 = ev ((a.rule depth).residualF b i) := by
  dsimp only
  rw [sample_top a x s b i k,sample_stage,Rule.residualF,map_sub,map_mul,map_mul,map_sub,
    map_one,map_add]
  rfl

theorem slow_eq (i : Stage) (k : a.c = 1/4) :
    let P := stage a s (x,ev ((a.rule depth).W b)) (sample a x s b) i
    (1-P.1)*(sample a x s b i).2-10*(P.1-ev b.B*top P.1)*factor s P =
      10*ev ((a.rule depth).residualG b i) := by
  dsimp only
  rw [sample_factor,sample_top a x s b i k,sample_stage]
  simp only [sample,Rule.residualG,map_sub,map_mul,map_one]
  ring

theorem moved (k : a.c = 1/4) :
    (output a s (x,ev ((a.rule depth).W b)) (sample a x s b)).1 =
      x+ev ((a.rule depth).advance b) := by
  rw [output,sample_total _ _ _ _ k,Rule.advance,map_mul,map_mul,
    show ev (a.rule depth).s = s from at_S x s,show ev (a.rule depth).h = a.h from at_C x s _]
  rfl

theorem landed (k : a.c = 1/4) :
    let Q := output a s (x,ev ((a.rule depth).W b)) (sample a x s b)
    Q.2 - atPoint Q.1 s ((a.rule depth).W b) =
      -a.h*ev ((a.rule depth).residualW b) := by
  dsimp only
  rw [moved _ _ _ _ k,output,sample_total _ _ _ _ k,Rule.residualW,Rule.descent]
  have z := at_difference b.V ((a.rule depth).advance b) x s
  have j : ev ((a.rule depth).advance b) = s*(a.h*ev ((a.rule depth).pace b)) := by
    rw [Rule.advance,map_mul,map_mul,show ev (a.rule depth).s = s from at_S x s,
      show ev (a.rule depth).h = a.h from at_C x s _]
  have t : (a.rule depth).W b = Series.C (1/2) +
      Series.C (3/4)*Series.X+b.V := by
    rw [Rule.W,Rule.line,Rule.half,Data.rule,Data.map]
    norm_num [embed_apply,← Series.C_add,k]
  simp only [advance,rise,t,map_sub,map_mul,map_add,at_C,at_X,
    show ev (a.rule depth).s = s from at_S x s,show ev (a.rule depth).h = a.h from at_C x s _,
    show ev (a.rule depth).c = a.c from at_C x s _,Rule.half,k]
  change atPoint _ s b.V - _ = ev ((a.rule depth).divided b.V ((a.rule depth).advance b)) * _ at z
  rw [j] at z ⊢
  linear_combination -z
end Inner.Flight


end
end RKPilot.Physical.Finite
