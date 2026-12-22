module
public import RKPilot.Finite.FlightGap

/-! Interpret the formal fast and normal rates as approximate physical stage data. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner.Flight
open Series

variable (a : Data ℂ) (x s : ℂ) (b : Series.Vector ℂ)
local notation "ev" => atPoint x s

def sample : Rates :=
  fun i => (ev (b.F i),10*ev ((a.rule depth).slow b i))

theorem sample_cap (u : Safe disk depth b) (h : Window x s) :
    ‖sample a x s b‖ ≤ 12 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  rw [Prod.norm_def,max_le_iff]
  refine ⟨(h.point _).trans ((u.fastMass i).trans (by norm_num)),?_⟩
  simp only [sample,norm_mul,Complex.norm_ofNat]
  linarith only [(h.point _).trans (budget.slow_mass (a := a) u i)]

theorem sample_mix (i : Stage) :
    mix a (sample a x s b) i =
      (ev ((a.rule depth).mix b.F i),10*(2*x*ev ((a.rule depth).mix b.F i)-ev ((a.rule depth).mix b.U i))) := by
  ext <;> simp only [mix,combine,sample,Fin.sum_univ_three,Rule.mix,Rule.slow,Data.rule,Data.map,
      map_add,map_mul,map_sub,embed_apply,at_C,at_X,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul]; ring

theorem sample_total (k : a.c = 1/4) :
    total a (sample a x s b) =
      (a.h*ev ((a.rule depth).pace b),10*a.h*(2*x*ev ((a.rule depth).pace b)-ev ((a.rule depth).mean b.U))) := by
  ext <;> simp only [total,combine,sample,Fin.sum_univ_three,Rule.pace,Rule.mean,Rule.slow,
    Data.rule,Data.map,map_add,map_mul,map_sub,embed_apply,at_C,at_X,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,k,weights,Matrix.cons_val] <;> push_cast <;> ring

theorem sample_stage (i : Stage) :
    stage a s (x,ev ((a.rule depth).W b)) (sample a x s b) i =
      (ev ((a.rule depth).shift b i), ev ((a.rule depth).W b)+ev ((a.rule depth).gap b i)) := by
  rw [stage,sample_mix,Rule.shift,Rule.gap,map_add,map_mul,map_add,map_mul,map_pow,
    show ev (a.rule depth).x = x from at_X x s,show ev (a.rule depth).s = s from at_S x s]
  unfold advance rise
  simp only
  congr 1
  ring

theorem sample_factor (i : Stage) :
    factor s (stage a s (x,ev ((a.rule depth).W b)) (sample a x s b) i) = ev ((a.rule depth).factor b i) := by
  rw [stage,sample_mix]
  have e : ev ((a.rule depth).mix ((a.rule depth).slow b) i) = 2*x*ev ((a.rule depth).mix b.F i)-ev ((a.rule depth).mix b.U i) := by
    simp only [Rule.mix,Rule.slow,Fin.sum_univ_three,map_add,map_mul,map_sub,
      show ev (a.rule depth).x = x from at_X x s]
    ring
  simp only [factor,advance,rise,Rule.factor,map_add,map_sub,map_one,map_pow,map_mul,e,
    show ev (a.rule depth).x = x from at_X x s,show ev (a.rule depth).s = s from at_S x s]
  ring

theorem sample_top (i : Stage) (k : a.c = 1/4) :
    top (stage a s (x,ev ((a.rule depth).W b)) (sample a x s b) i).1 = ev ((a.rule depth).top b i) := by
  have e : ev (a.rule depth).half = 1/2 := by simp [Rule.half,Data.rule,Data.map,k]; norm_num
  rw [sample_stage,Rule.top,map_sub,map_sub,map_one,map_mul,e]
  unfold top
  dsimp only
  ring
end Inner.Flight


end
end RKPilot.Physical.Finite
