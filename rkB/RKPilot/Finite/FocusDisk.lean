module
public import RKPilot.Finite.FocusBound
public import RKPilot.Finite.CauchyCircle

/-! The upper and lower attack approximations stay close on the whole step disk, and the normalized difference is quadratic at zero. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

namespace Focus
open Pack (Book Key)
open Pack.Certificate

def high (a : Knobs) (s h : ℂ) := (a.scheme.sweep h).column s
def gap (a : Knobs) (s h : ℂ) := high a s h-high a s 0-total a s h chosen

variable {a : Knobs} {s h : ℂ}
attribute [local irreducible] Data.trial Knobs.read Pack.Book.form

theorem scheme_order (a : Knobs) : a.scheme.Order := by
  refine ⟨a.unit,fun i => ?_⟩
  fin_cases i <;> norm_num [Knobs.scheme,Data.node,Fin.sum_univ_three,raw,skew,second,
    middle,Matrix.cons_val] <;> ring

theorem high_hol (a : Knobs) (s : ℂ) : Differentiable ℂ (high a s) := by
  intro t
  exact (Data.values (hol t) (fun h => a.scheme.sweep h) (fun _ => 0) (fun _ => s)
    (differentiableAt_const _) differentiableAt_id
      (fun _ _ => differentiableAt_const _) (differentiableAt_const _)
      (differentiableAt_const _)).2

theorem total_hol (a : Knobs) (s : ℂ) (L : List Cell) :
    Differentiable ℂ (fun t => total a s t L) := by
  induction L with
  | nil => simp [total]
  | cons c L ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    exact Differentiable.add (by simp only [term]; fun_prop) ih

theorem total_zero (a : Knobs) (s : ℂ) {L : List Cell}
    (v : ∀ c ∈ L, 2 ≤ Book.degH c.2) :
    total a s 0 L = 0 ∧ HasDerivAt (fun h => total a s h L) 0 0 := by
  induction L with
  | nil => simp [total]; exact hasDerivAt_const _ _
  | cons c L ih =>
    obtain ⟨f,g⟩ := ih (fun i hi => v i (List.mem_cons_of_mem _ hi))
    have j := v c List.mem_cons_self
    have b : term a s 0 c = 0 := by simp [term,zero_pow (show Book.degH c.2 ≠ 0 by omega)]
    have e : HasDerivAt (fun h => term a s h c) 0 0 := by
      simp only [term]
      apply ((((hasDerivAt_id' (0:ℂ)).div_const 12).pow (Book.degH c.2)).const_mul _).congr_deriv
      simp [zero_pow (show Book.degH c.2-1 ≠ 0 by omega)]
    simp only [total,List.map_cons,List.sum_cons] at *
    rw [b,f,zero_add]
    exact ⟨rfl,by simpa using! e.add g⟩

theorem gap_zero (a : Knobs) (s : ℂ) : gap a s 0 = 0 ∧ HasDerivAt (gap a s) 0 0 := by
  have m (c) (i : c ∈ chosen) : 2 ≤ Book.degH c.2 := by
    rw [← selection] at i
    exact dynamic_two (List.mem_filter.mp i).1
  obtain ⟨e,v⟩ := total_zero a s m
  have g : HasDerivAt (high a s) 0 0 := ((scheme_order a).derivatives 0 s).2
  exact ⟨by simp [gap,e],by simpa [gap] using! (g.sub_const (high a s 0)).sub v⟩

theorem gap_hol (a : Knobs) (s : ℂ) : Differentiable ℂ (gap a s) :=
  ((high_hol a s).sub_const _).sub (total_hol a s chosen)

namespace Box
variable (u : Box a s)
include u

theorem edge (j : ‖h‖ = 1) : ‖high a s h-low a s h‖ ≤ 3/10^41 := by
  let b := ({a with h := h} : Knobs)
  have t := (u.allowed j.le).attack_difference j
  have e : ‖atPoint 0 s (b.upper.B-(b.lower data).B)‖ ≤ 3/10^41 :=
    (Disk.eval_le (d := small) _ (by norm_num [small]) u.slow).trans t
  -- Identify the two schemes before evaluation. The column identity avoids
  -- unfolding the entire recursion at the fixed depth.
  have upper_value : atPoint 0 s b.upper.B = high a s h := by
    rw [Knobs.upper, high, show b.scheme = a.scheme.sweep h from rfl, Data.column_eq _ 0 s]
  rw [map_sub, upper_value, show atPoint 0 s (b.lower data).B = low a s h from value a s h] at e
  exact e

theorem value_error (j : ‖h‖ ≤ 1) : ‖high a s h-low a s h‖ ≤ 3/10^41 :=
  Cauchy.maximum (f := fun h => high a s h-low a s h)
    ((high_hol a s).sub (total_hol a s cells)).differentiableOn (by norm_num)
      (fun _ hz => u.edge hz) j

theorem absolute (j : ‖h‖ ≤ 1) : ‖high a s h - 3/8*s‖ ≤ 1/10^11 :=
  (norm_sub_le_norm_sub_add_norm_sub _ (low a s h) _).trans
    ((add_le_add (u.value_error j) (u.initial_error j)).trans (by norm_num))

theorem sphere (j : ‖h‖ ≤ 1) : ‖gap a s h‖ ≤ 6/10^41+‖total a s h rest‖ := by
  rw [gap,show high a s h-high a s 0-total a s h chosen =
      ((high a s h-low a s h)-(high a s 0-low a s 0))+total a s h rest by
        linear_combination difference a s h]
  refine (norm_add_le ..).trans (add_le_add_left ?_ _)
  exact (norm_sub_le ..).trans
    ((add_le_add (u.value_error j) (u.value_error (h := 0) (by norm_num))).trans (by norm_num))

end Box

namespace Box
variable (u : Box a s)
include u

theorem interior (j : ‖h‖ ≤ 1/8) : ‖gap a s h‖ ≤ 5/10^39*‖h‖^2 := by
  obtain ⟨v,k⟩ := gap_zero a s
  refine Cauchy.quadratic (gap_hol a s).differentiableOn (by norm_num) v k ?_ j
  intro z hz
  refine (u.sphere (h := z) (by rw [hz]; norm_num)).trans ?_
  have e := u.amount (by decide : 0 < 8) (h := z) (by push_cast; exact hz.le)
    rest (l := 2) (fun _ h => rest_degree h)
  rw [hz,quota] at e
  push_cast at e
  have l : (bill 8 2 rest:ℝ) ≤ 3*10^8 := by exact_mod_cast tight
  linarith only [e,l]

theorem disk (j : ‖h‖ ≤ 1) : ‖gap a s h‖ ≤ 9/10^36*‖h‖^2 := by
  obtain ⟨v,k⟩ := gap_zero a s
  refine Cauchy.quadratic (gap_hol a s).differentiableOn (by norm_num) v k ?_ j
  intro z hz
  refine (u.sphere hz.le).trans ?_
  have e := u.amount (by decide : 0 < 1) (h := z) (by simpa using hz.le)
    rest (l := 2) (fun _ h => rest_degree h)
  rw [hz,quota] at e
  push_cast at e
  have l : (bill 1 2 rest:ℝ) ≤ 8*10^12 := by exact_mod_cast full
  linarith only [e,l]

end Box

end Focus

end Inner

end
end RKPilot.Physical.Finite
