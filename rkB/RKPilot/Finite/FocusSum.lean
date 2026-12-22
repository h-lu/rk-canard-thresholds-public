module
public import RKPilot.Finite.FocusLedger

/-! Evaluation of the sparse attack column at zero spatial displacement. The constant-in-step records cancel from the difference. -/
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

def term (a : Knobs) (s h : ℂ) (c : Cell) : ℂ :=
  let i := c.1
  (Book.coeff c.2:ℂ) * (s/16)^i.1 * a.p^i.2.1 * a.t^i.2.2.1 *
      a.r^i.2.2.2.1 * a.d^i.2.2.2.2 * (h/12)^(Book.degH c.2)

def total (a : Knobs) (s h : ℂ) (l : List Cell) := (l.map (term a s h)).sum
def low (a : Knobs) (s h : ℂ) := total a s h cells

variable (a : Knobs) (s h : ℂ)

theorem parts (l : List Cell) (p : Cell → Bool) :
    total a s h l = total a s h (l.filter p) + total a s h (l.filter fun c => !p c) := by
  simpa only [List.map_append,List.sum_append,total] using
    ((List.filter_append_perm p l).map (term a s h)).sum_eq.symm

theorem lookup (c : Cell) (u : Book.degX c.2 = 0) :
    atPoint 0 s (({a with h := h} : Knobs).read (Book.cell c.1 c.2)) = term a s h c := by
  rw [Book.cell,Knobs.read_cell,at_single]
  simp only [Book.slot,Knobs.scalar,u,pow_zero,one_mul,mul_one,term,div_eq_mul_inv,mul_pow]
  ring

theorem form (b : Book) : Book.form b =
    ((Pack.keys.flatMap fun i => (b i).map (Prod.mk i)).map
      (fun c : Cell => Book.cell c.1 c.2)).sum := by
  unfold Book.form
  rw [List.sum_toFinset _ Pack.keys_nodup]
  generalize Pack.keys = l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.flatMap_cons,List.map_append,List.sum_append]
    simp [Book.row,Function.comp_def]

attribute [local irreducible] Book.form Knobs.read
theorem value : atPoint 0 s ((({a with h := h} : Knobs).lower data).B) = low a s h := by
  change atPoint 0 s (({a with h := h} : Knobs).read (Book.form bookB)) = _
  rw [form,show (Pack.keys.flatMap fun i => (bookB i).map (Prod.mk i)) = cells from rfl,
      map_list_sum,map_list_sum,List.map_map,List.map_map,low,total]
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun i hi => lookup a s h i (eq_of_beq (List.all_eq_true.mp spatial i hi))

theorem initial :
    low a s h = (3/8)*s + total a s h other := by
  rw [low,parts _ _ _ _ leading,starts]
  congr 1
  norm_num [total,term,Book.coeff,Book.positive,Book.mag,Book.degH]
  ring

theorem dynamic_two {i : Cell} (hi : i ∈ cells.filter dynamic) : 2 ≤ Book.degH i.2 :=
  of_decide_eq_true (List.all_eq_true.mp square _ hi)

theorem difference :
    low a s h - low a s 0 = total a s h chosen + total a s h rest := by
  have e : total a s h (cells.filter fun c => !dynamic c) =
      total a s 0 (cells.filter fun c => !dynamic c) := by
    unfold total
    apply congrArg List.sum
    apply List.map_congr_left
    intro c hc
    have v : Book.degH c.2 = 0 := by simpa [dynamic] using (List.mem_filter.mp hc).2
    simp [term,v]
  have t : total a s 0 (cells.filter dynamic) = 0 := by
    unfold total
    apply List.sum_eq_zero
    intro r hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    have u := dynamic_two hc
    simp [term,zero_pow (show Book.degH c.2 ≠ 0 from by omega)]
  rw [low,low,parts _ _ h _ dynamic,parts _ _ 0 _ dynamic,e,t,zero_add,add_sub_cancel_right,
    parts _ _ _ (cells.filter dynamic) chosen.contains,selection]
  rfl

theorem rest_degree {i : Cell} (hi : i ∈ rest) : 2 ≤ Book.degH i.2 :=
  dynamic_two (List.mem_filter.mp hi).1

end Focus

end Inner

end
end RKPilot.Physical.Finite
