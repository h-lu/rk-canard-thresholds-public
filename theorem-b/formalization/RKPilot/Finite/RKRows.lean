module
public import RKPilot.Finite.RKStep

/-! Bounds for the rows, weights and the common linear relaxation on the full method neighborhood. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace RK
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

def row (w : Wing) (T : Method) (x : Vec) : Vec := fun i => sumRow ((orient T w).1 i) x
def avg (T : Method) (x : Vec) := sumRow T.2.1 x
def absc (w : Wing) (T : Method) : Vec := row w T 1

structure Table (w : Wing) (T : Method) : Prop where
  near : nearby w T
  order : SmallStep.orderTwo T

variable {w : Wing} {T : Method} {x y : Vec} {L H : ℝ}

theorem Table.lifted {q d t : ℝ} (w : Wing) (hq : q ∈ qRange) (hd : d ∈ dRange)
    (ht : t ∈ tRange) : Table w (lift q d t) :=
  ⟨lift_nearby w hq hd ht,lift_orderTwo q d t⟩

theorem row_linear (w : Wing) (T : Method) (a b : ℝ) (x y : Vec) (i : Index) :
    row w T (fun j => a*x j+b*y j) i = a*row w T x i + b*row w T y i := by
  simp only [row,sumRow,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

theorem avg_linear (T : Method) (a b : ℝ) (x y : Vec) :
    avg T (fun j => a*x j+b*y j) = a*avg T x + b*avg T y := by
  simp only [avg,sumRow,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

theorem Table.nonneg (h : Table w T) (i : Index) : 0 ≤ T.2.1 i := by
  have a : 1/4 ≤ weights i := by fin_cases i <;> norm_num [weights,Matrix.cons_val]
  linarith [(abs_lt.mp (h.near.2 i)).1]

theorem Table.avg_const (h : Table w T) (a : ℝ) : avg T (fun _ => a) = a := by
  rw [avg,sumRow,← Finset.sum_mul,h.order.2.1,one_mul]

theorem Table.avg_mem (h : Table w T) (hx : ∀ i, x i ∈ Icc L H) :
    avg T x ∈ Icc L H := by
  refine ⟨(h.avg_const L).symm.trans_le ?_,le_trans ?_ (h.avg_const H).le⟩
  · unfold avg sumRow
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i).1 (h.nonneg i)
  · unfold avg sumRow
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i).2 (h.nonneg i)

theorem Table.avg_box (h : Table w T) {I : IntervalRat} (hx : ∀ i, x i ∈ I) : avg T x ∈ I :=
  h.avg_mem (L := (I.lo : ℝ)) (H := (I.hi : ℝ)) hx

theorem Table.avg_abs (h : Table w T) (hx : ∀ i, |x i| ≤ H) : |avg T x| ≤ H :=
  abs_le.mpr (h.avg_mem fun i => abs_le.mp (hx i))

theorem Table.avg_absc (h : Table w T) : avg T (absc w T) = 1/2 := by
  obtain ⟨hr,hb,hc⟩ := h.order
  cases w
  · simpa only [avg,absc,row,sumRow,orient,Pi.one_apply,mul_one,hr] using hc
  · simp only [avg,absc,row,sumRow,orient,SmallStep.inverseTable,Pi.one_apply,mul_one,
      Finset.sum_sub_distrib,hr,hb,mul_sub,hc]
    norm_num

theorem Table.row_abs (h : Table w T) (hx : ∀ i, |x i| ≤ H) (i : Index) :
    |row w T x i| ≤ 1001/1000 * H := sumRow_bound (h.near.small i).le hx

theorem vec_abs (x : Vec) (i : Index) : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
theorem vec_le (lx : 0 ≤ H) (hx : ∀ i, |x i| ≤ H) : ‖x‖ ≤ H :=
  (pi_norm_le_iff_of_nonneg lx).mpr hx

theorem Table.row_close (h : Table w T) (hx : ∀ i, |x i| ≤ H) (i : Index) :
    |row w T x i - sumRow (reference w i) x| ≤ 3/10^7 * H := by
  have e : row w T x i - sumRow (reference w i) x =
      sumRow (fun j => (orient T w).1 i j - reference w i j) x := by
    simp only [row,sumRow,sub_mul,Finset.sum_sub_distrib]
  rw [e]
  exact sumRow_bound (by rw [Fin.sum_univ_three]
                         linarith only [h.near.1 i 0,h.near.1 i 1,h.near.1 i 2]) hx

theorem Table.shifted (h : Table w T) (x : Vec) (i : Index) :
    |row w T x i - 1/4 * x i| ≤ 84/100 * ‖x‖ := by
  let v := fun j => reference w i j - if j = i then 1/4 else 0
  have a : ∑ j, |v j| ≤ 5/6 := by
    unfold v
    cases w <;> fin_cases i <;>
      norm_num [Fin.sum_univ_three,reference,raw,weights,Matrix.cons_val]
  have e : sumRow v x = sumRow (reference w i) x - 1/4 * x i := by
    simp [v,sumRow,sub_mul,Finset.sum_sub_distrib,ite_mul]
  have b := sumRow_bound a (vec_abs x)
  rw [e] at b
  linarith only [abs_sub_le (row w T x i) (sumRow (reference w i) x) (1/4*x i),
    h.row_close (vec_abs x) i,b,norm_nonneg x]

theorem Table.row_nonneg_data (h : Table w T) (hx : ∀ i, x i ∈ Icc 0 (105/100))
    (i : Index) : row w T x i ∈ Icc (-(45/1000)) (106/100) := by
  have ax : ∀ i, |x i| ≤ 105/100 := by
    intro j; rw [abs_of_nonneg (hx j).1]; exact (hx j).2
  have a : -(44/1000) ≤ sumRow (reference w i) x := by
    have x0 := hx 0
    have x1 := hx 1
    have x2 := hx 2
    cases w <;> fin_cases i <;>
      norm_num [sumRow,Fin.sum_univ_three,reference,raw,weights,Matrix.cons_val] <;>
        linarith only [x0.1,x0.2,x1.1,x1.2,x2.1,x2.2]
  exact ⟨by linarith [(abs_le.mp (h.row_close ax i)).1],
    by linarith [(abs_le.mp (h.row_abs ax i)).2]⟩

end RK
end
end RKPilot.Physical.Finite
