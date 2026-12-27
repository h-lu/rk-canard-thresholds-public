module
public import RKPilot.Finite.FlowData
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Normed.Ring.Units

/-! A common open neighborhood of the two physical RK stage problems. The last pair of coordinates is (distance from the section, a times the incident chart height). -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace RK
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

abbrev Index := Fin 3
abbrev Vec := Index → ℝ
abbrev Rate := Index → Plane
abbrev Inp := Method × ℝ × ℝ × ℝ × Plane

def input (T : Method) (η p k D z : ℝ) : Inp := (T,η,p,k,D,z)
def startU (w : Wing) (D : ℝ) := u + w.sign * D
def atSource (w : Wing) (η p D z : ℝ) : Plane :=
  (startU w D,(prey (startU w D) + η*z) / chartAttack η p)

def sumRow (v x : Vec) : ℝ := ∑ j, v j * x j

theorem sumRow_bound {v x : Vec} {L B : ℝ} (rv : ∑ i, |v i| ≤ L) (bx : ∀ i, |x i| ≤ B) :
    |sumRow v x| ≤ L * B := by
  calc
    |sumRow v x| ≤ ∑ i, |v i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |v i| * B := Finset.sum_le_sum fun i _ =>
      by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (bx i) (abs_nonneg _)
    _ ≤ L * B := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right rv ((abs_nonneg _).trans (bx 0))

theorem sumRow_sub (v x y : Vec) :
    sumRow v x - sumRow v y = sumRow v (fun i => x i - y i) := by
  simp only [sumRow,mul_sub,Finset.sum_sub_distrib]

def rowSmall (A : Mat3) : Prop := ∀ i, ∑ j, |A i j| < 1001/1000

def reference (w : Wing) (i j : Index) :=
  match w with
  | .attracting => raw i j / 48
  | .repelling => weights j - raw i j / 48

def nearby (w : Wing) (T : Method) : Prop :=
  (∀ i j, |(orient T w).1 i j - reference w i j| < 1/10^7) ∧
  ∀ i, |T.2.1 i - weights i| < 1/10^7

variable {q d t η p k D z : ℝ} {w : Wing} {T : Method}

theorem lift_entries (hq : q ∈ qRange) (hd : d ∈ dRange) (ht : t ∈ tRange)
    (i j : Index) : |tableau q d t i j - raw i j / 48| < 1/10^7 := by
  have qq : q ∈ box (3/4) (1+1/75000) := by
    norm_num [box,IntervalRat.mem_def,qRange] at hq ⊢; exact hq
  have dd : d ∈ box (1/2) (3/2) := by
    norm_num [box,IntervalRat.mem_def,dRange] at hd ⊢; exact hd
  have tt : t ∈ box (3/4) (11/8) := by
    norm_num [box,IntervalRat.mem_def,tRange] at ht ⊢; exact ht
  have sk (n : Index) : skew n ∈ box (-1) 1 := by
    fin_cases n <;> norm_num [skew,box,IntervalRat.mem_def,Matrix.cons_val]
  have mi : middle i ∈ box 0 1 := by
    fin_cases i <;> norm_num [middle,box,IntervalRat.mem_def,Matrix.cons_val]
  have se : second j ∈ box (-2) 1 := by
    fin_cases j <;> norm_num [second,box,IntervalRat.mem_def,Matrix.cons_val]
  have si := sk i
  have sj := sk j
  have h : tableau q d t i j - raw i j / 48 ∈ box (-1/10^8) (1/10^8) := by
    unfold tableau
    rw [add_assoc,add_sub_cancel_left]
    rw [show (10:ℝ)^9 = 1000000000 by norm_num]
    unfold t₀ δ₀
    flow_bound
  norm_num [box,IntervalRat.mem_def] at h
  rw [abs_lt]; constructor <;> linarith [h.1,h.2]

theorem lift_nearby (w : Wing) (hq : q ∈ qRange) (hd : d ∈ dRange) (ht : t ∈ tRange) :
    nearby w (lift q d t) := by
  refine ⟨fun i j => ?_, fun i => by simp [lift]⟩
  have h := lift_entries hq hd ht i j
  cases w
  · exact h
  · change |(weights j - tableau q d t i j) - (weights j - raw i j/48)| < _
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact h

theorem reference_rows (w : Wing) (i : Index) : ∑ j, |reference w i j| ≤ 1 := by
  cases w <;> fin_cases i <;>
    norm_num [Fin.sum_univ_three,reference,raw,weights,Matrix.cons_val]

theorem nearby.small (h : nearby w T) : rowSmall (orient T w).1 := by
  intro i
  have le (j) : |(orient T w).1 i j| ≤ |reference w i j| + 1/10^7 :=
    by
      have he := abs_sub_le ((orient T w).1 i j) (reference w i j) 0
      rw [sub_zero,sub_zero] at he
      linarith [(h.1 i j)]
  exact lt_of_le_of_lt (Finset.sum_le_sum fun j _ => le j) (by
    rw [Finset.sum_add_distrib]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      using (show ∑ j, |reference w i j| + (3:ℝ)*(1/10^7) < 1001/1000 by
        linarith [reference_rows w i]))

theorem nearby_eventually (h : nearby w T) : ∀ᶠ T' in 𝓝 T, nearby w T' := by
  unfold nearby
  rw [eventually_and]
  constructor
  · simp only [Filter.eventually_all]
    intro i j
    have c : Continuous (fun S : Method => |(orient S w).1 i j - reference w i j|) := by
      cases w <;> unfold orient <;> simp only [SmallStep.inverseTable] <;> fun_prop
    exact c.continuousAt.eventually_lt continuousAt_const (h.1 i j)
  · rw [Filter.eventually_all]
    intro i
    have c : Continuous (fun S : Method => |S.2.1 i-weights i|) := by fun_prop
    exact c.continuousAt.eventually_lt continuousAt_const (h.2 i)

/-- The contraction works on an open box, including a neighborhood of zero
step and of the upper face. Order assumptions are unnecessary here. -/
structure Domain (w : Wing) (T : Method) (η p k D z : ℝ) : Prop where
  rows : rowSmall (orient T w).1
  slow : η ∈ Ioo 0 (1/500000)
  param : p ∈ Ioo (28/100) (29/100)
  step : |k| < 2501/1000
  dist : |D| < 206/1000
  high : |z| < 55/100

def admissible (w : Wing) (s : Inp) :=
  Domain w s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2

theorem Domain.nhds (h : Domain w T η p k D z) :
    ∀ᶠ s in 𝓝 (input T η p k D z), admissible w s := by
  have cr (i : Index) : Continuous (fun s : Inp => ∑ j, |(orient s.1 w).1 i j|) := by
    cases w <;> simp only [orient,SmallStep.inverseTable] <;> fun_prop
  have rows : ∀ᶠ s in 𝓝 (input T η p k D z), rowSmall (orient s.1 w).1 := by
    unfold rowSmall
    rw [Filter.eventually_all]
    exact fun i => (cr i).continuousAt.eventually_lt continuousAt_const (h.rows i)
  have a : Continuous (fun s : Inp => s.2.1) := by fun_prop
  have b : Continuous (fun s : Inp => s.2.2.1) := by fun_prop
  have c : Continuous (fun s : Inp => |s.2.2.2.1|) := by fun_prop
  have d : Continuous (fun s : Inp => |s.2.2.2.2.1|) := by fun_prop
  have e : Continuous (fun s : Inp => |s.2.2.2.2.2|) := by fun_prop
  filter_upwards [rows, a.continuousAt.eventually (isOpen_Ioo.mem_nhds h.slow),
    b.continuousAt.eventually (isOpen_Ioo.mem_nhds h.param),
    c.continuousAt.eventually_lt continuousAt_const h.step,
    d.continuousAt.eventually_lt continuousAt_const h.dist,
    e.continuousAt.eventually_lt continuousAt_const h.high] with s r ha hb hc hd he
  exact ⟨r,ha,hb,hc,hd,he⟩

theorem Domain.shrink (h : Domain w T η p k D z) {τ : ℝ} (ht : τ ∈ Icc 0 k) :
    Domain w T η p τ D z :=
  { h with step := by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt ((le_abs_self k).trans_lt h.step) }

theorem slow_strict {y : ℝ} (hy : y ∈ yRange) : eta y ∈ Ioo 0 (1/500000) :=
  ⟨slow_pos (slow_mem hy),by unfold eta; linarith [show y ≤ 10201/10000 from hy.2]⟩

theorem domain_of_box (hn : nearby w T) (he : η ∈ Ioo 0 (1/500000)) (hp : p ∈ pBox)
    (hk : k ∈ Icc 0 (5/2)) (hd : D ∈ Icc 0 (2055/10000)) (hz : z ∈ Icc 0 (545/1000)) :
    Domain w T η p k D z :=
  ⟨hn.small,he,⟨by linarith [hp.1],by linarith [hp.2]⟩,
    by rw [abs_of_nonneg hk.1]; linarith [hk.2],
    by rw [abs_of_nonneg hd.1]; linarith [hd.2],
    by rw [abs_of_nonneg hz.1]; linarith [hz.2]⟩

end RK
end
end RKPilot.Physical.Finite
