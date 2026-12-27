module
public import RKPilot.Finite.TracePad

/-! Suppression of the unprescribed initial mismatch and a uniform cubic enclosure up to the section. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

namespace Higher
open RKPilot.Enclosure LeanCert.Core
variable {U η p z x : ℝ} {w : Wing}

variable {a b : ℝ} {f f' : ℝ → ℝ}

theorem squeeze (he : η ∈ slowBox) (hp : p ∈ pBox)
    (i : Icc a b ⊆ across) (ini : |deviation w η p a| ≤ f a)
    (pos : ∀ x ∈ Icc a b, 0 ≤ f x)
    (d : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (test : ∀ x ∈ Icc a b, |deviation w η p x| = f x →
      width * ((linear w η p x - 2*distU x/η)*f x + |residue w η p x|) <
        joined w η p x * f' x) :
    ∀ x ∈ Icc a b, |deviation w η p x| ≤ f x := by
  have u {s : ℝ} (e : |s| = 1) : ∀ x ∈ Icc a b, s*deviation w η p x ≤ f x := by
    have h : Solves a b (fun t _ => s*rate w η p t) (fun t => s*deviation w η p t) :=
      fun t ht => ((deviation_deriv w he hp (i ht)).mono i).const_mul s
    have l (t : ℝ) : s*t ≤ |t| := (le_abs_self _).trans_eq (by rw [abs_mul,e,one_mul])
    refine h.upper (g' := f') (fun t ht => (d _ ht).hasDerivWithinAt)
      ((l _).trans ini) ?_
    intro t ht hit
    have b' := Ico_subset_Icc_self ht
    have m := test t b' (by
      have r := congrArg (fun y : ℝ => |y|) hit
      simpa only [abs_mul,e,one_mul,abs_of_nonneg (pos t b')] using r)
    have k := last_height (join_high w he hp (i b'))
    unfold rate
    rw [← mul_assoc s,← mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ k]
    have v := mul_le_mul_of_nonneg_left (l (residue w η p t)) (by norm_num [width] : 0 ≤ width)
    rw [← hit] at m
    linarith only [v,m]
  intro t ht
  rw [abs_le]
  constructor
  · linarith only [u (s := -1) (by norm_num) t ht]
  linarith only [u (s := 1) (by norm_num) t ht]

abbrev inner : ℝ := -4/100
abbrev core := Icc inner 0
abbrev actionArc := Icc riseStart 0
theorem inner_lt : inner < 0 := by norm_num [inner]
theorem inner_in : beginRaw ≤ inner := by norm_num [beginRaw,inner]
theorem core_sub : core ⊆ lastArc := Icc_subset_Icc_left (by norm_num [inner,handoff])
theorem action_sub : actionArc ⊆ across := Icc_subset_Icc_left (by norm_num [riseStart,beginRaw])

def envelope (η x : ℝ) := 100*η^3 + Real.exp (-2000*(x-beginRaw))

theorem first_estimate (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (h : |p-centerP η| ≤ 10000*η^3) :
    ∀ x ∈ Icc beginRaw inner, |deviation w η p x| ≤ envelope η x := by
  have i : Icc beginRaw inner ⊆ across := Icc_subset_Icc_right inner_lt.le
  have n := pow_pos (slow_pos he) 3
  refine squeeze he hp i ((initial_error w he hp (left_mem_Icc.mpr
    (inner_in.trans inner_lt.le))).trans ?_)
    (f' := fun t => Real.exp (-2000*(t-beginRaw)) * (-2000))
    (fun t _ => add_nonneg (by positivity) (Real.exp_pos _).le) ?_ ?_
  · simp only [envelope,sub_self,mul_zero,Real.exp_zero]
    linarith only [n]
  · intro t _
    simpa only [mul_one] using! ((((hasDerivAt_id' t).sub_const beginRaw).const_mul
      (-2000)).exp.const_add (100*η^3))
  intro t ht _
  have b := error_estimate w he h (global_error w he (i ht)) (i ht)
  have l := (linear_mem w he hp (i ht)).2
  norm_num [box] at l
  have m : 15000 ≤ 2*distU t/η := by
    rw [le_div_iff₀ (slow_pos he)]
    unfold distU width
    have a := ht.2
    unfold inner at a
    linarith only [he.2,a]
  have u : 0 < envelope η t := add_pos (by positivity) (Real.exp_pos _)
  have v := mul_le_mul_of_nonneg_right (sub_le_sub l m) u.le
  have z := mul_le_mul_of_nonneg_right (join_high w he hp (i ht)).2 (Real.exp_pos (-2000*(t-beginRaw))).le
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add v b) (by norm_num [width])) ?_
  unfold envelope width
  rw [← mul_assoc (joined w η p t)]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonpos_right z (by norm_num : (-2000:ℝ) ≤ 0))
  have aux (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      19/50*((4-15000)*(100*a+b)+(4000+50000)*a) < 62/100*b*(-2000) := by
    linarith
  exact aux _ _ n (Real.exp_pos _)

theorem power_small (he : η ∈ slowBox) (hx : riseStart ≤ x) :
    Real.exp (-2000*(x-beginRaw)) ≤ η^3 := by
  have d : -2000*(x-beginRaw) ≤ -((60:ℕ)*Real.log 2) := by
    unfold beginRaw
    unfold riseStart at hx
    norm_num
    linarith only [hx,Real.log_two_lt_d9]
  have e := Real.exp_le_exp.mpr d
  rw [exp_pow 60] at e
  exact e.trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he.1 3))

theorem early (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (h : |p-centerP η| ≤ 10000*η^3) (hx : x ∈ Icc riseStart inner) :
    |deviation w η p x| ≤ 101*η^3 := by
  have v := first_estimate w he hp h x ⟨(by norm_num [beginRaw,riseStart] : beginRaw ≤ riseStart).trans hx.1,hx.2⟩
  unfold envelope at v
  linarith only [v,power_small he hx.1]

def lateBound (η x : ℝ) := (101 + 200000*(x-inner))*η^3

theorem late_size (he : η ∈ slowBox) (hx : x ∈ core) :
    0 ≤ lateBound η x ∧ lateBound η x ≤ 8200*η^3 := by
  unfold lateBound
  have i := pow_pos (slow_pos he) 3
  have k := sub_nonneg.mpr hx.1
  refine ⟨mul_nonneg (by positivity) i.le,mul_le_mul_of_nonneg_right ?_ i.le⟩
  unfold inner
  linarith [hx.2]

theorem near_fold (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (h : |p-centerP η| ≤ 10000*η^3) :
    ∀ x ∈ core, |deviation w η p x| ≤ lateBound η x := by
  have ep := slow_pos he
  have n := pow_pos ep 3
  have b : |deviation w η p inner| ≤ lateBound η inner := by
    simpa [lateBound] using early w he hp h (right_mem_Icc.mpr (by norm_num [riseStart,inner]))
  refine squeeze he hp (core_sub.trans last_sub) b
    (f' := fun _ => 200000*η^3) (fun _ hx => (late_size he hx).1) ?_ ?_
  · intro t _
    simpa only [mul_one] using! ((((hasDerivAt_id' t).sub_const inner).const_mul
      200000).const_add 101).mul_const (η^3)
  intro t ht e
  have hx := core_sub ht
  have l := (linear_mem w he hp (last_sub hx)).2
  have k := local_error w he hx
  have d := (last_distance hx).1
  norm_num [box,IntervalRat.mem_def] at k l d
  have m := error_estimate w he h (abs_le.mpr k) (last_sub hx)
  have g := late_size he ht
  have j : linear w η p t - 2*distU t/η ≤ 4 :=
    (sub_le_self _ (div_nonneg (by linarith only [d]) ep.le)).trans l
  have a := mul_le_mul j g.2 g.1 (by norm_num)
  have z₀ := (global_terms w he (last_sub hx)).1.1
  norm_num [box] at z₀
  have y : 1/10 ≤ joined w η p t := by
    have r := abs_le.mp (e.le.trans g.2)
    unfold deviation approx at r
    linarith only [r.1,z₀,pow_le_pow_left₀ ep.le he.2 3]
  unfold width
  linarith only [a,m,n,mul_le_mul_of_nonneg_right y n.le]

theorem enclosed (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (h : |p-centerP η| ≤ 10000*η^3) (hx : x ∈ actionArc) :
    |deviation w η p x| ≤ 8200*η^3 := by
  rcases le_total x inner with a|a
  · exact (early w he hp h ⟨hx.1,a⟩).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (pow_pos (slow_pos he) 3).le)
  exact (near_fold w he hp h _ ⟨a,hx.2⟩).trans (late_size he ⟨a,hx.2⟩).2

end Higher

end Trace

end
end RKPilot.Physical.Finite
