module
public import RKPilot.Finite.FlowInlet
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The unwrapped physical switches, using the flat transition estimate from the benchmark for all real phases. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

abbrev patch := Icc (-101/100:ℝ) (101/100)
abbrev window := Icc (-54/100:ℝ) (-95/1000)
abbrev plateau := Icc (-57/100:ℝ) (-8/100)
abbrev tube := Icc (5/100:ℝ) (545/1000)

theorem tube_band : tube ⊆ band := Icc_subset_Icc (by norm_num) (by norm_num)
theorem inside_tube : inside ⊆ tube := Icc_subset_Icc (by norm_num) (by norm_num)

theorem strip_tube {η p v : ℝ} (he : η ∈ slowBox) (hp : p ∈ pBox)
    (hv : v ∈ Icc (4/100) (40/100)) : chartAttack η p*v ∈ tube := by
  have ha := a_mem he hp
  exact ⟨le_trans (by norm_num) (mul_le_mul ha.1 hv.1 (by norm_num) (a_pos he hp).le),
    le_trans (mul_le_mul ha.2 hv.2 (by linarith [hv.1]) (by norm_num)) (by norm_num)⟩
private theorem exp_pair (h : ℝ) : 2+h^2 ≤ Real.exp h+Real.exp (-h) := by
  let t := h/2
  have hs : |t| ≤ |Real.sinh t| := by
    rcases le_total 0 t with hp | hn
    · rw [abs_of_nonneg hp,abs_of_nonneg ((Real.self_le_sinh_iff.mpr hp).trans' hp)]
      exact Real.self_le_sinh_iff.mpr hp
    · rw [abs_of_nonpos hn,abs_of_nonpos ((Real.sinh_le_self_iff.mpr hn).trans hn)]
      exact neg_le_neg (Real.sinh_le_self_iff.mpr hn)
  have sq : t^2 ≤ (Real.sinh t)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hs 2
  have c := Real.cosh_sq t
  have d := Real.cosh_two_mul t
  rw [show 2*t=h by dsimp [t]; ring] at d
  rw [Real.cosh_eq] at d
  dsimp [t] at sq c d
  linarith

private theorem opening_at_ends {x : ℝ} (off : x ≤ 0 ∨ 1 ≤ x) : deriv opening x = 0 := by
  rw [opening_eq]
  rcases off with lo | hi
  · apply IsLocalMin.deriv_eq_zero
    exact Filter.Eventually.of_forall (fun y => (Real.smoothTransition.zero_of_nonpos lo) ▸ Real.smoothTransition.nonneg y)
  · apply IsLocalMax.deriv_eq_zero
    exact Filter.Eventually.of_forall (fun y => (Real.smoothTransition.one_of_one_le hi) ▸ Real.smoothTransition.le_one y)

/-- At every real argument the unscaled smooth step has slope between zero and two. -/
theorem opening_slope (x : ℝ) : deriv opening x ∈ Icc 0 2 := by
  by_cases out : x ≤ 0 ∨ 1 ≤ x
  · rw [opening_at_ends out]; norm_num
  have xp : 0 < x := lt_of_not_ge (fun h => out (Or.inl h))
  have yp : 0 < 1-x := sub_pos.mpr (lt_of_not_ge (fun h => out (Or.inr h)))
  let H := fun s : ℝ => 1/s-1/(1-s)
  let B := fun s : ℝ => 1/(1+Real.exp (H s))
  have germ : opening =ᶠ[𝓝 x] B := by
    filter_upwards [lt_mem_nhds xp,gt_mem_nhds (show x < 1 by linarith)] with s pos small
    have nonzero := (Real.exp_pos (-1/s)).ne'
    have denom := add_pos (Real.exp_pos (-1/s)) (Real.exp_pos (-1/(1-s)))
    unfold B H opening
    simp only [ite_eq_right (not_le.mpr pos),ite_eq_right (not_le.mpr small)]
    rw [show 1/s-1/(1-s) = -1/(1-s)-(-1/s) by ring,Real.exp_sub]
    field_simp
  have dH := ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) xp.ne').sub
    ((hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)) yp.ne')
  have epos := Real.exp_pos (H x)
  have dB := (hasDerivAt_const x (1:ℝ)).div (dH.exp.const_add 1) (ne_of_gt (add_pos zero_lt_one epos))
  change HasDerivAt B _ x at dB
  let n := 1/x^2+1/(1-x)^2
  have eq : deriv opening x = n/(Real.exp (H x)+2+Real.exp (-H x)) := by
    rw [germ.deriv_eq]
    change deriv B x = _
    rw [dB.deriv]
    rw [Real.exp_neg]
    change (0*(1+Real.exp (H x))-1*(Real.exp (H x)*
      ((0*x-1*1)/x^2-(0*(1-x)-1*(0-1))/(1-x)^2)))/(1+Real.exp (H x))^2 =
      (1/x^2+1/(1-x)^2)/(Real.exp (H x)+2+(Real.exp (H x))⁻¹)
    generalize hE : Real.exp (H x) = E at epos ⊢
    field_simp
    ring
  have h := exp_pair (H x)
  have split : n = (H x)^2+2/(x*(1-x)) := by dsimp only [n,H]; field_simp; ring
  have dpos : 0 < x*(1-x) := mul_pos xp yp
  have quad : 0 ≤ 1-4*(x*(1-x)) := by nlinarith [sq_nonneg (2*x-1)]
  have small : 2/(x*(1-x)) ≤ 8+(H x)^2 := by
    apply (le_of_sub_nonneg ?_)
    have alg : (8+(H x)^2-2/(x*(1-x)))*(x*(1-x))^2 = (1-4*(x*(1-x)))*(1-2*(x*(1-x))) := by
      dsimp only [H]; field_simp; ring
    have pos' : 0 ≤ (1-4*(x*(1-x)))*(1-2*(x*(1-x))) := mul_nonneg quad (by linarith)
    exact nonneg_of_mul_nonneg_left (alg ▸ pos') (sq_pos_of_pos dpos)
  rw [eq]
  have denom : 0 < Real.exp (H x)+2+Real.exp (-H x) := by positivity
  constructor
  · dsimp [n]; positivity
  · apply (div_le_iff₀ denom).mpr
    linarith

private theorem opening_deriv (x : ℝ) : HasDerivAt opening (deriv opening x) x := by
  rw [opening_eq]
  exact (Real.smoothTransition.contDiff (n:=1)).differentiable (by decide) x |>.hasDerivAt

def envelope (a b c d x : ℝ) := opening ((x-a)/(b-a))*opening ((d-x)/(d-c))

private theorem scaled_cutoff {a b c d x : ℝ} (ab : a < b) (bc : b ≤ c) (cd : c < d) :
    DifferentiableAt ℝ (envelope a b c d) x ∧ |deriv (envelope a b c d) x| ≤ max (2/(b-a)) (2/(d-c)) := by
  let s := (x-a)/(b-a)
  let t := (d-x)/(d-c)
  have d₁ := (opening_deriv s).comp x (((hasDerivAt_id' x).sub_const a).div_const (b-a))
  have d₂ := (opening_deriv t).comp x (((hasDerivAt_const x d).sub (hasDerivAt_id' x)).div_const (d-c))
  have cut : HasDerivAt (envelope a b c d) (
      deriv opening s*(1/(b-a))*opening t+opening s*(deriv opening t*(-1/(d-c)))) x := by
    have both := d₁.mul d₂
    change HasDerivAt (fun y => opening ((y-a)/(b-a))*opening ((d-y)/(d-c))) _ x at both
    apply both.congr_deriv
    dsimp [s,t]; ring
  refine ⟨cut.differentiableAt,?_⟩
  have dcut := cut.deriv
  have ds := opening_slope s
  have dt := opening_slope t
  by_cases left : x ≤ c
  · have one : 1 ≤ t := (le_div_iff₀ (sub_pos.mpr cd)).mpr (by linarith)
    have o : opening t = 1 := by rw [opening_eq]; exact Real.smoothTransition.one_of_one_le one
    rw [dcut,opening_at_ends (Or.inr one),o]
    simp only [zero_mul,mul_zero,add_zero,mul_one,abs_mul,abs_of_nonneg ds.1,abs_of_nonneg (by positivity : 0 ≤ 1/(b-a))]
    exact (by rw [mul_one_div]; exact div_le_div_of_nonneg_right ds.2 (sub_nonneg.mpr ab.le) : _ ≤ 2/(b-a)).trans (le_max_left ..)
  · have one : 1 ≤ s := (le_div_iff₀ (sub_pos.mpr ab)).mpr (by linarith)
    have o : opening s = 1 := by rw [opening_eq]; exact Real.smoothTransition.one_of_one_le one
    rw [dcut,opening_at_ends (Or.inr one),o]
    simp only [zero_mul,zero_add,one_mul,abs_mul,abs_of_nonneg dt.1,neg_div,abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ 1/(d-c))]
    exact (by rw [mul_one_div]; exact div_le_div_of_nonneg_right dt.2 (sub_nonneg.mpr cd.le) : _ ≤ 2/(d-c)).trans (le_max_right ..)


private theorem envelope_diff {a b c d : ℝ} (ab : a < b) (bc : b ≤ c) (cd : c < d) (x y : ℝ) :
    |envelope a b c d x - envelope a b c d y| ≤ max (2/(b-a)) (2/(d-c)) * |x-y| := by
  have e := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := envelope a b c d) (fun _ _ => (scaled_cutoff ab bc cd).1)
    (fun _ _ => (scaled_cutoff ab bc cd).2) (mem_univ y) (mem_univ x)
  exact e

def gate := envelope (-54/100) (-51/100) (-11/100) (-95/1000)

theorem gate_eq (x : ℝ) : ψ x = gate (phase x) := rfl

theorem weight_diff (x y : ℝ) : |weight x - weight y| ≤ 100 * |x-y| := by
  have a := envelope_diff (show (-63/100:ℝ) < -57/100 by norm_num)
    (show (-57/100:ℝ) ≤ -8/100 by norm_num) (show (-8/100:ℝ) < -6/100 by norm_num) x y
  norm_num [envelope,opening_eq,weight] at a ⊢
  exact a

theorem gate_diff (x y : ℝ) : |gate x - gate y| ≤ 400/3 * |x-y| := by
  have a := envelope_diff (show (-54/100:ℝ) < -51/100 by norm_num)
    (show (-51/100:ℝ) ≤ -11/100 by norm_num) (show (-11/100:ℝ) < -95/1000 by norm_num) x y
  norm_num [gate] at a ⊢
  exact a

variable {x y : ℝ}
theorem gate_left (hx : x ≤ -11/100) (hy : y ≤ -11/100) :
    |gate x - gate y| ≤ 200/3 * |x-y| := by
  have eq (s : ℝ) (hs : s ≤ -11/100) :
      gate s = envelope (-54/100) (-51/100) 0 1 s := by
    unfold gate envelope
    rw [opening_eq,Real.smoothTransition.one_of_one_le (show (1:ℝ) ≤
      (-95/1000-s)/(-95/1000 - -11/100) by rw [le_div_iff₀ (by norm_num)]; linarith),
      Real.smoothTransition.one_of_one_le (show (1:ℝ) ≤ (1-s)/(1-0) by linarith)]
  rw [eq x hx,eq y hy]
  have a := envelope_diff (show (-54/100:ℝ) < -51/100 by norm_num)
    (show (-51/100:ℝ) ≤ 0 by norm_num) zero_lt_one x y
  norm_num at a ⊢; exact a

theorem gate_mem (x : ℝ) : gate x ∈ Icc 0 1 := by
  rw [gate,envelope,opening_eq]
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)⟩

theorem gate_off (h : x ≤ -54/100 ∨ -95/1000 ≤ x) : gate x = 0 := by
  rw [gate,envelope,opening_eq]
  rcases h with h|h
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h) (by norm_num)),zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h) (by norm_num)),mul_zero]

theorem gate_window (h : gate x ≠ 0) : x ∈ window := by
  constructor <;> by_contra! bad
  · exact h (gate_off (.inl bad.le))
  · exact h (gate_off (.inr bad.le))

theorem gate_one (h : overlap x) : gate x = 1 := by
  rw [gate,envelope,opening_eq,Real.smoothTransition.one_of_one_le (show (1:ℝ) ≤
    (x- -54/100)/(-51/100 - -54/100) by rw [le_div_iff₀ (by norm_num)]; linarith [h.1]),
    Real.smoothTransition.one_of_one_le (show (1:ℝ) ≤
      (-95/1000-x)/(-95/1000 - -11/100) by rw [le_div_iff₀ (by norm_num)]; linarith [h.2]),mul_one]

theorem on_plateau (h : x ∈ plateau) : weight x = 1 := by
  rw [weight,Real.smoothTransition.one_of_one_le (show (1:ℝ) ≤
    (x- -63/100)/(6/100) by linarith [h.1]),
    Real.smoothTransition.one_of_one_le (show (1:ℝ) ≤
      (-6/100-x)/(2/100) by linarith [h.2]),mul_one]

theorem plateau_ramp : plateau ⊆ ramp := Icc_subset_Icc (by norm_num) (by norm_num)
theorem window_plateau : window ⊆ plateau := Icc_subset_Icc (by norm_num) (by norm_num)
theorem window_phase (h : x ∈ window) : phase x = x :=
  phase_on ⟨by linarith [h.1],by linarith [h.2]⟩

end Circle

end
end RKPilot.Physical.Finite
