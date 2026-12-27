module
public import RKPilot.Finite.CirclePath

/-! A scalar finite-time damping estimate, with no division by the initial separation or the step length. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

variable {η p q k t M A : ℝ} {w : Wing} {X Y : Plane} {γ σ : ℝ → Plane}

theorem damped {f g d : ℝ → ℝ} (hk : k ∈ stepRange)
    (hf : ∀ t ∈ Icc 0 k, HasDerivWithinAt f (g t) (Icc 0 k) t)
    (hd : ∀ t ∈ Icc 0 k, 29/1000 ≤ d t) (ha : 0 ≤ A)
    (u : ∀ t ∈ Icc 0 k, |g t + d t * f t| ≤ A) (ht : t ∈ Icc 0 k) :
    |f t| ≤ (1-26/1000*t)*|f 0| + t*A := by
  have bound (s : ℝ) (hs : |s| = 1) :
      s*f t ≤ (1-26/1000*t)*|f 0| + t*A := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let line := fun y => (1-26/1000*y)*|f 0| + y*A + ε
    have dl (y : ℝ) (_ : y ∈ Icc 0 k) :
        HasDerivWithinAt line (A-26/1000*|f 0|) (Icc 0 k) y := by
      have a := ((hasDerivAt_const y (1:ℝ)).sub ((hasDerivAt_id' y).const_mul
        (26/1000))).mul_const |f 0|
      convert ((a.add ((hasDerivAt_id' y).mul_const A)).add_const ε).hasDerivWithinAt using 1
      ring
    have sol : Solves 0 k (fun y _ => s*g y) (fun y => s*f y) :=
      fun _ hy => (hf _ hy).const_mul _
    have init : s*f 0 ≤ line 0 := by
      have a := le_abs_self (s*f 0)
      rw [abs_mul,hs,one_mul] at a
      unfold line; linarith
    refine sol.upper (g' := fun _ => A-26/1000*|f 0|) dl init ?_ t ht
    intro y hy hy'
    have hyc := Ico_subset_Icc_self hy
    have hy2 : 93/100 ≤ 1-26/1000*y := by linarith [hk.2,hy.2]
    have hL : 93/100 * |f 0| < s*f y := by
      rw [hy']
      unfold line
      linarith only [mul_le_mul_of_nonneg_right hy2 (abs_nonneg (f 0)),mul_nonneg hy.1 ha,hε]
    have hD : 26/1000 * |f 0| < d y * (s*f y) := by
      have d₀ := hd y hyc
      have a := mul_lt_mul_of_pos_left hL (show 0 < d y by linarith)
      linarith only [a,mul_le_mul_of_nonneg_right d₀ (abs_nonneg (f 0)),abs_nonneg (f 0)]
    have b : s*(g y + d y*f y) ≤ A := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,hs,one_mul]
      exact u y hyc
    linarith only [b,hD]
  rw [abs_le]
  constructor <;> linarith only [bound 1 (by norm_num),bound (-1) (by norm_num)]

theorem along_vertical (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (hk : k ∈ stepRange) (a : Journey w η p k X γ) (b : Journey w η q k Y σ)
    (hM : ∀ t ∈ Icc 0 k, |(γ t).1 - (σ t).1| ≤ M) (hA : 0 ≤ A)
    (hc : ∀ t ∈ Icc 0 k, |vertical w η p (γ t).1 (σ t).2 -
      vertical w η p (σ t).1 (σ t).2| ≤ A*|(γ t).1-(σ t).1|) (ht : t ∈ Icc 0 k) :
    |(γ t).2-(σ t).2| ≤ (1-26/1000*t)*|X.2-Y.2| + t*(A*M+3/10*(η*|p-q|)) := by
  let f := fun u => (γ u).2 - (σ u).2
  let g := fun u => vertical w η p (γ u).1 (γ u).2 - vertical w η q (σ u).1 (σ u).2
  let d := fun u => damping w η p (γ u).1
  have d0 (u) (hu : u ∈ Icc 0 k) : HasDerivWithinAt f (g u) (Icc 0 k) u :=
    (flight_z a.law hu).sub (flight_z b.law hu)
  have force (u) (hu : u ∈ Icc 0 k) : |g u+d u*f u| ≤ A*M+3/10*(η*|p-q|) := by
    have eq : g u+d u*f u =
        vertical w η p (γ u).1 (σ u).2 - vertical w η p (σ u).1 (σ u).2 +
        (vertical w η p (σ u).1 (σ u).2 - vertical w η q (σ u).1 (σ u).2) := by
      unfold g d f vertical; ring
    rw [eq,vertical_secant w η q p]
    refine (abs_add_le ..).trans (add_le_add ((hc u hu).trans
      (mul_le_mul_of_nonneg_left (hM u hu) hA)) ?_)
    rw [abs_mul,abs_mul,abs_of_pos (slow_pos he),mul_comm η,mul_assoc]
    exact mul_le_mul_of_nonneg_right (forcing_bound w he (σ u).1 (tube_band (b.stays u hu)))
      (mul_nonneg (slow_pos he).le (abs_nonneg _))
  have m := (abs_nonneg _).trans (hM _ ht)
  have pos := slow_pos he
  have h := damped hk d0 (d := d) (fun _ _ => (damp_bound w he hp _).1) (by positivity) force ht
  simpa only [f,a.start,b.start] using h

end Circle

end
end RKPilot.Physical.Finite
