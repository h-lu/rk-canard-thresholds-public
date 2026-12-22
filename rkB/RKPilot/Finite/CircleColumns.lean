module
public import RKPilot.Finite.CircleBarrier

/-! Secants of the full time map on the strip and its common plateau. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

def inc (X Z : Plane) := Z.1-X.1

structure Estimate (k H V x z c u v : ℝ) : Prop where
  horiz : |u| ≤ k * (H*|x| + 42/10^7*|z| + 6/10^6*c)
  vert : |v| ≤ (1-25/1000*k)*|z| + k*(V*|x| + 31/100*c)

def Measure (k H V c : ℝ) (X Y Z W : Plane) :=
  Estimate k H V (X.1-Y.1) (X.2-Y.2) c (inc X Z-inc Y W) (Z.2-W.2)

variable {w : Wing} {η p q k A t : ℝ} {X Y : Plane} {γ σ : ℝ → Plane}

theorem along_both (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (hk : k ∈ stepRange) (a : Journey w η p k X γ) (b : Journey w η q k Y σ)
    (hA : A ∈ Icc 0 19)
    (hc : ∀ t ∈ Icc 0 k, |vertical w η p (γ t).1 (σ t).2 -
      vertical w η p (σ t).1 (σ t).2| ≤ A*|(γ t).1-(σ t).1|) :
    Measure k (5/10000) (A+1) (η*|p-q|) X Y (γ k) (σ k) := by
  let h := fun t => (γ t).1 - (σ t).1
  have cg := HasDerivWithinAt.continuousOn a.law.2
  have cs := HasDerivWithinAt.continuousOn b.law.2
  have ch : ContinuousOn h (Icc 0 k) := cg.fst.sub cs.fst
  obtain ⟨v,hv,mx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hk.1.le) ch.abs
  let M := |h v|
  have hM : ∀ t ∈ Icc 0 k, |(γ t).1 - (σ t).1| ≤ M := fun _ ht => mx ht
  let U := |X.1-Y.1|
  let B := |X.2-Y.2|
  let C := η*|p-q|
  have u0 : 0 ≤ U := abs_nonneg _
  have b0 : 0 ≤ B := abs_nonneg _
  have c0 : 0 ≤ C := mul_nonneg (slow_pos he).le (abs_nonneg _)
  have m0 : 0 ≤ M := abs_nonneg _
  let L := 1/500000 * (90*M + 203/100*(B + (5/2)*(19*M+3/10*C)))
  have l0 : 0 ≤ L := by unfold L; positivity
  have vert (t) (ht : t ∈ Icc 0 k) :
      |(γ t).2-(σ t).2| ≤ (1-26/1000*t)*B + t*(A*M+3/10*C) :=
    along_vertical w he hp hk a b hM hA.1 hc ht
  have z (t) (ht : t ∈ Icc 0 k) :
      |(γ t).2-(σ t).2| ≤ B + (5/2)*(19*M+3/10*C) := by
    refine (vert t ht).trans (add_le_add (mul_le_of_le_one_left b0 (by linarith [ht.1])) ?_)
    exact mul_le_mul (ht.2.trans hk.2)
      (add_le_add_left (mul_le_mul_of_nonneg_right hA.2 m0) _)
      (add_nonneg (mul_nonneg hA.1 m0) (by positivity)) (by norm_num)
  have hor (t) (ht : t ∈ Icc 0 k) : |h t-h 0| ≤ L*t := by
    refine displacement_bound (v := fun u => η*base w (γ u).1 (γ u).2 -
        η*base w (σ u).1 (σ u).2)
      (fun u hu => (flight_x a.law hu).sub (flight_x b.law hu)) ?_ ht
    intro r hr
    rw [← mul_sub,abs_mul,abs_of_pos (slow_pos he)]
    refine mul_le_mul he.2 ((base_diff w _ _ _ (b.stays r hr)).trans ?_) (abs_nonneg _) (by norm_num)
    exact add_le_add (mul_le_mul_of_nonneg_left (hM r hr) (by norm_num))
      (mul_le_mul_of_nonneg_left (z r hr) (by norm_num))
  have mm : M ≤ U+L*(5/2) := by
    have eq : |h 0| = U := by simp only [h,U,a.start,b.start]
    have q := abs_sub_abs_le_abs_sub (h v) (h 0)
    rw [eq] at q
    exact le_add_of_sub_left_le (q.trans ((hor v hv).trans
      (mul_le_mul_of_nonneg_left (hv.2.trans hk.2) l0)))
  have l : L ≤ 5/10000*U + 42/10^7*B + 6/10^6*C := by
    unfold L at mm ⊢
    linarith only [u0,b0,c0,mm]
  have v' : A*M+3/10*C ≤ (A+1)*U + 31/100*C + 1/1000*B := by
    have a₁ := mul_le_mul_of_nonneg_left mm hA.1
    have a₂ := mul_le_mul_of_nonneg_right hA.2 (mul_nonneg l0 (by norm_num : (0:ℝ) ≤ 5/2))
    linarith only [u0,b0,c0,a₁,a₂,l]
  have last := right_mem_Icc.mpr hk.1.le
  constructor
  · rw [show inc X (γ k) - inc Y (σ k) = h k - h 0 by
      unfold inc h; rw [a.start,b.start]; ring]
    exact (hor k last).trans ((mul_le_mul_of_nonneg_right l hk.1.le).trans_eq (mul_comm _ k))
  · change _ ≤ (1-25/1000*k)*B + k*((A+1)*U+31/100*C)
    linarith only [vert k last,mul_le_mul_of_nonneg_left v' hk.1.le]

theorem arrive_diff (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hq : q ∈ pBox)
    (hk : k ∈ stepRange) (hx : X.2 ∈ tube) (hy : Y.2 ∈ tube) :
    Measure k (5/10000) 20 (η*|p-q|) X Y (arrive w η p k X) (arrive w η q k Y) := by
  have h := along_both w he hp hk (journey w he hp hk hx) (journey w he hq hk hy)
    (show (19:ℝ) ∈ Icc 0 19 by constructor <;> norm_num)
    (fun _ ht => vertical_diff w he hp _ _ ((journey w he hq hk hy).stays _ ht))
  norm_num at h ⊢; exact h

theorem arrive_on (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (hq : q ∈ pBox)
    (hk : k ∈ stepRange) (hx : X.2 ∈ tube) (hy : Y.2 ∈ tube)
    (ax : X.1 ∈ window) (ay : Y.1 ∈ window) :
    Measure k (5/10000) 2 (η*|p-q|) X Y (arrive w η p k X) (arrive w η q k Y) := by
  have a := journey w he hp hk hx
  have b := journey w he hq hk hy
  have h := along_both w he hp hk a b (show (1:ℝ) ∈ Icc 0 19 by constructor <;> norm_num)
    (fun _ ht => by
      rw [one_mul]
      exact vertical_diff_on w he hp (a.on_plateau he hk ax ht) (b.on_plateau he hk ay ht)
        (b.stays _ ht))
  norm_num at h ⊢; exact h

end Circle

end
end RKPilot.Physical.Finite
