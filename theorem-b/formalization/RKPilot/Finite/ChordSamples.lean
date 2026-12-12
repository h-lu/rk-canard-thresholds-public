module
public import RKPilot.Finite.TraceDenominator

/-! Centered samples and second differences. All three values are evaluated in the original real field. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Chord

/-- Bounds for the samples at the ends and centre of a parameter segment of half-length r. -/
structure Samples (r a b c l m u : ℝ) : Prop where
  left : |l| ≤ a
  mid : |m| ≤ a
  right : |u| ≤ a
  lo : |l-m| ≤ b*r
  hi : |u-m| ≤ b*r
  diff : |l+u-2*m| ≤ c*r^2

namespace Samples
variable {r a b c l m u A B C L M U : ℝ}

theorem product {x y X Y : ℝ} (h : |x| ≤ X) (g : |y| ≤ Y) : |x*y| ≤ X*Y :=
  (abs_mul x y).le.trans (mul_le_mul h g (abs_nonneg _) ((abs_nonneg _).trans h))

theorem sum {x y X Y : ℝ} (h : |x| ≤ X) (g : |y| ≤ Y) : |x+y| ≤ X+Y :=
  (abs_add_le ..).trans (add_le_add h g)

theorem basic (r : ℝ) (h : |l| ≤ a) : Samples r a 0 0 l l l := by
  refine ⟨h,h,h,by simp,by simp,?_⟩
  rw [← two_mul,sub_self,abs_zero,zero_mul]

theorem line (hl : |l| ≤ a) (hu : |u| ≤ a) (hm : l+u = 2*m)
    (d : |u-l| ≤ 2*(b*r)) : Samples r a b 0 l m u := by
  have h := sum hl hu
  rw [hm,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  rw [abs_le] at d
  refine ⟨hl,by linarith only [h],hu,?_,?_,by simp [hm]⟩ <;>
    rw [abs_le] <;> constructor <;> linarith only [hm,d.1,d.2]

theorem add (f : Samples r a b c l m u) (g : Samples r A B C L M U) :
    Samples r (a+A) (b+B) (c+C) (l+L) (m+M) (u+U) := by
  refine ⟨sum f.left g.left,sum f.mid g.mid,sum f.right g.right,?_,?_,?_⟩
  · convert sum f.lo g.lo using 1 <;> first | ring1 | (congr 1; ring)
  · convert sum f.hi g.hi using 1 <;> first | ring1 | (congr 1; ring)
  · convert sum f.diff g.diff using 1 <;> first | ring1 | (congr 1; ring)

theorem neg (f : Samples r a b c l m u) : Samples r a b c (-l) (-m) (-u) := by
  refine ⟨by rw [abs_neg]; exact f.left,by rw [abs_neg]; exact f.mid,
    by rw [abs_neg]; exact f.right,?_,?_,?_⟩
  · rw [neg_sub_neg,abs_sub_comm]; exact f.lo
  · rw [neg_sub_neg,abs_sub_comm]; exact f.hi
  · rw [show -l + -u - 2 * -m = -(l+u-2*m) by ring,abs_neg]; exact f.diff

theorem sub (f : Samples r a b c l m u) (g : Samples r A B C L M U) :
    Samples r (a+A) (b+B) (c+C) (l-L) (m-M) (u-U) := f.add g.neg

theorem mul (f : Samples r a b c l m u) (g : Samples r A B C L M U) :
    Samples r (a*A) (b*A+a*B) (c*A+a*C+2*b*B) (l*L) (m*M) (u*U) := by
  refine ⟨product f.left g.left,product f.mid g.mid,product f.right g.right,?_,?_,?_⟩
  · convert sum (product f.lo g.left) (product f.mid g.lo) using 1 <;> first | ring1 | (congr 1; ring)
  · convert sum (product f.hi g.right) (product f.mid g.hi) using 1 <;> first | ring1 | (congr 1; ring)
  · convert sum (sum (product f.diff g.mid) (product f.mid g.diff))
      (sum (product f.lo g.lo) (product f.hi g.hi)) using 1 <;> first | ring1 | (congr 1; ring)

theorem relax (f : Samples r a b c l m u) (hr : 0 ≤ r) (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) :
    Samples r A B C l m u :=
  ⟨f.left.trans ha,f.mid.trans ha,f.right.trans ha,
    f.lo.trans (mul_le_mul_of_nonneg_right hb hr), f.hi.trans (mul_le_mul_of_nonneg_right hb hr),
    f.diff.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))⟩

theorem reciprocal (f : Samples r a b c l m u) (hl : 1/A ≤ l) (hm : 1/A ≤ m)
    (hu : 1/A ≤ u) (ha : 0 < A) :
    Samples r A (b*A*A) (c*A*A+2*b*b*A*A*A) l⁻¹ m⁻¹ u⁻¹ := by
  have bound (x : ℝ) (h : 1/A ≤ x) : 0 < x ∧ |x⁻¹| ≤ A := by
    have i := lt_of_lt_of_le (one_div_pos.mpr ha) h
    rw [abs_of_pos (inv_pos.mpr i),inv_le_comm₀ i ha]
    exact ⟨i,by rwa [← one_div]⟩
  obtain ⟨i,h⟩ := bound _ hl
  obtain ⟨j,g⟩ := bound _ hm
  obtain ⟨k,e⟩ := bound _ hu
  have slope (x : ℝ) (p : 0 < x) (q : |x⁻¹| ≤ A) (d : |x-m| ≤ b*r) :
      |x⁻¹-m⁻¹| ≤ b*A*A*r := by
    rw [abs_sub_comm]
    convert product (product d q) g using 1
    · congr 1
      field_simp
    · ring
  have lo := slope _ i h f.lo
  have hi := slope _ k e f.hi
  refine ⟨h,g,e,lo,hi,?_⟩
  rw [← abs_neg]
  have H := product (sum (product f.diff g) (sum (product f.lo lo) (product f.hi hi))) g
  convert H using 1
  · congr 1
    field_simp
    ring
  · ring

end Samples

end Chord


end
end RKPilot.Physical.Finite
