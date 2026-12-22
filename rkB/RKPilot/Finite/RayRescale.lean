module
public import RKPilot.Finite.RayMirror

/-! Homogeneous extension of the two test derivatives to every weighted direction, including the zero vector. -/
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

open Motion Scan
open scoped Matrix.Norms.Elementwise
namespace Ray

open Motion.Road
variable {x v : Point} {t : ℝ} {w : Wing} {j : Plane} {b a c d f : ℝ} {r : ℂ}

theorem rescale {F G : ℝ → ℝ} {m : ℝ} (s : ContDiffAt ℝ 2 G 0)
    (k : ∀ r, F r = G (r*m)) :
    deriv F 0 = m*deriv G 0 ∧ deriv (deriv F) 0 = m^2*deriv (deriv G) 0 := by
  have i := (line_jet 0 m).push s
  have u := i.congr (γ := F) (Eventually.of_forall fun r => by simp only [k,zero_add])
  have h : Jet (fun r : ℝ => r) 0 1 0 := by simpa using line_jet 0 1
  have w := h.push s
  have l : lin G 0 m = m * lin G 0 1 := by
    unfold lin
    conv_lhs => rw [show m = m • (1:ℝ) by simp,map_smul,smul_eq_mul]
  have j : quad G 0 m = m^2*quad G 0 1 := by
    unfold quad
    conv_lhs => rw [show m = m • (1:ℝ) by simp]
    rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul]; ring
  have g : lin G 0 0 = 0 := map_zero _
  rw [u.first.deriv,u.second.deriv,w.first.deriv,w.second.deriv,g,add_zero,add_zero,l,j]
  exact ⟨rfl,rfl⟩

theorem test_rescale (F : Motion.Rule) (Z : Motion.Surface) (b d f : ℝ) (j : Plane) (m : ℝ)
    (h : ContDiffAt ℝ 2 (test F Z b j d f) 0) :
    deriv (test F Z b (m • j) d (m*f)) 0 = m*deriv (test F Z b j d f) 0 ∧
    deriv (deriv (test F Z b (m • j) d (m*f))) 0 =
      m^2*deriv (deriv (test F Z b j d f)) 0 := by
  apply rescale h
  intro r
  simp only [test,Function.comp_apply,shifted,smul_smul,mul_assoc]

theorem tangent {r : Road w} {Z : Motion.Surface} {ε : ℝ}
    (h : ∀ b ∈ Carry.central, ∀ d, Near r Z b d → ∀ j, size Motion.scale j ≤ 1 →
      ContDiffAt ℝ 2 (test r.raw Z b j d 0) 0 ∧
      |deriv (test r.raw Z b j d 0) 0| ≤ 1/10^5*r.start.k*r.weight b*ε) :
    r.Tangent Z ε := by
  intro b hb d hd u
  obtain ⟨j,hj,e⟩ := size_line (by norm_num [Motion.scale] : 0 < Motion.scale) u
  obtain ⟨c,m⟩ := h b hb d hd j hj
  have i := (test_rescale r.raw Z b d 0 j (size Motion.scale u) c).1
  rw [mul_zero,← e] at i
  rw [i,abs_mul,abs_of_nonneg (size_ge ..),mul_comm]
  exact mul_le_mul_of_nonneg_right m (size_ge ..)

theorem curvature {r : Road w} {Z : Motion.Surface}
    (h : ∀ b ∈ Carry.central, ∀ d, Near r Z b d → ∀ j, size Motion.scale j ≤ 1 →
      ∀ f, |f| ≤ r.weight b*coarseTol → |f| ≤ 20000 →
        ContDiffAt ℝ 2 (test r.raw Z b j d f) 0 ∧
        |deriv (deriv (test r.raw Z b j d f)) 0| ≤ 1/10^90*r.start.k*r.weight b) :
    r.Curvature Z := by
  intro b hb d hd u p hp hq
  obtain ⟨j,hj,e⟩ := size_line (by norm_num [Motion.scale] : 0 < Motion.scale) u
  let m := size Motion.scale u
  obtain ⟨f,ef,k,l⟩ : ∃ f, p = m*f ∧ |f| ≤ r.weight b*coarseTol ∧ |f| ≤ 20000 := by
    rcases (size_ge Motion.scale u).eq_or_lt with g|g
    · have n : p = 0 := abs_nonpos_iff.mp (by rw [← g,mul_zero] at hq; exact hq)
      refine ⟨0,by rw [mul_zero,n],?_,by norm_num⟩
      rw [abs_zero]
      exact mul_nonneg (Real.exp_pos _).le (by norm_num [coarseTol])
    have i : 0 < m := g
    exact ⟨p/m,(mul_div_cancel₀ p i.ne').symm,
      by rw [abs_div,abs_of_pos i,div_le_iff₀ i]; exact hp,
      by rw [abs_div,abs_of_pos i,div_le_iff₀ i]; exact hq⟩
  obtain ⟨c,a⟩ := h b hb d hd j hj f k l
  have i := (test_rescale r.raw Z b d f j (size Motion.scale u) c).2
  rw [← e,← ef] at i
  rw [i,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right a (sq_nonneg _)
end Ray


end Focus

end Inner

end
end RKPilot.Physical.Finite
