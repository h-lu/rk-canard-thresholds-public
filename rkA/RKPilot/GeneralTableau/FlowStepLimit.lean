module
public import RKPilot.GeneralTableau.FlowJetCompactness

/-! Passage from a *contained* outward graph step to the spatial tangent
of the original field. Here the physical height is retained, and only
the abscissa is rescaled by r. The step estimates will be instantiated
by the actual RK return branch. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter
open scoped Topology ContDiff
noncomputable section

/-- An outward spacing d is positive even on the attracting wing; the
signed physical time and physical abscissa have the same sign σ. -/
theorem step_tangent_error {r h σ E K A B p d v : ℝ}
    (rp : 0 < r) (hp : 0 < h) (_Ep : 0 ≤ E) (Kp : 0 ≤ K)
    (sg : |σ| = 1) (mesh : d ∈ Icc (h*r/8) (3*(h*r)))
    (horizontal : |σ*r*d-σ*h*A| ≤ E*h^2)
    (vertical : |v-σ*h*B| ≤ E*h^2)
    (taylor : |v-d*p| ≤ K*d^2) :
    r^2/8-E*h ≤ A ∧ A ≤ 3*r^2+E*h ∧
      |p*A-σ*r*B| ≤ (|p| *E+r*E+9*K*r^3)*h := by
  have dh : 0 ≤ d := (by positivity : 0 ≤ h*r/8).trans mesh.1
  have x : |r*d-h*A| ≤ E*h^2 := by
    have e : σ*r*d-σ*h*A = σ*(r*d-h*A) := by ring
    rwa [e,abs_mul,sg,one_mul] at horizontal
  have lo : h*(r^2/8-E*h) ≤ h*A := by
    have t := (abs_le.mp x).2
    nlinarith only [t,mul_le_mul_of_nonneg_left mesh.1 rp.le]
  have hi : h*A ≤ h*(3*r^2+E*h) := by
    have t := (abs_le.mp x).1
    nlinarith only [t,mul_le_mul_of_nonneg_left mesh.2 rp.le]
  refine ⟨le_of_mul_le_mul_left lo hp,le_of_mul_le_mul_left hi hp,?_⟩
  have eq : h*(p*A-σ*r*B) = p*(h*A-r*d)+r*(d*p-v)+r*(v-σ*h*B) := by ring
  have b : |h*(p*A-σ*r*B)| ≤ |p| *(E*h^2)+r*(K*d^2)+r*(E*h^2) := by
    rw [eq]
    apply (abs_add_le ..).trans
    refine add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_
    · rw [abs_mul,abs_sub_comm (h*A)]
      exact mul_le_mul_of_nonneg_left x (abs_nonneg _)
    · rw [abs_mul,abs_of_pos rp,abs_sub_comm (d*p)]
      exact mul_le_mul_of_nonneg_left taylor rp.le
    · rw [abs_mul,abs_of_pos rp]
      exact mul_le_mul_of_nonneg_left vertical rp.le
  rw [abs_mul,abs_of_pos hp] at b
  have d2 : d^2 ≤ (3*(h*r))^2 := by nlinarith only [mul_le_mul mesh.2 mesh.2 dh (by positivity : 0 ≤ 3*(h*r))]
  apply le_of_mul_le_mul_left (a := h) _ hp
  calc
    h* |p*A-σ*r*B| ≤ |p| *(E*h^2)+r*(K*d^2)+r*(E*h^2) := b
    _ ≤ |p| *(E*h^2)+r*(K*(3*(h*r))^2)+r*(E*h^2) := by gcongr
    _ = h*((|p| *E+r*E+9*K*r^3)*h) := by ring

/-- Closing the above estimates uses only continuity at the actual limit
point and convergence of the fixed-target first derivative. There is
no division by a vanishing radius: r is fixed and positive here. -/
theorem tangent_limit {ι : Type*} {l : Filter ι} [NeBot l]
    {h a b p : ι → ℝ} {r σ E K A B P₀ : ℝ}
    (rp : 0 < r) (Ep : 0 ≤ E) (Kp : 0 ≤ K) (sg : |σ| = 1)
    (hlim : Tendsto h l (𝓝 0))
    (al : Tendsto a l (𝓝 A)) (bl : Tendsto b l (𝓝 B)) (pl : Tendsto p l (𝓝 P₀))
    (steps : ∀ᶠ i in l, 0 < h i ∧ ∃ d v : ℝ,
      d ∈ Icc (h i*r/8) (3*(h i*r)) ∧
      |σ*r*d-σ*h i*a i| ≤ E*(h i)^2 ∧ |v-σ*h i*b i| ≤ E*(h i)^2 ∧
      |v-d*p i| ≤ K*d^2) :
    A ∈ Icc (r^2/8) (3*r^2) ∧ P₀*A = σ*r*B := by
  have laws : ∀ᶠ i in l, r^2/8-E*h i ≤ a i ∧ a i ≤ 3*r^2+E*h i ∧
      |p i*a i-σ*r*b i| ≤ (|p i| *E+r*E+9*K*r^3)*h i := by
    filter_upwards [steps] with i hi
    obtain ⟨hp,d,v,mesh,hor,vert,tay⟩ := hi
    exact step_tangent_error rp hp Ep Kp sg mesh hor vert tay
  have lo : Tendsto (fun i => r^2/8-E*h i) l (𝓝 (r^2/8)) := by
    simpa using (tendsto_const_nhds (x := r^2/8)).sub (hlim.const_mul E)
  have hi : Tendsto (fun i => 3*r^2+E*h i) l (𝓝 (3*r^2)) := by
    simpa using (tendsto_const_nhds (x := 3*r^2)).add (hlim.const_mul E)
  have t : Tendsto (fun i => (|p i| *E+r*E+9*K*r^3)*h i) l (𝓝 0) := by
    simpa using (((pl.abs.mul_const E).add_const (r*E)).add_const (9*K*r^3)).mul hlim
  have er := le_of_tendsto_of_tendsto (((pl.mul al).sub (bl.const_mul (σ*r))).abs) t
    (laws.mono fun _ hi => hi.2.2)
  exact ⟨⟨le_of_tendsto_of_tendsto lo al (laws.mono fun _ hi => hi.1),
    le_of_tendsto_of_tendsto al hi (laws.mono fun _ hi => hi.2.1)⟩,
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm er (abs_nonneg _)))⟩

end
end RKPilot.SmallStep.CompactFold.FlowLimit
