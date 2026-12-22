module
public import RKPilot.GeneralTableau.DotMatchedStepComparison
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

/-- Bounds are recorded on the original detuning window. -/
def sectionWindow (z b : ℝ) := Icc (z-b) (z+b)

theorem section_window_iff {z b x : ℝ} : x ∈ sectionWindow z b ↔ |x-z| ≤ b := by
  rw [sectionWindow,mem_Icc,abs_le]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-- A secant of the actual flow splitting. We keep the two estimates on
the same secant for the uniform and fixed-radius conclusions. -/
theorem flow_root_secant {ρ : Radii} {U : Uniform} {φ : ℝ → ℝ} {J : Data ρ} {s : Selection}
    {r W c A l v : ℝ} (valid : U.valid) (rp : 0 < r) (cp : 0 < c)
    (small : 4*A*r ≤ c) (ad : flowOK U φ J r s) (rooted : simple J s r W c l)
    (win : ∀ L, |L-center J| ≤ W*r → L ∈ Ioo U.Llo U.Lhi)
    (sl : ∀ L, |L-center J| ≤ W*r →
      |deriv (detuningSplit s r) L-r^3*slopeCoefficient J| ≤ A*r^4)
    (hv : |v-center J| ≤ W*r) :
    let u := l/r^2
    let n := deriv (detuningSplit s r) u
    ∃ b, c*r^3/2 ≤ b ∧ |b-n| ≤ 2*A*r^4 ∧ |b-n| ≤ 2*U.graphBound*|v-u| ∧
      detuningSplit s r v = b*(v-u) := by
  let u := l/r^2
  let f := detuningSplit s r
  let I := sectionWindow (center J) (W*r)
  have hu : |u-center J| ≤ W*r := rooted.1.1
  have hf : f u = 0 := by
    unfold f u detuningSplit
    rw [mul_div_cancel₀ _ (sq_pos_of_pos rp).ne']
    exact rooted.1.2
  have jets := admitted_split_jets ad.1 valid rp valid.2.2.1.le
  have read (x : ℝ) (hx : |x-center J| ≤ W*r) :=
    (jets.1 x (Ioo_subset_Icc_self (win x hx))).hasDerivAt
      (Icc_mem_nhds (win x hx).1 (win x hx).2)
  have df : ∀ x ∈ I, HasDerivWithinAt f (deriv f x) I x :=
    fun x hx => (read x (section_window_iff.mp hx)).differentiableAt.hasDerivAt.hasDerivWithinAt
  have iu : u ∈ I := section_window_iff.mpr hu
  have iv : v ∈ I := section_window_iff.mpr hv
  obtain ⟨x,hx,e⟩ := closed_interval_secant df iu iv
  rw [hf,sub_zero] at e
  have hx' := section_window_iff.mp ((convex_Icc ..).ordConnected.uIcc_subset iu iv hx)
  have b : |deriv f x-deriv f u| ≤ 2*A*r^4 := by
    have q := sl u hu
    rw [abs_sub_comm] at q
    exact ((abs_sub_le ..).trans (add_le_add (sl x hx') q)).trans_eq (by ring)
  refine ⟨deriv f x,?_,b,?_,e⟩
  · have lo : c*r^3 ≤ deriv f u := (simple_detuning_slope rp cp rooted).2
    linarith only [lo,(abs_le.mp b).1,mul_le_mul_of_nonneg_right small (pow_nonneg rp.le 3)]
  · unfold f
    rw [(read x hx').deriv,(read u hu).deriv]
    exact (jets.2 x (Ioo_subset_Icc_self (win x hx')) u (Ioo_subset_Icc_self (win u hu))).trans
      (mul_le_mul_of_nonneg_left (chord_distance hx) (by have := valid.2.2.1; positivity))

/-- Derivative control from the improved *value* estimate for the same
admitted pair. The step `h*r^3` is available at either face. -/
theorem matched_section_variation {E : ℝ → ℝ} {z W r h C G u v : ℝ}
    (rp : 0 < r) (r1 : r ≤ 1) (hp : 0 < h) (h1 : h ≤ 1)
    (wide : 2*r ≤ W) (G0 : 0 ≤ G)
    (jets : ∀ L, |L-z| ≤ W*r → DifferentiableAt ℝ E L ∧ |E L| ≤ C*h^2*r^6 ∧
      ∀ x, |x-z| ≤ W*r → |deriv E L-deriv E x| ≤ 4*G*|L-x|)
    (hu : |u-z| ≤ W*r) (hv : |v-z| ≤ W*r) :
    |E v-E u| ≤ (2*C+4*G)*h*r^3*|v-u| := by
  let I := sectionWindow z (W*r)
  have der : ∀ L ∈ I, HasDerivWithinAt E (deriv E L) I L :=
    fun L hl => (jets L (section_window_iff.mp hl)).1.hasDerivAt.hasDerivWithinAt
  have width : 2*(h*r^3) ≤ z+W*r-(z-W*r) := by
    have u := mul_le_of_le_one_left (pow_nonneg rp.le 3) h1
    linarith only [u,mul_le_of_le_one_right (sq_nonneg r) r1,
      mul_le_mul_of_nonneg_right wide rp.le,sq_nonneg r]
  have d := derivative_from_value (show 0 < h*r^3 by positivity) width
    (show 0 ≤ 4*G by positivity) der
    (fun x hx => (jets x (section_window_iff.mp hx)).2.1)
    (fun x hx y hy => (jets y (section_window_iff.mp hy)).2.2 x (section_window_iff.mp hx))
  have iu : u ∈ I := section_window_iff.mpr hu
  have iv : v ∈ I := section_window_iff.mpr hv
  obtain ⟨x,hx,e⟩ := closed_interval_secant der iu iv
  have b := d x ((convex_Icc ..).ordConnected.uIcc_subset iu iv hx)
  rw [e,abs_mul]
  exact mul_le_mul_of_nonneg_right (b.trans_eq (by field_simp [hp.ne',rp.ne'])) (abs_nonneg _)

/-- Recover the signed physical root displacement from the same secant
and from the corrected error at the numerical root. -/
theorem matched_root_first {r h K c A C B b n x e : ℝ}
    (rp : 0 < r) (cp : 0 < c) (kb : |K| ≤ B)
    (low : c*r^3/2 ≤ b) (gap : |b-n| ≤ 2*A*r^4)
    (val : |e| ≤ C*h^2*r^6) (id : b*x = n*K*h^2*r^4-r^2*e) :
    |x-K*h^2*r^4| ≤ (2*(2*A*B+C)/c)*h^2*r^5 := by
  have bp := (by positivity : 0 < c*r^3/2).trans_le low
  have bound := mul_le_mul gap kb (abs_nonneg _) ((abs_nonneg _).trans gap)
  rw [← abs_mul] at bound
  have term : |(b-n)*K*(h^2*r^4)| ≤ (2*A*r^4*B)*(h^2*r^4) := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ h^2*r^4 by positivity)]
    exact mul_le_mul_of_nonneg_right bound (by positivity)
  have cost : |r^2*e| ≤ r^2*(C*h^2*r^6) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_left val (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < c*r^3/2)
  refine (mul_le_mul_of_nonneg_right low (abs_nonneg _)).trans ?_
  rw [← abs_of_pos bp,← abs_mul,show b*(x-K*h^2*r^4) = -((b-n)*K*(h^2*r^4)+r^2*e) by
    rw [mul_sub,id]; ring,abs_neg]
  exact ((abs_add_le ..).trans (add_le_add term cost)).trans_eq (by field_simp [cp.ne'])

/-- Uniform in the data, the fixed-radius cubic constant is allowed
to depend on the radius. The limiting physical coefficient is computed
at the continuous root. -/
theorem matched_root_cubic {r h K c G C D Z n b x u v q e e₀ : ℝ}
    (rp : 0 < r) (r1 : r ≤ 1) (hp : 0 < h) (h1 : h ≤ 1)
    (cp : 0 < c) (G0 : 0 ≤ G) (C0 : 0 ≤ C) (Z0 : 0 ≤ Z)
    (low : c*r^3 ≤ n) (chord : |b-n| ≤ 2*G*|v-u|)
    (scale : x = r^2*(v-u)) (dist : |x| ≤ Z*h^2*r^4)
    (id : b*x = n*K*h^2*r^4-r^2*e)
    (var : |e-e₀| ≤ (2*C+4*G)*h*r^3*|v-u|)
    (coef : |q| ≤ C*r^6) (err : |e₀-q*h^2| ≤ D*h^3) :
    let k := K*r^4-r^2*q/n
    |k-K*r^4| ≤ (C/c)*r^5 ∧
    |x-h^2*k| ≤ ((2*G*Z^2+(2*C+4*G)*Z+D)/(c*r^3))*h^3 := by
  have np := (by positivity : 0 < c*r^3).trans_le low
  have delta : |v-u| ≤ Z*h^2*r^2 := by
    rw [scale,abs_mul,abs_of_nonneg (sq_nonneg r)] at dist
    exact le_of_mul_le_mul_left (dist.trans_eq (by ring)) (sq_pos_of_pos rp)
  have coeff : |r^2*q/n| ≤ C/c*r^5 := by
    rw [abs_div,abs_mul,abs_of_pos np,abs_of_nonneg (sq_nonneg r)]
    rw [div_le_iff₀ np]
    exact (mul_le_mul_of_nonneg_left coef (sq_nonneg _)).trans
      ((show r^2*(C*r^6) = C/c*r^5*(c*r^3) by field_simp [cp.ne']).le.trans
        (mul_le_mul_of_nonneg_left low (by positivity)))
  let k := K*r^4-r^2*q/n
  refine ⟨by simpa only [sub_sub_cancel_left,abs_neg] using coeff,?_⟩
  have x1 : |x| ≤ Z*h^2 :=
    dist.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ rp.le r1))
  have h2 : |v-u| ≤ Z*h^2 :=
    delta.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ rp.le r1))
  have a : |(n-b)*x| ≤ 2*G*Z^2*h^3 := by
    rw [abs_mul,abs_sub_comm n b]
    have gap := chord.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    refine (mul_le_mul gap x1 (abs_nonneg _) (by positivity)).trans ?_
    exact (show 2*G*(Z*h^2)*(Z*h^2)=h*(2*G*Z^2*h^3) by ring).le.trans
      (mul_le_of_le_one_left (by positivity) h1)
  have d : |e-e₀| ≤ (2*C+4*G)*Z*h^3 := by
    have u := mul_le_of_le_one_right (by positivity : 0 ≤ (2*C+4*G)*h) (pow_le_one₀ (n:=3) rp.le r1)
    exact (var.trans (mul_le_mul u h2 (abs_nonneg _) (by positivity))).trans_eq (by ring)
  have t : |r^2*((e-e₀)+(e₀-q*h^2))| ≤ (2*C+4*G)*Z*h^3+D*h^3 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ rp.le r1)).trans
      ((abs_add_le ..).trans (add_le_add d err))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < c*r^3)
  refine (mul_le_mul_of_nonneg_right low (abs_nonneg _)).trans ?_
  have eq : n*(x-h^2*k) = (n-b)*x-r^2*((e-e₀)+(e₀-q*h^2)) := by
    unfold k
    rw [sub_mul,id]
    field_simp [np.ne']
    ring
  rw [show n*|x-h^2*k| = |n*(x-h^2*k)| by rw [abs_mul,abs_of_pos np],eq]
  exact ((abs_sub ..).trans (add_le_add a t)).trans_eq (by field_simp [cp.ne',rp.ne']; ring)

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
