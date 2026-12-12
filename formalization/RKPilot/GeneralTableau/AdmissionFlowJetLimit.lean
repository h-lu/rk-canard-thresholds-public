module
public import RKPilot.GeneralTableau.AdmissionActualCollar
public import RKPilot.GeneralTableau.NumericCellConsistency
public import RKPilot.GeneralTableau.FlowJetCompactness

/-! Retain six genuine derivatives in the zero-step limit of the
actual completed collars. All seven numerical derivatives were
obtained from the original RK chart; the seventh controls the
modulus at the highest retained order. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Metric Physical FlowLimit
open scoped ContDiff Topology
noncomputable section

section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem global_derivative_lip {f : Plane → Y} {B : ℝ}
    (reg : ContDiff ℝ 2 f) (cap : ∀ p, ‖iteratedFDeriv ℝ 2 f p‖≤B) :
    ∀ p q, ‖fderiv ℝ f q-fderiv ℝ f p‖≤B*‖q-p‖ := by
  have df := reg.fderiv_right (m := 1) (by norm_num)
  intro p q
  apply (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => df.differentiable one_ne_zero z) _ (mem_univ _) (mem_univ _)
  intro z hz
  rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
  exact cap z

theorem quadratic_has_derivative {f : Plane → Y} {D : Plane →L[ℝ] Y} {p : Plane} {B : ℝ}
    (b : ∀ q, ‖f q-f p-D (q-p)‖≤B*‖q-p‖^2) :
    HasFDerivAt f D p := by
  rw [hasFDerivAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro c cp
  have t : Tendsto (fun q : Plane => B*‖q-p‖) (𝓝 p) (𝓝 0) := by
    simpa using (show Continuous (fun q : Plane => B*‖q-p‖) by fun_prop).continuousAt (x := p) |>.tendsto
  filter_upwards [t.eventually (gt_mem_nhds cp)] with q hq
  calc
    _ ≤ B*‖q-p‖^2 := b q
    _ = (B*‖q-p‖)*‖q-p‖ := by ring
    _ ≤ c*‖q-p‖ := mul_le_mul_of_nonneg_right hq.le (norm_nonneg _)

theorem limit_derivative_of_uniform_second {ι : Type*} (u : Ultrafilter ι)
    {f : ι → Plane → Y} {g : Plane → Y} {D : Plane → Plane →L[ℝ] Y} {B : ℝ}
    (B0 : 0≤B) (reg : ∀ i, ContDiff ℝ 2 (f i))
    (cap : ∀ i p, ‖iteratedFDeriv ℝ 2 (f i) p‖≤B)
    (val : ∀ p, Tendsto (fun i => f i p) (u : Filter ι) (𝓝 (g p)))
    (der : ∀ p, Tendsto (fun i => fderiv ℝ (f i) p) (u : Filter ι) (𝓝 (D p))) :
    ∀ p, HasFDerivAt g (D p) p := by
  intro p
  apply quadratic_has_derivative (B := B)
  intro q
  have lim := (((val q).sub (val p)).sub (((ContinuousLinearMap.apply ℝ Y (q-p)).continuous.tendsto _).comp (der p))).norm
  apply le_of_tendsto lim (Eventually.of_forall fun i => ?_)
  exact NumericRoot.vector_quadratic_remainder (s := univ) (convex_univ : Convex ℝ (univ : Set Plane)) B0
    (fun z _ => ((reg i).differentiable (by decide) z).hasFDerivAt.hasFDerivWithinAt)
    (fun z _ y _ => global_derivative_lip (reg i) (cap i) z y) (mem_univ p) (mem_univ q)
end

/-- Higher finite-order compactness on the completed *whole base*.
The codomain in the recursion is the true space of continuous linear
maps, so the limit of each differentiated family is identified with
the derivative of the preceding limit. -/
theorem global_joint_limit {ι : Type*} (u : Ultrafilter ι) (n : ℕ)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {f : ι → Plane → Y} {B : ℝ}
    (B0 : 0≤B)
    (reg : ∀ i, ContDiff ℝ (↑(n+1)) (f i))
    (cap : ∀ i p k, k≤n+1 → ‖iteratedFDeriv ℝ k (f i) p‖≤B) :
    ∃ g : Plane → Y, ContDiff ℝ (↑n) g ∧ (∀ p k, k≤n → ‖iteratedFDeriv ℝ k g p‖≤B) ∧
      (∀ p, Tendsto (fun i => f i p) (u : Filter ι) (𝓝 (g p))) ∧
      (1≤n → ∀ p, Tendsto (fun i => fderiv ℝ (f i) p) (u : Filter ι) (𝓝 (fderiv ℝ g p))) := by
  have choose_value (p : Plane) := exists_bounded_limit u
    (f := fun i => f i p) (M := B) (Eventually.of_forall fun i => by
      simpa only [norm_iteratedFDeriv_zero] using cap i p 0 (by omega))
  choose g gb gl using choose_value
  cases n with
  | zero =>
    have sec (p q : Plane) : ‖g q-g p‖≤B*‖q-p‖ := by
      apply le_of_tendsto (((gl q).sub (gl p)).norm)
      apply Eventually.of_forall
      intro i
      exact (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => (reg i).differentiable (by simp) z)
        (fun z _ => by rw [← norm_iteratedFDeriv_one]; exact cap i z 1 (by omega))
        (mem_univ p) (mem_univ q)
    have gs : LipschitzWith ⟨B,B0⟩ g := LipschitzWith.of_dist_le_mul fun p q => by
      rw [dist_eq_norm,dist_eq_norm]
      exact sec q p
    refine ⟨g,contDiff_zero.mpr gs.continuous,?_,gl,fun h => by omega⟩
    intro p k hk
    have q : k=0 := by omega
    rw [q,norm_iteratedFDeriv_zero]
    exact gb p
  | succ n =>
    let df := fun i => fderiv ℝ (f i)
    have dreg (i : ι) : ContDiff ℝ (↑(n+1)) (df i) :=
      (reg i).fderiv_right (by simp [Nat.cast_add])
    have dcap (i : ι) (p : Plane) (k : ℕ) (hk : k≤n+1) :
        ‖iteratedFDeriv ℝ k (df i) p‖≤B := by
      rw [show df i=fderiv ℝ (f i) from rfl,norm_iteratedFDeriv_fderiv]
      exact cap i p (k+1) (by omega)
    obtain ⟨D,Dreg,Dbd,Dlim,_⟩ := global_joint_limit u n B0 dreg dcap
    have derivative := limit_derivative_of_uniform_second u B0
      (fun i => (reg i).of_le (by exact_mod_cast (show 2≤n+1+1 by omega)))
      (fun i p => cap i p 2 (by omega)) gl Dlim
    have diff : Differentiable ℝ g := fun p => (derivative p).differentiableAt
    have eq : fderiv ℝ g=D := funext fun p => (derivative p).fderiv
    have smooth : ContDiff ℝ (↑(n+1)) g := by
      rw [Nat.cast_add,Nat.cast_one]
      exact contDiff_succ_iff_fderiv.mpr ⟨diff,by simp,eq.symm ▸ Dreg⟩
    refine ⟨g,smooth,?_,gl,fun _ => eq.symm ▸ Dlim⟩
    intro p k hk
    cases k with
    | zero => simpa only [norm_iteratedFDeriv_zero] using gb p
    | succ k =>
      rw [← norm_iteratedFDeriv_fderiv,eq]
      exact Dbd p k (by omega)
termination_by n

end
end RKPilot.SmallStep.CompactFold.AdmissionJets
