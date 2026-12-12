module
public import RKPilot.GeneralTableau.AdmissionBridgeSelection
public import RKPilot.GeneralTableau.AdmissionFlowJetLimit

/-! Finite-order compactness on a genuine convex closed domain.
Unlike global completed-collar compactness, this is applicable to
the joined finite physical arcs. All derivatives are within that
domain, and are identified with derivatives of the limiting function. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Metric Physical FlowLimit
open scoped ContDiff Topology
noncomputable section

section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {s : Set Plane}

theorem quadratic_within_derivative {g : Plane→Y} {p : Plane} {D : Plane→L[ℝ] Y} {B : ℝ}
    (b : ∀ q∈s, ‖g q-g p-D (q-p)‖≤B*‖q-p‖^2) :
    HasFDerivWithinAt g D s p := by
  rw [hasFDerivWithinAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro c cp
  have t : Tendsto (fun q : Plane => B*‖q-p‖) (𝓝[s] p) (𝓝 0) := by
    simpa using (show Continuous (fun q : Plane => B*‖q-p‖) by fun_prop).continuousAt (x := p) |>.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,t.eventually (gt_mem_nhds cp)] with q hq ht
  calc
    _ ≤ B*‖q-p‖^2 := b q hq
    _ = (B*‖q-p‖)*‖q-p‖ := by ring
    _ ≤ c*‖q-p‖ := mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)

theorem within_limit_derivative {ι : Type*} (u : Ultrafilter ι)
    {f : ι→Plane→Y} {g : Plane→Y} {D : Plane→Plane→L[ℝ] Y} {B : ℝ}
    (conv : Convex ℝ s) (uni : UniqueDiffOn ℝ s) (B0 : 0≤B)
    (reg : ∀ i, ContDiffOn ℝ 2 (f i) s)
    (cap : ∀ i p, p∈s → ‖iteratedFDerivWithin ℝ 2 (f i) s p‖≤B)
    (val : ∀ p∈s, Tendsto (fun i => f i p) (u : Filter ι) (𝓝 (g p)))
    (der : ∀ p∈s, Tendsto (fun i => fderivWithin ℝ (f i) s p) (u : Filter ι) (𝓝 (D p))) :
    ∀ p∈s, HasFDerivWithinAt g (D p) s p := by
  intro p hp
  apply quadratic_within_derivative (B := B)
  intro q hq
  have lim := (((val q hq).sub (val p hp)).sub
    (((ContinuousLinearMap.apply ℝ Y (q-p)).continuous.tendsto _).comp (der p hp))).norm
  apply le_of_tendsto lim (Eventually.of_forall fun i => ?_)
  exact NumericRoot.vector_quadratic_remainder conv B0
    (fun z hz => ((reg i).differentiableOn (by decide) z hz).hasFDerivWithinAt)
    (derivative_lipschitz conv uni (reg i) (cap i)) hp hq
end

theorem convex_joint_limit {ι : Type*} (u : Ultrafilter ι) (n : ℕ)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {s : Set Plane} {f : ι→Plane→Y} {B : ℝ}
    (conv : Convex ℝ s) (uni : UniqueDiffOn ℝ s) (B0 : 0≤B)
    (reg : ∀ i, ContDiffOn ℝ (↑(n+1)) (f i) s)
    (cap : ∀ i p, p∈s → ∀ k≤n+1, ‖iteratedFDerivWithin ℝ k (f i) s p‖≤B) :
    ∃ g : Plane→Y, ContDiffOn ℝ (↑n) g s ∧
      (∀ p∈s, ∀ k≤n, ‖iteratedFDerivWithin ℝ k g s p‖≤B) ∧
      (∀ p∈s, Tendsto (fun i => f i p) (u : Filter ι) (𝓝 (g p))) ∧
      ∀ p∈s, ∀ k≤n, Tendsto (fun i => iteratedFDerivWithin ℝ k (f i) s p) (u : Filter ι)
        (𝓝 (iteratedFDerivWithin ℝ k g s p)) := by
  classical
  have data (p : Plane) : ∃ v : Y, p∈s → ‖v‖≤B ∧ Tendsto (fun i => f i p) (u : Filter ι) (𝓝 v) := by
    by_cases hp : p∈s
    · obtain ⟨v,vb,vl⟩ := exists_bounded_limit u
        (f := fun i => f i p) (M := B) (Eventually.of_forall fun i => by
          simpa only [norm_iteratedFDerivWithin_zero] using cap i p hp 0 (by omega))
      exact ⟨v,fun _ => ⟨vb,vl⟩⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose g lim using data
  have gl (p : Plane) (hp : p∈s) := (lim p hp).2
  have zeroLim (p : Plane) (hp : p∈s) :
      Tendsto (fun i => iteratedFDerivWithin ℝ 0 (f i) s p) (u : Filter ι)
        (𝓝 (iteratedFDerivWithin ℝ 0 g s p)) := by
    simpa only [iteratedFDerivWithin_zero_eq_comp,Function.comp_def] using
      ((continuousMultilinearCurryFin0 ℝ Plane Y).symm.continuous.tendsto _).comp (gl p hp)
  cases n with
  | zero =>
    have sec (p : Plane) (hp : p∈s) (q : Plane) (hq : q∈s) : ‖g q-g p‖≤B*‖q-p‖ := by
      apply le_of_tendsto (((gl q hq).sub (gl p hp)).norm)
      apply Eventually.of_forall
      intro i
      exact conv.norm_image_sub_le_of_norm_fderivWithin_le
        ((reg i).differentiableOn (by simp))
        (fun z hz => by rw [← norm_iteratedFDerivWithin_one _ (uni z hz)]; exact cap i z hz 1 (by omega)) hp hq
    have gs : LipschitzOnWith ⟨B,B0⟩ g s := LipschitzOnWith.of_dist_le_mul fun p hp q hq => by
      rw [dist_eq_norm,dist_eq_norm]
      exact sec q hq p hp
    refine ⟨g,contDiffOn_zero.mpr gs.continuousOn,?_,gl,?_⟩
    · intro p hp k hk
      have eq : k=0 := by omega
      rw [eq,norm_iteratedFDerivWithin_zero]
      exact (lim p hp).1
    · intro p hp k hk
      have eq : k=0 := by omega
      rw [eq]; exact zeroLim p hp
  | succ n =>
    let df := fun i => fderivWithin ℝ (f i) s
    have dreg (i : ι) : ContDiffOn ℝ (↑(n+1)) (df i) s :=
      (reg i).fderivWithin uni (by simp [Nat.cast_add])
    have dcap (i : ι) (p : Plane) (hp : p∈s) (k : ℕ) (hk : k≤n+1) :
        ‖iteratedFDerivWithin ℝ k (df i) s p‖≤B := by
      rw [show df i=fderivWithin ℝ (f i) s from rfl,norm_iteratedFDerivWithin_fderivWithin uni hp]
      exact cap i p hp (k+1) (by omega)
    obtain ⟨D,Dreg,Dbd,Dlim,Djets⟩ := convex_joint_limit u n conv uni B0 dreg dcap
    have derivative := within_limit_derivative u conv uni B0
      (fun i => (reg i).of_le (by exact_mod_cast (show 2≤n+1+1 by omega)))
      (fun i p hp => cap i p hp 2 (by omega)) gl Dlim
    have diff : DifferentiableOn ℝ g s := fun p hp => (derivative p hp).differentiableWithinAt
    have eq : EqOn (fderivWithin ℝ g s) D s := fun p hp => (derivative p hp).fderivWithin (uni p hp)
    have smooth : ContDiffOn ℝ (↑(n+1)) g s := by
      rw [Nat.cast_add,Nat.cast_one]
      exact contDiffOn_succ_iff_fderivWithin uni |>.mpr ⟨diff,by simp,Dreg.congr eq⟩
    refine ⟨g,smooth,?_,gl,?_⟩
    · intro p hp k hk
      cases k with
      | zero => simpa only [norm_iteratedFDerivWithin_zero] using (lim p hp).1
      | succ k =>
        rw [← norm_iteratedFDerivWithin_fderivWithin uni hp,
          iteratedFDerivWithin_congr eq hp k]
        exact Dbd p hp k (by omega)
    · intro p hp k hk
      cases k with
      | zero => exact zeroLim p hp
      | succ k =>
        let curry := continuousMultilinearCurryRightEquiv' ℝ k Plane Y
        have j := ((curry.symm.continuous.tendsto _).comp (Djets p hp k (by omega)))
        have eqf (i : ι) : iteratedFDerivWithin ℝ (k+1) (f i) s p=
            curry.symm (iteratedFDerivWithin ℝ k (df i) s p) :=
          iteratedFDerivWithin_succ_eq_comp_right uni hp
        have eqg : iteratedFDerivWithin ℝ (k+1) g s p=
            curry.symm (iteratedFDerivWithin ℝ k D s p) := by
          rw [← iteratedFDerivWithin_congr eq hp k]
          exact iteratedFDerivWithin_succ_eq_comp_right uni hp
        rw [eqg]
        exact j.congr' (Eventually.of_forall fun i => (eqf i).symm)
termination_by n

end
end RKPilot.SmallStep.CompactFold.AdmissionJets
