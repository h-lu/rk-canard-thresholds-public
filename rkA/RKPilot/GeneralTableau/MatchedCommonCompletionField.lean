module
public import RKPilot.GeneralTableau.MatchedCommonCompletionBuffer
public import RKPilot.GeneralTableau.MatchedCommonCompletionDefect

/-! A new, step-independent field on the Euclidean collar lift for
the canonical normalized member. Its exterior has oriented nonzero
speed. Its normal field agrees with the physical divided field in
the field buffer, and is extended about the actual R06 reference.
We construct the exact time trajectories on that graph; we do not
assert periodic high-jet admission of the numerical completion. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

/-- In the field buffer the canonical divided normal rate is the
original physical rate. The exterior field travels along the
retained reference and has an inward normal multiplier. -/
def canonicalCompletedField (w : Wing) (ν κ : ℝ) (χ Sf : Plane→ℝ)
    (z : Plane) (v : ℝ) : Plane :=
  (ν*w.sign*(1-χ z-χ z*v),
    χ z*w.sign*(z.1-ν*z.2+2*z.1*v)+
      (1-χ z)*(ν*w.sign*axisPartial (1,0) Sf z-κ*(v-Sf z)))

def completedGraphBase (w : Wing) (ν : ℝ) (χ Sf : Plane→ℝ) (z : Plane) : Plane :=
  (ν*w.sign*(1-χ z-χ z*Sf z),0)

theorem canonical_field_agreement {ρ : Radii} {φ : ℝ→ℝ} {w : Wing}
    {ν κ : ℝ} {χ Sf : Plane→ℝ} {z : Plane} {v : ℝ}
    (νp : 0<ν) (φ0 : φ z.1=z.1^2) (φ1 : deriv φ z.1=2*z.1)
    (one : χ z=1) :
    canonicalCompletedField w ν κ χ Sf z v =
      dividedPhysicalRate (canonicalDatum ρ) φ w ν z v := by
  unfold canonicalCompletedField dividedPhysicalRate
  simp only [canonical_vector,chartInput,liftHeight,φ0,φ1,one,one_mul,sub_self,zero_mul,add_zero,zero_sub,Prod.mk.injEq]
  constructor <;> field_simp [νp.ne'] <;> ring

theorem canonical_field_exterior {w : Wing} {ν κ : ℝ} {χ Sf : Plane→ℝ} {z : Plane} (v : ℝ)
    (zero : χ z=0) :
    canonicalCompletedField w ν κ χ Sf z v =
      (ν*w.sign,ν*w.sign*axisPartial (1,0) Sf z-κ*(v-Sf z)) := by
  simp [canonicalCompletedField,zero]

/-- Exact reference tangency wherever the original R06 cutoff is
one. The full admitted detuning variable is retained, unlike the
L=0 obstruction in R07. -/
theorem canonical_reference_buffer_tangent {ρ : Radii} {F : Family} {U : Uniform}
    {φ : ℝ→ℝ} {w : Wing} {r d B : ℝ} {c : TransitionCompletion U} {Sf : Plane→ℝ}
    (valid : U.valid) (rp : 0<r) (curve : ∀ x, |x|≤3*U.δ → φ x=x^2)
    (ref : TransitionReferenceWing F (canonicalDatum ρ) φ U w d r B c Sf)
    {z : Plane} (one : c.χ w z=1) :
    z.1-r^2*z.2+2*z.1*Sf z+r^2*Sf z*axisPartial (1,0) Sf z=0 := by
  have ne : c.χ w z≠0 := by rw [one]; norm_num
  have xb : |z.1|<3*U.δ := by linarith only [(c.cut w).support z ne |>.1.1,valid.1]
  have ⟨φ0,φ1,_⟩ := canonical_critical_buffer_jet (ρ:=ρ) (φ:=φ) (fun t ht => by
    rw [canonical_parts,curve t ht]; simp) xb
  have h := ref.tangent z ne
  unfold transitionTangentDefect blendedRate dividedPhysicalRate at h
  simp only [canonical_vector,chartInput,liftHeight,φ0,φ1,one,one_mul,sub_self,zero_mul,sub_zero] at h
  rw [slice_deriv_eq (ref.joint.1.differentiable (by decide) z)] at h
  unfold axisPartial
  have rp2 : r^2≠0 := (sq_pos_of_pos rp).ne'
  cases w <;> simp only [Wing.sign] at h <;> field_simp [rp2] at h
  · apply mul_left_cancel₀ rp2; linear_combination h
  · apply mul_left_cancel₀ rp2; linear_combination -h

theorem completed_field_graph_tangent {w : Wing} {ν κ : ℝ} {χ Sf : Plane→ℝ}
    (tang : ∀ z, χ z≠0 →
      z.1-ν*z.2+2*z.1*Sf z+ν*Sf z*axisPartial (1,0) Sf z=0) :
    ∀ z, (canonicalCompletedField w ν κ χ Sf z (Sf z)).2 =
      fderiv ℝ Sf z (completedGraphBase w ν χ Sf z) := by
  intro z
  have eq : fderiv ℝ Sf z (completedGraphBase w ν χ Sf z)=
      (ν*w.sign*(1-χ z-χ z*Sf z))*axisPartial (1,0) Sf z := by
    unfold completedGraphBase axisPartial
    rw [show ((ν*w.sign*(1-χ z-χ z*Sf z),0):Plane) =
      (ν*w.sign*(1-χ z-χ z*Sf z)) • ((1,0):Plane) by simp,map_smul,smul_eq_mul]
  rw [eq]
  by_cases hz : χ z=0
  · simp [canonicalCompletedField,hz]
  · unfold canonicalCompletedField
    dsimp only
    linear_combination χ z*w.sign*(tang z hz)

private theorem bounded_slope {S : Plane→ℝ} {B : ℝ} {n : ℕ}
    (one : 1≤n) (jet : boundedJointJet n B S) :
    (∀ z, |S z|≤B) ∧ ∀ z u, |S z-S u|≤B*‖z-u‖ := by
  refine ⟨fun z => by simpa [norm_iteratedFDeriv_zero] using jet.2 z 0 (Nat.zero_le _),?_⟩
  intro z u
  have r : Differentiable ℝ S := jet.1.differentiable (by simp; omega)
  have b := (convex_univ : Convex ℝ (univ:Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => r p) (fun p _ => by rw [← norm_iteratedFDeriv_one]; exact jet.2 p 1 one)
    (mem_univ u) (mem_univ z)
  exact b

private theorem buffer_cut_lip {U : Uniform} {w : Wing} {m : ℝ}
    (buf : CompletionBuffer U w m) :
    ∃ K≥(1:ℝ), ∀ z u, |buf.χ₁ z-buf.χ₁ u|≤K*‖z-u‖ := by
  have compact : IsCompact (chartRectangle U) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K,k1,jet⟩ := compact_finite_jet_bound compact (fun _ _ => buf.smooth₁.contDiffAt) 1
  have bound (z : Plane) : ‖fderiv ℝ buf.χ₁ z‖≤K := by
    by_cases mem : z∈chartRectangle U
    · rw [← norm_iteratedFDeriv_one]; exact (jet z mem).bound 1 le_rfl
    · have closed : IsClosed (chartRectangle U) := isClosed_Icc.prod isClosed_Icc
      have zero : buf.χ₁=ᶠ[𝓝 z] (fun _ => (0:ℝ)) := by
        filter_upwards [closed.isOpen_compl.mem_nhds mem] with y hy
        by_contra ne
        exact hy (buf.support₁ y ne).2
      rw [zero.fderiv_eq]; simpa using zero_le_one.trans k1
  refine ⟨K,k1,fun z u => ?_⟩
  exact (convex_univ : Convex ℝ (univ:Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => buf.smooth₁.differentiable (by decide) p) (fun p _ => bound p) (mem_univ u) (mem_univ z)

theorem uniform_completed_graph_base {U : Uniform} {w : Wing} {m B : ℝ}
    (buf : CompletionBuffer U w m) (B0 : 0≤B) :
    ∃ K≥(1:ℝ), ∀ {ν : ℝ}, ν∈Icc 0 1 → ∀ {Sf : Plane→ℝ}, boundedJointJet 6 B Sf →
      (∀ z, ‖completedGraphBase w ν buf.χ₁ Sf z‖≤K) ∧
      ∀ z u, ‖completedGraphBase w ν buf.χ₁ Sf z-completedGraphBase w ν buf.χ₁ Sf u‖≤K*‖z-u‖ := by
  obtain ⟨Kχ,Kχ1,lipχ⟩ := buffer_cut_lip buf
  let K := 1+(1+B)*Kχ+B
  have K1 : 1≤K := by dsimp [K]; nlinarith only [Kχ1,B0,mul_nonneg B0 (zero_le_one.trans Kχ1)]
  refine ⟨K,K1,fun {ν} hn {Sf} jet => ?_⟩
  have ⟨val,lip⟩ := bounded_slope (by decide : (1:ℕ)≤6) jet
  have sign : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  constructor
  · intro z
    have ch := buf.range₁ z
    have b : |1-buf.χ₁ z-buf.χ₁ z*Sf z|≤1+B := by
      calc _≤|1-buf.χ₁ z|+|buf.χ₁ z*Sf z| := abs_sub ..
        _≤1+B := by
          rw [abs_of_nonneg (sub_nonneg.mpr ch.2),abs_mul,abs_of_nonneg ch.1]
          nlinarith only [mul_le_mul ch.2 (val z) (abs_nonneg _) zero_le_one,ch.1,ch.2]
    change ‖((ν*w.sign*(1-buf.χ₁ z-buf.χ₁ z*Sf z),0):Plane)‖≤K
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_zero,max_le_iff,abs_mul,abs_mul,
      abs_of_nonneg hn.1,sign,mul_one]
    refine ⟨(mul_le_mul hn.2 b (abs_nonneg _) zero_le_one).trans ?_,zero_le_one.trans K1⟩
    dsimp [K]
    nlinarith only [mul_le_mul_of_nonneg_left Kχ1 (by positivity : 0≤1+B),B0]
  · intro z u
    let f := fun p => 1-buf.χ₁ p-buf.χ₁ p*Sf p
    have e : f z-f u=-(buf.χ₁ z-buf.χ₁ u)*(1+Sf z)-buf.χ₁ u*(Sf z-Sf u) := by dsimp [f]; ring
    have b : |f z-f u|≤((1+B)*Kχ+B)*‖z-u‖ := by
      rw [e]
      have c := buf.range₁ u
      have b1 : |1+Sf z|≤1+B := (abs_add_le ..).trans (by rw [abs_one]; gcongr; exact val z)
      calc _≤|-(buf.χ₁ z-buf.χ₁ u)*(1+Sf z)|+|buf.χ₁ u*(Sf z-Sf u)| := abs_sub ..
        _≤Kχ*‖z-u‖*(1+B)+1*(B*‖z-u‖) := by
          rw [abs_mul,abs_neg,abs_mul,abs_of_nonneg c.1]
          exact add_le_add (mul_le_mul (lipχ z u) b1 (abs_nonneg _) (by positivity))
            (mul_le_mul c.2 (lip z u) (abs_nonneg _) zero_le_one)
        _=_ := by ring
    change ‖((ν*w.sign*f z-ν*w.sign*f u,0-0):Plane)‖≤K*‖z-u‖
    rw [sub_self,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_zero,max_le_iff,
      ←mul_sub,abs_mul,abs_mul,abs_of_nonneg hn.1,sign,mul_one]
    refine ⟨(mul_le_of_le_one_left (abs_nonneg _) hn.2).trans (b.trans ?_),by positivity⟩
    exact mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _)

/-- Exact integral curves of the completed field on the reference
graph, with a uniform base travel bound. These are values of an ODE
at time t, not the old completed RK time steps. -/
structure ReferenceTimePaths (w : Wing) (ν κ H K : ℝ) (χ Sf : Plane→ℝ)
    (g : Plane→ℝ→Plane) : Prop where
  initial : ∀ z, g z 0=z
  base : ∀ z t, t∈Icc (-2*H) (2*H) →
    HasDerivAt (g z) (completedGraphBase w ν χ Sf (g z t)) t
  normal : ∀ z t, t∈Icc (-2*H) (2*H) →
    HasDerivAt (fun s => Sf (g z s))
      (canonicalCompletedField w ν κ χ Sf (g z t) (Sf (g z t))).2 t
  frozen : ∀ z t, t∈Icc (-2*H) (2*H) → (g z t).2=z.2
  travel : ∀ z t, t∈Icc (-2*H) (2*H) → ‖g z t-z‖≤K*|t|

def referenceTimeMap (Sf : Plane→ℝ) (g : Plane→ℝ→Plane) (h : ℝ) (z : Plane) : State :=
  (g z h,Sf (g z h))

theorem exists_reference_time_paths {w : Wing} {ν κ H K : ℝ} {χ Sf : Plane→ℝ}
    (Hp : 0<H) (K0 : 0≤K) (small : 3*H*K≤1/4)
    (bound : ∀ z, ‖completedGraphBase w ν χ Sf z‖≤K)
    (lip : ∀ z u, ‖completedGraphBase w ν χ Sf z-completedGraphBase w ν χ Sf u‖≤K*‖z-u‖)
    (reg : Differentiable ℝ Sf)
    (tang : ∀ z, χ z≠0 → z.1-ν*z.2+2*z.1*Sf z+ν*Sf z*axisPartial (1,0) Sf z=0) :
    ∃ g : Plane→ℝ→Plane, ReferenceTimePaths w ν κ H K χ Sf g := by
  let V := completedGraphBase w ν χ Sf
  have paths (z : Plane) : ∃ g : ℝ→Plane, g 0=z ∧
      ∀ t∈Icc (-2*H) (2*H), HasDerivAt g (V (g t)) t := by
    obtain ⟨a,a0,ad⟩ := exists_autonomous_ode_solution (V:=fun p => V (z+p)) (q:=(0:Plane))
      (d:=1) (by norm_num) K0 Hp
      (fun p _ => bound _) (fun p q _ _ => by simpa using lip (z+p) (z+q))
      (by norm_num) small
    exact ⟨fun t => z+a t,by simp [a0],fun t ht => (hasDerivAt_const t z).add (ad t ht).2 |>.congr_deriv (by simp)⟩
  choose g g0 gd using paths
  have time0 : (0:ℝ)∈Icc (-2*H) (2*H) := ⟨by linarith,by linarith⟩
  refine ⟨g,⟨g0,gd,?_,?_,?_⟩⟩
  · intro z t ht
    have e := (reg (g z t)).hasFDerivAt.comp_hasDerivAt t (gd z t ht)
    rw [completed_field_graph_tangent tang] 
    exact e
  · intro z t ht
    have h (s : ℝ) (hs : s∈Icc (-2*H) (2*H)) :
        HasDerivAt (fun τ => (g z τ).2) 0 s := by
      have e := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (gd z s hs)
      exact e
    have b := (convex_Icc (-2*H) (2*H)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (h s hs).hasDerivWithinAt)
      (fun _ _ => le_rfl : ∀ _ ∈ Icc (-2*H) (2*H), ‖(0:ℝ)‖≤‖(0:ℝ)‖) time0 ht
    rw [g0,norm_zero,zero_mul,norm_le_zero_iff] at b
    exact sub_eq_zero.mp b
  · intro z t ht
    have b := (convex_Icc (-2*H) (2*H)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (gd z s hs).hasDerivWithinAt) (fun s _ => bound _) time0 ht
    rw [g0,sub_zero,Real.norm_eq_abs] at b
    exact b

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
