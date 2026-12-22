module
public import RKPilot.GeneralTableau.ReferenceRateJets
public import RKPilot.GeneralTableau.InnerReference

/-! Higher derivatives of the physical critical curve, without a loss at the fold. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.ReferenceJets
open Set Filter Metric Physical
open scoped ContDiff Topology
noncomputable section

abbrev RateArgs := Plane × Plane
abbrev RateJacobian := RateArgs →L[ℝ] Plane

/-- A physical partial of the fast rate is a linear reading of its Jacobian. -/
def rateColumn (v : RateArgs) : RateJacobian →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ Plane v)

@[simp] theorem rateColumn_apply (v : RateArgs) (A : RateJacobian) :
    rateColumn v A = (A v).1 := rfl

theorem rateColumn_norm {v : RateArgs} (hv : ‖v‖ ≤ 1) :
    ‖rateColumn v‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul,rateColumn_apply]
  exact (norm_fst_le _).trans ((A.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv))

variable {ρ : Radii} {J : Data ρ} {φ : ℝ → ℝ}

/-- Identify all three physical parameter/transverse partials in the
reference formula with linear columns of the physical-rate Jacobian. -/
theorem reference_columns {x : ℝ} (reg : DifferentiableAt ℝ (physicalRates J) (criticalPoint φ x)) :
    let A := fderiv ℝ (physicalRates J) (criticalPoint φ x)
    deriv (fun ε => (parts J ε 0 (x,φ x)).1) 0 = rateColumn (0,(1,0)) A ∧
    deriv (fun l => (parts J 0 l (x,φ x)).1) 0 = rateColumn (0,(0,1)) A ∧
    InnerReference.transverse J φ x = rateColumn ((0,1),0) A := by
  let p : Plane := (x,φ x)
  have df := reg.hasFDerivAt
  have axis (v : RateArgs) (f : ℝ → RateArgs) (t : ℝ)
      (line : HasDerivAt f v t) (pt : f t = criticalPoint φ x) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (df.comp_hasDerivAt_of_eq t line pt.symm)
  exact ⟨(axis _ _ _ ((hasDerivAt_const 0 p).prodMk
      ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 (0:ℝ)))) rfl).deriv,
    (axis _ _ _ ((hasDerivAt_const 0 p).prodMk
      ((hasDerivAt_const 0 (0:ℝ)).prodMk (hasDerivAt_id' 0))) rfl).deriv,
    (axis _ _ _ (((hasDerivAt_const (φ x) x).prodMk (hasDerivAt_id' (φ x))).prodMk
      (hasDerivAt_const _ (0:Plane))) rfl).deriv⟩

/-- The germ of the critical equation determines the derivative of phi
by division only by the nondegenerate transverse derivative. -/
theorem critical_deriv_formula {x : ℝ}
    (curve : DifferentiableAt ℝ φ x)
    (reg : DifferentiableAt ℝ (physicalRates J) (criticalPoint φ x))
    (root : (fun s => (parts J 0 0 (s,φ s)).1) =ᶠ[𝓝 x] fun _ => 0)
    (vertical : rateColumn ((0,1),0) (fderiv ℝ (physicalRates J) (criticalPoint φ x)) ≠ 0) :
    deriv φ x = -rateColumn ((1,0),0) (fderiv ℝ (physicalRates J) (criticalPoint φ x)) /
      rateColumn ((0,1),0) (fderiv ℝ (physicalRates J) (criticalPoint φ x)) := by
  let A := fderiv ℝ (physicalRates J) (criticalPoint φ x)
  have dc : HasDerivAt (criticalPoint φ) ((1,deriv φ x),0) x :=
    ((hasDerivAt_id' x).prodMk curve.hasDerivAt).prodMk (hasDerivAt_const x (0:Plane))
  have dr := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x
    (reg.hasFDerivAt.comp_hasDerivAt x dc)
  have law : (A ((1,deriv φ x),0)).1 = 0 :=
    dr.unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq root)
  rw [show (((1,deriv φ x),0):RateArgs) = ((1,0),0)+deriv φ x • (((0,1),0):RateArgs) by
    ext <;> simp, map_add,map_smul,Prod.fst_add,Prod.smul_fst,smul_eq_mul] at law
  change deriv φ x = -(A ((1,0),0)).1/(A ((0,1),0)).1
  apply (eq_div_iff vertical).mpr
  change deriv φ x * (A ((0,1),0)).1 = -(A ((1,0),0)).1
  linarith only [law]

/-- The critical state and zero parameter coordinates carry the same bound
as the scalar curve once the coordinate itself is in the physical box. -/
theorem critical_point_jet {x C : ℝ} {n : ℕ} (c1 : 1 ≤ C) (hx : |x| ≤ C)
    (j : JetBound (𝕜 := ℝ) n C φ x) :
    JetBound (𝕜 := ℝ) n C (criticalPoint φ) x :=
  ((JetBound.real_id c1 hx n).prodMk j).prodMk
    (JetBound.const (0:Plane) (by simpa using zero_le_one.trans c1) n x)

/-- The ratio operation has a uniform jet bound on every bounded set with
a fixed margin from its singular denominator. -/
private theorem uniform_negative_ratio (n : ℕ) {C : ℝ} (c1 : 1 ≤ C) :
    ∃ D ≥ (1:ℝ), ∀ (f g : ℝ → ℝ) x,
      JetBound (𝕜 := ℝ) n C f x → JetBound (𝕜 := ℝ) n C g x → 1/2 ≤ |g x| →
      JetBound (𝕜 := ℝ) n D (fun s => -f s/g s) x := by
  let op := fun p : Plane => -p.1/p.2
  let K := closedBall (0:Plane) C ∩ {p : Plane | 1/2 ≤ |p.2|}
  have kc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_snd.abs)
  obtain ⟨M,m1,opJet⟩ := compact_jet_bound (𝕜 := ℝ) (f := op) kc
    (fun p hp => contDiffAt_fst.neg.div contDiffAt_snd (by
      have b : 1/2 ≤ |p.2| := hp.2
      exact abs_pos.mp (by linarith only [b]))) n
  refine ⟨max 1 ((n.factorial : ℝ)*M*C^n),le_max_left ..,?_⟩
  intro f g x jf jg den
  have pair := jf.prodMk jg
  have inside : (f x,g x) ∈ K :=
    ⟨mem_closedBall_zero_iff.mpr pair.value,den⟩
  exact ((opJet _ inside).comp (f := fun s => (f s,g s)) (x := x) pair c1).mono le_rfl (le_max_right ..)

/-- Uniform critical-curve jets follow by induction on order from the
critical equation and the rate jets. In the inductive step the derivative
of phi equals the ratio of two first rate columns along the curve.
Only previously bounded curve jets occur on the right. -/
theorem uniform_critical_jets {G : Set (Data ρ)} {ψ : Data ρ → ℝ → ℝ} {δ D : ℝ}
    (curve : ∀ J ∈ G, ∀ x, |x| < δ →
      ContDiffAt ℝ ω (ψ J) x ∧ ‖criticalPoint (ψ J) x‖ ≤ 1 ∧ (parts J 0 0 (x,ψ J x)).1 = 0)
    (vertical : ∀ J ∈ G, ∀ x, |x| < δ →
      1/2 ≤ |rateColumn ((0,1),0) (fderiv ℝ (physicalRates J) (criticalPoint (ψ J) x))|)
    (n : ℕ)
    (field : ∀ J ∈ G, ∀ x, |x| < δ →
      JetBound (𝕜 := ℝ) n D (physicalRates J) (criticalPoint (ψ J) x)) :
    ∃ C ≥ (1:ℝ), ∀ J ∈ G, ∀ x, |x| < δ → JetBound (𝕜 := ℝ) n C (ψ J) x := by
  induction n with
  | zero =>
    refine ⟨1,le_rfl,fun J hj x hx => ⟨(curve J hj x hx).1,?_⟩⟩
    intro k hk
    have eq : k = 0 := by omega
    rw [eq,norm_iteratedFDeriv_zero]
    exact (norm_snd_le _).trans ((norm_fst_le (criticalPoint (ψ J) x)).trans (curve J hj x hx).2.1)
  | succ n ih =>
    obtain ⟨C,c1,old⟩ := ih (fun J hj x hx => (field J hj x hx).mono (by omega) le_rfl)
    let A := max 1 ((n.factorial : ℝ)*D*C^n)
    have a1 : 1 ≤ A := le_max_left ..
    obtain ⟨B,b1,ratio⟩ := uniform_negative_ratio n a1
    refine ⟨max C B,c1.trans (le_max_left ..),fun J hj x hx => ⟨(curve J hj x hx).1,?_⟩⟩
    let φ := ψ J
    let jac := fderiv ℝ (physicalRates J) ∘ criticalPoint φ
    have pointJet : JetBound (𝕜 := ℝ) n C (criticalPoint φ) x :=
      critical_point_jet c1 ((norm_fst_le ((x,φ x):Plane)).trans
        ((norm_fst_le (criticalPoint φ x)).trans ((curve J hj x hx).2.1.trans c1))) (old J hj x hx)
    have jacJet : JetBound (𝕜 := ℝ) n A jac x :=
      (((field J hj x hx).fderiv).comp pointJet c1).mono le_rfl (le_max_right ..)
    have fx := jacJet.map (rateColumn ((1,0),0))
      (rateColumn_norm (by norm_num [Prod.norm_def]))
    have fy := jacJet.map (rateColumn ((0,1),0))
      (rateColumn_norm (by norm_num [Prod.norm_def]))
    have rj := ratio _ _ x fx fy (vertical J hj x hx)
    have relation : deriv φ =ᶠ[𝓝 x] fun s => -(rateColumn ((1,0),0) ∘ jac) s/(rateColumn ((0,1),0) ∘ jac) s := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with s hs
      apply critical_deriv_formula ((curve J hj s hs).1.differentiableAt (by decide))
        ((field J hj s hs).regular.differentiableAt (by decide))
      · filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hs] with t ht
        exact (curve J hj t ht).2.2
      · exact abs_pos.mp (by linarith only [vertical J hj s hs])
    have dj := rj.congr relation
    intro k hk
    cases k with
    | zero => exact ((old J hj x hx).bound 0 (Nat.zero_le _)).trans (le_max_left ..)
    | succ k =>
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ',← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact (dj.bound k (by omega)).trans (le_max_right ..)

end
end RKPilot.SmallStep.CompactFold.ReferenceJets
