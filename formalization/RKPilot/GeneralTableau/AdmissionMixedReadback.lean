module
public import RKPilot.GeneralTableau.AdmissionGraphBounds

/-! Translate the joint graph jets into the literal mixed within
derivatives of StatementA.jetBounds, on both closed faces. The
derivatives are those of the real selected function, with the
order of dx and dL in StatementA left unchanged. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Physical
open scoped ContDiff Topology
noncomputable section

def boundedJointJet (n : ℕ) (B : ℝ) (f : Plane → ℝ) : Prop :=
  ContDiff ℝ (↑n) f ∧ ∀ p k, k≤n → ‖iteratedFDeriv ℝ k f p‖≤B

def axisPartial (d : Plane) (f : Plane → ℝ) (p : Plane) : ℝ :=
  fderiv ℝ f p d

theorem axis_partial_jet {f : Plane → ℝ} {n : ℕ} {B : ℝ} {d : Plane}
    (hd : ‖d‖≤1) (fjet : boundedJointJet (n+1) B f) :
    boundedJointJet n B (axisPartial d f) := by
  let E := ContinuousLinearMap.apply ℝ ℝ d
  have reg : ContDiff ℝ (↑n) (fderiv ℝ f) := fjet.1.fderiv_right (by simp [Nat.cast_add])
  have En : ‖E‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun A => by
    rw [one_mul]; exact (A.le_opNorm d).trans (mul_le_of_le_one_right (norm_nonneg _) hd))
  refine ⟨E.contDiff.comp reg,fun p k hk => ?_⟩
  have b := E.norm_iteratedFDeriv_comp_left (x := p) reg.contDiffAt (by exact_mod_cast hk : (↑k:ℕ∞ω)≤↑n)
  rw [norm_iteratedFDeriv_fderiv] at b
  exact b.trans (((mul_le_mul_of_nonneg_right En (norm_nonneg _)).trans_eq (one_mul _)).trans
    (fjet.2 p (k+1) (by omega)))

def partialDir : Bool → Plane
  | true => (1,0)
  | false => (0,1)

def partialWithin (I Λ : Set ℝ) : Bool → Graph → Graph
  | true => dx I
  | false => dL Λ

theorem partialDir_norm (b : Bool) : ‖partialDir b‖≤1 := by cases b <;> norm_num [partialDir,Prod.norm_def]

theorem derivative_slice_x {g : Graph} {f : Plane → ℝ} {I Λ : Set ℝ} {x L : ℝ}
    (eq : EqOn (Function.uncurry g) f (I ×ˢ Λ)) (hx : x∈I) (hL : L∈Λ)
    (reg : DifferentiableAt ℝ f (x,L)) :
    HasDerivWithinAt (g · L) (axisPartial (1,0) f (x,L)) I x := by
  have d := reg.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x L))
  exact d.hasDerivWithinAt.congr (fun t ht => eq (show (t,L) ∈ I ×ˢ Λ from ⟨ht,hL⟩)) (eq (show (x,L) ∈ I ×ˢ Λ from ⟨hx,hL⟩))

theorem derivative_slice_L {g : Graph} {f : Plane → ℝ} {I Λ : Set ℝ} {x L : ℝ}
    (eq : EqOn (Function.uncurry g) f (I ×ˢ Λ)) (hx : x∈I) (hL : L∈Λ)
    (reg : DifferentiableAt ℝ f (x,L)) :
    HasDerivWithinAt (g x) (axisPartial (0,1) f (x,L)) Λ L := by
  have d := reg.hasFDerivAt.comp_hasDerivAt L ((hasDerivAt_const L x).prodMk (hasDerivAt_id' L))
  exact d.hasDerivWithinAt.congr (fun t ht => eq (show (x,t) ∈ I ×ˢ Λ from ⟨hx,ht⟩)) (eq (show (x,L) ∈ I ×ˢ Λ from ⟨hx,hL⟩))

theorem partial_readback {g : Graph} {f : Plane → ℝ} {I Λ : Set ℝ}
    (uniX : UniqueDiffOn ℝ I) (uniL : UniqueDiffOn ℝ Λ)
    (eq : EqOn (Function.uncurry g) f (I ×ˢ Λ)) (reg : Differentiable ℝ f)
    (b : Bool) :
    EqOn (Function.uncurry (partialWithin I Λ b g)) (axisPartial (partialDir b) f) (I ×ˢ Λ) := by
  rintro ⟨x,L⟩ h
  cases b
  · exact (derivative_slice_L eq h.1 h.2 (reg _)).derivWithin (uniL L h.2)
  · exact (derivative_slice_x eq h.1 h.2 (reg _)).derivWithin (uniX x h.1)

theorem iterated_partial_jet {I Λ : Set ℝ} (uniX : UniqueDiffOn ℝ I) (uniL : UniqueDiffOn ℝ Λ)
    {g : Graph} {f : Plane → ℝ} {B : ℝ} {n : ℕ}
    (eq : EqOn (Function.uncurry g) f (I ×ˢ Λ)) (jet : boundedJointJet n B f)
    (b : Bool) (k : ℕ) (kn : k≤n) :
    ∃ f' : Plane → ℝ, boundedJointJet (n-k) B f' ∧
      EqOn (Function.uncurry ((partialWithin I Λ b)^[k] g)) f' (I ×ˢ Λ) := by
  induction k with
  | zero => simpa only [Nat.sub_zero,Function.iterate_zero,id_eq] using (show
      ∃ f' : Plane → ℝ, boundedJointJet n B f' ∧ EqOn (Function.uncurry g) f' (I ×ˢ Λ) from ⟨f,jet,eq⟩)
  | succ k ih =>
    obtain ⟨F,jF,eF⟩ := ih (by omega)
    have eqn : n-k=(n-(k+1))+1 := by omega
    rw [eqn] at jF
    refine ⟨axisPartial (partialDir b) F,axis_partial_jet (partialDir_norm b) jF,?_⟩
    rw [Function.iterate_succ_apply']
    exact partial_readback uniX uniL eF (jF.1.differentiable (by simp [Nat.cast_add])) b

/-- Every specified mixed derivative, with an explicit value bound and
the actual continuity/differentiability clauses at the interval faces. -/
theorem literal_mixed_bounds {g : Graph} {f : Plane → ℝ} {I Λ : Set ℝ} {B : ℝ}
    {p q n : ℕ} (pq : p+q≤n)
    (uniX : UniqueDiffOn ℝ I) (uniL : UniqueDiffOn ℝ Λ)
    (eq : EqOn (Function.uncurry g) f (I ×ˢ Λ)) (jet : boundedJointJet n B f) :
    jetBounds g I Λ p q (fun _ => B) := by
  intro i hi j hj
  obtain ⟨G,jG,eG⟩ := iterated_partial_jet uniX uniL eq jet false j (by omega)
  change EqOn (Function.uncurry ((dL Λ)^[j] g)) G _ at eG
  obtain ⟨F,jF,eF⟩ := iterated_partial_jet uniX uniL eG jG true i (by omega)
  change EqOn (Function.uncurry (mixed I Λ i j g)) F _ at eF
  refine ⟨jF.1.continuous.continuousOn.congr eF,?_⟩
  intro x hx L hL
  have v := jF.2 (x,L) 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero] at v
  refine ⟨?_,fun ip => ?_,fun _ jq => ?_⟩
  · have same : mixed I Λ i j g x L = F (x,L) := eF (show (x,L)∈I ×ˢ Λ from ⟨hx,hL⟩)
    rw [same]
    exact v
  · have diff := jF.1.differentiable (by exact_mod_cast (show n-j-i≠0 by omega)) (x,L)
    exact (derivative_slice_x eF hx hL diff).differentiableWithinAt
  · have diff := jF.1.differentiable (by exact_mod_cast (show n-j-i≠0 by omega)) (x,L)
    exact (derivative_slice_L eF hx hL diff).differentiableWithinAt

theorem scaled_joint_jet {f : Plane → ℝ} {n : ℕ} {B r : ℝ}
    (jet : boundedJointJet n B f) :
    boundedJointJet n (B*r^2) (fun p => r^2*f p) := by
  refine ⟨contDiff_const.mul jet.1,fun p k hk => ?_⟩
  have e := iteratedFDeriv_const_smul_apply' (a := r^2)
    ((jet.1.of_le (by exact_mod_cast hk : (↑k : ℕ∞ω)≤↑n)).contDiffAt (x := p))
  change ‖iteratedFDeriv ℝ k (fun p => r^2 • f p) p‖≤_
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)]
  exact (mul_le_mul_of_nonneg_left (jet.2 p k hk) (sq_nonneg r)).trans_eq (by ring)

/-- The complete collar inequality of (3.10), not just total order
two and not a regularity assertion with a parameter-dependent bound.
In particular the (4,2) derivative is included. -/
theorem full_collar_mixed {U : Uniform} {φ : ℝ → ℝ} {S : Plane → ℝ} {r B : ℝ}
    (valid : U.valid) (w : Wing) (jet : boundedJointJet 7 B S) :
    jetBounds (fun x L => (φ x+r^2*S (x,L))-φ x) (collar U.δ w) (Icc U.Llo U.Lhi)
      4 2 (fun _ => B*r^2) := by
  apply literal_mixed_bounds (n := 7) (f := fun p => r^2*S p) (by decide)
  · cases w <;> simp only [collar] <;> apply uniqueDiffOn_Icc <;> linarith only [valid.1]
  · exact uniqueDiffOn_Icc valid.2.1
  · intro p hp
    change φ p.1+r^2*S p-φ p.1=r^2*S p
    ring
  · exact scaled_joint_jet jet

end
end RKPilot.SmallStep.CompactFold.AdmissionJets
