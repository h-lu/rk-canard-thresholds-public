module
public import RKPilot.GeneralTableau.MatchedCommonDifferentiatedTarget

/-! Exact first-derivative comparison with the already constructed
fixed graph. It names the same-input fibre derivative variation;
no second derivative of the unknown fixed graph is used. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def correctedFibreDerivativeVariation (P : State→State) (S Sc : Plane→ℝ) (s : Plane) : ℝ :=
  ‖fderiv ℝ (relativeNormalOutput Sc P) (s,S s)-
    fderiv ℝ (relativeNormalOutput Sc P) (s,Sc s)‖

/-- The derivative of the corrected-normal output on a vertical
input uses the actual numerical vertical column and the actual
candidate slope at its output base. -/
theorem corrected_normal_vertical_column {P : State→State} {Sc : Plane→ℝ} {p : State}
    {L m k : ℝ} (L0 : 0≤L) (dp : DifferentiableAt ℝ P p)
    (sr : ContDiff ℝ 1 Sc) (slope : ‖fderiv ℝ Sc (P p).1‖≤L)
    (vcol : |(verticalColumn P p).2|≤m) (bcol : ‖(verticalColumn P p).1‖≤k) :
    |fderiv ℝ (relativeNormalOutput Sc P) p verticalUnit|≤m+L*k := by
  have ds := dp.hasFDerivAt
  have dc := (sr.differentiable (by decide) (P p).1).hasFDerivAt.comp p ds.fst
  have d := ds.snd.fun_sub dc
  have eq : fderiv ℝ (relativeNormalOutput Sc P) p verticalUnit=
      (verticalColumn P p).2-fderiv ℝ Sc (P p).1 (verticalColumn P p).1 := by
    have e : HasFDerivAt (relativeNormalOutput Sc P)
      ((ContinuousLinearMap.snd ℝ Plane ℝ).comp (fderiv ℝ P p)-
        (fderiv ℝ Sc (P p).1).comp ((ContinuousLinearMap.fst ℝ Plane ℝ).comp (fderiv ℝ P p))) p := d
    rw [e.fderiv]
    rfl
  rw [eq]
  exact (abs_sub ..).trans (add_le_add vcol
    (((fderiv ℝ Sc (P p).1).le_of_opNorm_le slope _).trans (mul_le_mul_of_nonneg_left bcol L0)))

set_option maxHeartbeats 2200000 in
/-- Exact inverse-aligned first-derivative recurrence. The candidate
residual in this inequality is evaluated at the *same input*
as the fixed graph, before aligning by the candidate inverse. -/
theorem actual_corrected_slope_recurrence {P : State→State} {S Sc : Plane→ℝ} {σ : Plane→Plane}
    {L β q : ℝ} (L1 : 1≤L) (βp : 0<β)
    (sr : ContDiff ℝ 1 S) (cr : ContDiff ℝ 1 Sc)
    (cl : ∀ z u, |Sc z-Sc u|≤L*‖z-u‖)
    (pr : ∀ s, DifferentiableAt ℝ P (s,S s))
    (pc : ∀ s, DifferentiableAt ℝ P (s,Sc s))
    (ir : ContDiff ℝ 1 σ) (inv : ∀ z, β*‖fderiv ℝ σ z‖≤1)
    (back : ∀ z, P (σ z,S (σ z))=(z,S z))
    (vert : ∀ s, |fderiv ℝ (relativeNormalOutput Sc P) (s,S s) verticalUnit|≤q) :
    let E := fun z=>S z-Sc z
    let pre := fun s=>relativeNormalOutput Sc P (s,Sc s)
    ∀ z, β*‖fderiv ℝ E z‖≤q*‖fderiv ℝ E (σ z)‖+
      ‖fderiv ℝ pre (σ z)‖+L*correctedFibreDerivativeVariation P S Sc (σ z) := by
  let E := fun z=>S z-Sc z
  let pre := fun s=>relativeNormalOutput Sc P (s,Sc s)
  let F := relativeNormalOutput Sc P
  let liftS := fun s : Plane=>(s,S s)
  let liftC := fun s : Plane=>(s,Sc s)
  have lr : LipschitzWith ⟨L,zero_le_one.trans L1⟩ liftC :=
    LipschitzWith.of_dist_le_mul fun z u=>by rw [dist_eq_norm,dist_eq_norm]; exact numerical_graph_lift_lip L1 cl z u
  have gp (s : Plane) : ‖graphPlane (fderiv ℝ Sc s)‖≤L := by
    have d : HasFDerivAt liftC (graphPlane (fderiv ℝ Sc s)) s :=
      (hasFDerivAt_id s).prodMk (cr.differentiable (by decide) s).hasFDerivAt
    rw [←d.fderiv]
    exact norm_fderiv_le_of_lipschitz ℝ lr
  have reg (p : State) (dp : DifferentiableAt ℝ P p) : DifferentiableAt ℝ F p :=
    dp.snd.sub ((cr.differentiable (by decide) (P p).1).comp p dp.fst)
  change ∀ z, β*‖fderiv ℝ E z‖≤q*‖fderiv ℝ E (σ z)‖+‖fderiv ℝ pre (σ z)‖+
    L*correctedFibreDerivativeVariation P S Sc (σ z)
  intro z
  let s := σ z
  let A := fderiv ℝ F (liftS s)
  let B := fderiv ℝ F (liftC s)
  let DS := graphPlane (fderiv ℝ S s)
  let DC := graphPlane (fderiv ℝ Sc s)
  let J := fderiv ℝ E s
  have jEq : J=fderiv ℝ S s-fderiv ℝ Sc s :=
    ((sr.differentiable (by decide) s).hasFDerivAt.fun_sub
      (cr.differentiable (by decide) s).hasFDerivAt).fderiv
  have dlS : HasFDerivAt liftS DS s :=
    (hasFDerivAt_id s).prodMk (sr.differentiable (by decide) s).hasFDerivAt
  have dlC : HasFDerivAt liftC DC s :=
    (hasFDerivAt_id s).prodMk (cr.differentiable (by decide) s).hasFDerivAt
  have dF : HasFDerivAt F A (liftS s) := (reg _ (pr s)).hasFDerivAt
  have dG : HasFDerivAt F B (liftC s) := (reg _ (pc s)).hasFDerivAt
  have dS : HasFDerivAt (fun u=>F (liftS u)) (A.comp DS) s := dF.comp s dlS
  have dC : HasFDerivAt pre (B.comp DC) s := dG.comp s dlC
  have dE : HasFDerivAt E ((A.comp DS).comp (fderiv ℝ σ z)) z := by
    refine (dS.comp z (ir.differentiable (by decide) z).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun u=>?_ )
    change E u=F (liftS (σ u))
    dsimp [F,liftS,relativeNormalOutput,E]
    rw [back u]
  have blocks : A.comp DS=B.comp DC+(A-B).comp DC+(A verticalUnit) • J := by
    apply ContinuousLinearMap.ext
    intro v
    have e : DS v=DC v+(J v) • verticalUnit := by
      apply Prod.ext
      · change v=v+(J v) • (0:Plane)
        rw [smul_zero,add_zero]
      · have jv := congrArg (fun f : Plane→L[ℝ] ℝ=>f v) jEq
        change J v=fderiv ℝ S s v-fderiv ℝ Sc s v at jv
        change fderiv ℝ S s v=fderiv ℝ Sc s v+(J v)*1
        linarith only [jv] 
    change A (DS v)=B (DC v)+(A-B) (DC v)+(A verticalUnit) * J v
    rw [e,map_add,map_smul,smul_eq_mul]
    change A (DC v)+J v*A verticalUnit=B (DC v)+(A (DC v)-B (DC v))+A verticalUnit*J v
    ring
  have b1 : ‖(A-B).comp DC‖≤L*correctedFibreDerivativeVariation P S Sc s :=
    (ContinuousLinearMap.opNorm_comp_le ..).trans
      ((mul_le_mul_of_nonneg_left (gp s) (norm_nonneg (A-B))).trans_eq (mul_comm _ _))
  have b2 : ‖(A verticalUnit) • J‖≤q*‖J‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (vert s) (norm_nonneg _)
  have b3 : ‖A.comp DS‖≤q*‖J‖+‖fderiv ℝ pre s‖+L*correctedFibreDerivativeVariation P S Sc s := by
    rw [blocks,←dC.fderiv]
    exact ((norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)).trans
      ((add_le_add (add_le_add le_rfl b1) b2).trans_eq (by ring))
  rw [dE.fderiv]
  calc
    _≤β*(‖A.comp DS‖*‖fderiv ℝ σ z‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ..) βp.le
    _=‖A.comp DS‖*(β*‖fderiv ℝ σ z‖) := by ring
    _≤‖A.comp DS‖ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (inv z) (norm_nonneg (A.comp DS))
    _≤_ := b3

/-- Read the candidate's prealigned residual at its own numerical
target, not at the fixed graph's target at that input. -/
theorem corrected_prealigned_residual_readback {P : State→State} {Sc : Plane→ℝ} {τ : Plane→Plane}
    (left : Function.LeftInverse τ (numericalGraphBase P Sc)) :
    (fun s=>relativeNormalOutput Sc P (s,Sc s))=
      (fun z=>numericalGraphHeight P Sc τ z-Sc z) ∘ numericalGraphBase P Sc := by
  funext s
  have eq := left s
  change τ (P (s,Sc s)).1=s at eq
  unfold relativeNormalOutput numericalGraphHeight numericalGraphBase
  change (P (s,Sc s)).2-Sc (P (s,Sc s)).1=
    (P (τ (P (s,Sc s)).1,Sc (τ (P (s,Sc s)).1))).2-Sc (P (s,Sc s)).1
  rw [eq]

/-- The derivative of the prealigned candidate residual evaluates
the aligned residual derivative at the candidate's own numerical
target. Its chain-rule factor retains the ν-small base increment. -/
theorem corrected_prealigned_derivative_bound {P : State→State} {Sc : Plane→ℝ} {τ : Plane→Plane}
    {z : Plane} {C L : ℝ} (L1 : 1≤L)
    (sr : ContDiff ℝ 1 Sc) (sl : ∀ x y, |Sc x-Sc y|≤L*‖x-y‖)
    (left : Function.LeftInverse τ (numericalGraphBase P Sc))
    (bj : FiniteJetBound 1 C (fun p=>(P p).1-p.1) (z,Sc z))
    (dr : DifferentiableAt ℝ (fun u=>numericalGraphHeight P Sc τ u-Sc u) (numericalGraphBase P Sc z)) :
    ‖fderiv ℝ (fun s=>relativeNormalOutput Sc P (s,Sc s)) z‖≤
      (1+C*L)*‖fderiv ℝ (fun u=>numericalGraphHeight P Sc τ u-Sc u) (numericalGraphBase P Sc z)‖ := by
  let T := numericalGraphBase P Sc
  let res := fun u=>numericalGraphHeight P Sc τ u-Sc u
  have j : FiniteJetBound 1 (C*L) (fun u=>T u-u) z := graph_restricted_first_jet L1 sr sl bj
  have d : HasFDerivAt T (fderiv ℝ (fun u=>T u-u) z+ContinuousLinearMap.id ℝ Plane) z :=
    ((j.regular.differentiableAt (by decide)).hasFDerivAt.fun_add (hasFDerivAt_id z)).congr_of_eventuallyEq
      (Eventually.of_forall fun u=>show T u=T u-u+u by abel)
  have bd : ‖fderiv ℝ T z‖≤1+C*L := by
    have b : ‖fderiv ℝ (fun u=>T u-u) z‖≤C*L := by
      rw [←norm_iteratedFDeriv_one]; exact j.bound 1 le_rfl
    rw [d.fderiv]
    exact (norm_add_le ..).trans ((add_le_add b ContinuousLinearMap.norm_id_le).trans_eq (add_comm _ _))
  have dd := dr.hasFDerivAt.comp z d.differentiableAt.hasFDerivAt
  rw [corrected_prealigned_residual_readback left]
  change ‖fderiv ℝ (res ∘ T) z‖≤_
  rw [dd.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans
    ((mul_le_mul_of_nonneg_left bd (norm_nonneg (fderiv ℝ res (T z)))).trans_eq (mul_comm _ _))

/-- At a common target, the physical residual is exactly ν times
the divided residual, including its first joint base derivative.
No derivative of an unmatched target abscissa is discarded. -/
theorem physical_corrected_residual_first_jet {P : State→State} {Sc : Plane→ℝ} {τ : Plane→Plane}
    (φ : ℝ→ℝ) {ν C : ℝ} (ν0 : 0≤ν) {z : Plane}
    (j : FiniteJetBound 1 C (fun u=>numericalGraphHeight P Sc τ u-Sc u) z) :
    FiniteJetBound 1 (ν*C)
      (fun u=>(liftHeight φ ν u.1 (numericalGraphHeight P Sc τ u)).2-(liftHeight φ ν u.1 (Sc u)).2) z := by
  have b := j.smul ν
  rw [abs_of_nonneg ν0] at b
  refine b.congr_eventuallyEq (Eventually.of_forall fun u=>?_)
  change ν*(numericalGraphHeight P Sc τ u-Sc u)=
    φ u.1+ν*numericalGraphHeight P Sc τ u-(φ u.1+ν*Sc u)
  ring

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
