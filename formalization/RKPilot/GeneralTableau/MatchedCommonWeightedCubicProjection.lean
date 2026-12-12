module
public import RKPilot.GeneralTableau.MatchedCommonWeightedCubicIncrement
import all RKPilot.GeneralTableau.MatchedCommonAmbientMap

/-! The weighted cubic increment in the divided chart is
projected along the actual displaced base. The inverse is
then applied only after moving the cubic source to the
actual numerical target. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

/-- Multiplication by the literal defect cutoff, including its
derivative on the support boundary. Outside the closed support
no germ of the local RK solver is required. -/
theorem masked_weighted_cubic_increment_jet {ν h τ a b C E Q : ℝ}
    {χ Sf S : Plane→ℝ} {P RK time : State→State}
    (ν0 : 0≤ν) (_h0 : 0≤h) (C0 : 0≤C) (E0 : 0≤E) (Q0 : 0≤Q)
    (cut : boundedJointJet 1 Q χ)
    (identity : ∀ u, P (u,S u)-time (u,S u)=χ u • (RK (u,S u)-time (u,S u)))
    (localJet : ∀ z∈tsupport χ,
      let R := fun u=>RK (u,S u)-time (u,S u)-(ν*τ^3) • affineCubicDivided ν a b Sf u
      FiniteJetBound 1 (ν*C*h^4) R z ∧ FiniteJetBound 1 (ν^2*E*h^4) (fun u=>(R u).1) z) :
    ∀ z,
      let R := fun u=>P (u,S u)-time (u,S u)-(χ u*(ν*τ^3)) • affineCubicDivided ν a b Sf u
      FiniteJetBound 1 (2*Q*ν*C*h^4) R z ∧ FiniteJetBound 1 (2*Q*ν^2*E*h^4) (fun u=>(R u).1) z := by
  intro z
  let R := fun u=>RK (u,S u)-time (u,S u)-(ν*τ^3) • affineCubicDivided ν a b Sf u
  let A := fun u=>P (u,S u)-time (u,S u)-(χ u*(ν*τ^3)) • affineCubicDivided ν a b Sf u
  have eq (u : Plane) : A u=χ u • R u := by
    dsimp [A,R]
    simp only [identity u,smul_sub,smul_smul]
  have base (u : Plane) : (A u).1=χ u • (R u).1 := by rw [eq]; rfl
  by_cases hz : z∈tsupport χ
  · obtain ⟨j,k⟩ := localJet z hz
    have j' := (mask_first_jet (jet_point cut z) j).mono le_rfl (show 2*Q*(ν*C*h^4)≤2*Q*ν*C*h^4 by ring_nf; rfl)
    have k' := (mask_first_jet (jet_point cut z) k).mono le_rfl (show 2*Q*(ν^2*E*h^4)≤2*Q*ν^2*E*h^4 by ring_nf; rfl)
    exact ⟨j'.congr_eventuallyEq (Eventually.of_forall fun u=>(eq u).symm),
      k'.congr_eventuallyEq (Eventually.of_forall fun u=>(base u).symm)⟩
  · have zero := notMem_tsupport_iff_eventuallyEq.mp hz
    have j : FiniteJetBound 1 (2*Q*ν*C*h^4) (fun _ : Plane=>(0:State)) z :=
      FiniteJetBound.const _ (by simp; positivity) 1 z
    have k : FiniteJetBound 1 (2*Q*ν^2*E*h^4) (fun _ : Plane=>(0:Plane)) z :=
      FiniteJetBound.const _ (by simp; positivity) 1 z
    exact ⟨j.congr_eventuallyEq (zero.mono fun u hu=>by change 0=A u; rw [eq,hu]; simp),
      k.congr_eventuallyEq (zero.mono fun u hu=>by change 0=(A u).1; rw [base,hu]; simp)⟩

set_option maxHeartbeats 3000000 in
/-- Projection of the horizontal cubic increment through the
reference graph. The interpolation between the actual two
outputs retains the second derivative of Sf and the mixed
base derivative of its x derivative. -/
theorem weighted_reference_projection_remainder {ν h B Cd K L : ℝ}
    {Sf : Plane→ℝ} {T Z : Plane→Plane}
    (ν0 : 0≤ν) (h0 : 0≤h) (h1 : h≤1) (B0 : 0≤B) (Cd0 : 0≤Cd)
    (K0 : 0≤K) (L1 : 1≤L)
    (ref : boundedJointJet 6 B Sf)
    (tr : ContDiff ℝ 1 T) (zr : ContDiff ℝ 1 Z)
    (frozen : ∀ z,(T z).2=(Z z).2)
    (zinc : ∀ z, FiniteJetBound 1 (2*ν*K*h*L) (fun u=>Z u-u) z)
    (tz : ∀ z, FiniteJetBound 1 (ν*Cd*h^3*L) (fun u=>T u-Z u) z) :
    ∀ z, FiniteJetBound 1 (4*B*ν^2*Cd*h^4*L^2*(2*K+Cd))
      (fun u=>Sf (T u)-Sf (Z u)-((T u).1-(Z u).1)*axisPartial (1,0) Sf u) z := by
  let f := axisPartial (1,0) Sf
  let W := fun t : ℝ=>fun u=>Z u+t • (T u-Z u)
  let dx := fun u=>(T u).1-(Z u).1
  let C := ν*h*L*(2*K+Cd)
  let R := fun t u=>Sf (W t u)-Sf (Z u)-t*dx u*f u
  let A := fun t u=>dx u*(f (W t u)-f u)
  have L0 := zero_le_one.trans L1
  have sr : ContDiff ℝ 1 Sf := ref.1.of_le (by decide)
  have fj := axis_partial_jet (n:=5) (d:=(1,0)) (by norm_num [Prod.norm_def]) ref
  have fr : ContDiff ℝ 1 f := fj.1.of_le (by decide)
  have wr (t : ℝ) : ContDiff ℝ 1 (W t) := zr.add ((tr.sub zr).const_smul t)
  have dxr : ContDiff ℝ 1 dx := tr.fst.sub zr.fst
  have winc (t : ℝ) (ht : t∈Icc 0 1) (z : Plane) : FiniteJetBound 1 C (fun u=>W t u-u) z := by
    have j := (tz z).smul t
    rw [abs_of_nonneg ht.1] at j
    have a := mul_le_mul_of_nonneg_right ht.2 (show 0≤ν*Cd*h^3*L by positivity)
    have h3 : h^3≤h := by nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg h),mul_le_mul_of_nonneg_right h1 h0]
    have b := mul_le_mul_of_nonneg_right h3 (show 0≤ν*Cd*L by positivity)
    refine (((zinc z).add j).mono le_rfl ?_).congr_eventuallyEq (Eventually.of_forall fun u=>?_ )
    · dsimp [C]; nlinarith only [a,b]
    · dsimp [W]; abel
  have j (z t : _) (ht : t∈Icc 0 1) : FiniteJetBound 1 (4*B*ν^2*Cd*h^4*L^2*(2*K+Cd)) (A t) z := by
    have a := two_jet_scalar_base_difference (F:=id) B0 zero_le_one (jet_mono' fj (by decide : 2≤5) le_rfl)
      (wr t).contDiffAt contDiffAt_id (by rw [fderiv_id]; exact ContinuousLinearMap.norm_id_le) (winc t ht z)
    have b : FiniteJetBound 1 (ν*Cd*h^3*L) dx z := firstJet_fst (tz z)
    exact (scalar_product_first_jet b a).mono le_rfl (le_of_eq (by dsimp [C]; ring))
  have der (z : Plane) (t : ℝ) : HasDerivAt (fun s=>R s z) (A t z) t := by
    have hd : HasDerivAt (fun s=>W s z) (T z-Z z) t :=
      by simpa only [one_smul, id_eq] using (((hasDerivAt_id t).smul_const (T z-Z z)).const_add (Z z))
    have e := (sr.differentiable (by decide) (W t z)).hasFDerivAt.comp_hasDerivAt t hd
    have eq : T z-Z z=(dx z,0) := by apply Prod.ext <;> simp [dx,frozen]
    have p : fderiv ℝ Sf (W t z) (T z-Z z)=dx z*f (W t z) := by
      rw [eq,show (dx z,(0:ℝ))=dx z • ((1,0):Plane) by simp]
      rw [map_smul,smul_eq_mul]
      rfl
    rw [p] at e
    have e' := (e.sub_const (Sf (Z z))).sub (((hasDerivAt_id t).mul_const (dx z)).mul_const (f z))
    exact e'.congr_deriv (by dsimp [A]; ring)
  have r := time_integrate_base_first_jet (R:=R) (A:=A) (h:=1) (by positivity) zero_le_one
    (fun z=>by simp [R,W]) (fun z t _=>der z t) j
    (((sr.comp (wr 1)).sub (sr.comp zr)).sub ((contDiff_const.mul dxr).mul fr))
  intro z
  refine ((r z).mono le_rfl (le_of_eq (mul_one _))).congr_eventuallyEq (Eventually.of_forall fun u=>?_ )
  simp [R,W,dx,f]

def weightedTargetCubicBudget (B D Cd K L MR C E : ℝ) : ℝ :=
  2*(C+2*B*E+4*B*Cd*L^2*(2*K+Cd)+2*MR*D*L)

set_option maxHeartbeats 3000000 in
/-- A sharp first jet of the corrected cubic defect at the actual
numerical target. The two base maps are not interchanged: first
project their difference and then move the source through the
numerical base and its actual inverse. -/
theorem aligned_weighted_cubic_projection {ν h a b B D Cd K L MR C E : ℝ} {w : Wing}
    {χ Sf V : Plane→ℝ} {P time : State→State} {τ : Plane→Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (h0 : 0≤h) (h1 : h≤1)
    (B0 : 0≤B) (D0 : 0≤D) (Cd0 : 0≤Cd) (K0 : 0≤K) (L1 : 1≤L)
    (MR0 : 0≤MR) (_C0 : 0≤C) (E0 : 0≤E)
    (ref : boundedJointJet 6 B Sf)
    (rj : boundedJointJet 5 MR (commonCubicSource w ν a b χ Sf))
    (ir : ContDiff ℝ 1 τ) (il : ∀ z u, ‖τ z-τ u‖≤2*‖z-u‖)
    (right : Function.RightInverse τ (numericalGraphBase P (correctedReferenceGraph Sf V ν h)))
    (frozen : ∀ z, let p := (z,correctedReferenceGraph Sf V ν h z); (P p).1.2=(time p).1.2)
    (tinc : ∀ z, FiniteJetBound 1 (ν*D*h*L) (fun u=>(P (u,correctedReferenceGraph Sf V ν h u)).1-u) z)
    (zinc : ∀ z, FiniteJetBound 1 (2*ν*K*h*L) (fun u=>(time (u,correctedReferenceGraph Sf V ν h u)).1-u) z)
    (tz : ∀ z, FiniteJetBound 1 (ν*Cd*h^3*L) (fun u=>(P (u,correctedReferenceGraph Sf V ν h u)).1-
      (time (u,correctedReferenceGraph Sf V ν h u)).1) z)
    (weighted : ∀ z,
      let Sc := correctedReferenceGraph Sf V ν h
      let R := fun u=>P (u,Sc u)-time (u,Sc u)-(χ u*(ν*(w.sign*h)^3)) • affineCubicDivided ν a b Sf u
      FiniteJetBound 1 (ν*C*h^4) R z ∧ FiniteJetBound 1 (ν^2*E*h^4) (fun u=>(R u).1) z) :
    ∀ z, FiniteJetBound 1 (weightedTargetCubicBudget B D Cd K L MR C E*h^4*ν)
      (correctedTargetCubicDefectResidual Sf V (commonCubicSource w ν a b χ Sf) P time ν h τ) z := by
  let Sc := correctedReferenceGraph Sf V ν h
  let T := numericalGraphBase P Sc
  let Z := fun u=>(time (u,Sc u)).1
  let R3 := commonCubicSource w ν a b χ Sf
  let f := axisPartial (1,0) Sf
  let d := fun u=>relativeNormalDefect Sf P time (u,Sc u)
  let R := fun u=>P (u,Sc u)-time (u,Sc u)-(χ u*(ν*(w.sign*h)^3)) • affineCubicDivided ν a b Sf u
  let W := fun u=>Sf (T u)-Sf (Z u)-((T u).1-(Z u).1)*f u
  let budget := C+2*B*E+4*B*Cd*L^2*(2*K+Cd)+2*MR*D*L
  have tr : ContDiff ℝ 1 T := contDiff_iff_contDiffAt.mpr fun z=>
    ((tinc z).regular.add contDiffAt_id).congr_of_eventuallyEq
      (Eventually.of_forall fun u=>show T u=T u-u+u by abel)
  have zr : ContDiff ℝ 1 Z := contDiff_iff_contDiffAt.mpr fun z=>
    ((zinc z).regular.add contDiffAt_id).congr_of_eventuallyEq
      (Eventually.of_forall fun u=>show Z u=Z u-u+u by abel)
  have pr := weighted_reference_projection_remainder ν0 h0 h1 B0 Cd0 K0 L1 ref tr zr frozen zinc tz
  have fj := jet_mono' (axis_partial_jet (n:=5) (d:=(1,0)) (by norm_num [Prod.norm_def]) ref)
    (by decide : 1≤5) le_rfl
  have Rshift (z : Plane) : FiniteJetBound 1 (2*MR*(ν*D*h*L)) (fun u=>R3 (T u)-R3 u) z  := by
    have j := two_jet_scalar_base_difference (F:=id) MR0 zero_le_one (jet_mono' rj (by decide : 2≤5) le_rfl)
      tr.contDiffAt contDiffAt_id (by rw [fderiv_id]; exact ContinuousLinearMap.norm_id_le) (tinc z)
    exact j.mono le_rfl (by ring_nf; rfl)
  let pre := fun u=>d u-ν*h^3*R3 (T u)
  have preJet (z : Plane) : FiniteJetBound 1 (budget*h^4*ν) pre z := by
    have v : FiniteJetBound 1 (ν*C*h^4) (fun u=>(R u).2) z := firstJet_snd (weighted z).1
    have x : FiniteJetBound 1 (ν^2*E*h^4) (fun u=>(R u).1.1) z := firstJet_fst (weighted z).2
    have lin := scalar_product_first_jet (jet_point fj z) x
    have p : FiniteJetBound 1 (4*B*ν^2*Cd*h^4*L^2*(2*K+Cd)) W z := pr z
    have s := (Rshift z).smul (ν*h^3)
    rw [abs_of_nonneg (show 0≤ν*h^3 by positivity)] at s
    -- The x error and the projection error each carry an extra ν.
    -- Keep the product-jet factor two in the x error.
    have b := mul_le_mul_of_nonneg_right ν1 (show 0≤2*B*ν*E*h^4 by positivity)
    have c := mul_le_mul_of_nonneg_right ν1 (show 0≤4*B*ν*Cd*h^4*L^2*(2*K+Cd) by positivity)
    have e := mul_le_mul_of_nonneg_right ν1 (show 0≤2*MR*D*L*h^4*ν by positivity)
    refine ((((v.sub lin).sub p).sub s).mono le_rfl ?_).congr_eventuallyEq (Eventually.of_forall fun u=>?_ )
    · dsimp [budget]; nlinarith only [b,c,e]
    · dsimp [pre,d,R,T,Z,W,R3,f,relativeNormalDefect,relativeNormalOutput,numericalGraphBase,
        affineCubicDivided,affineGraphDividedLinear,dividedIncrementLinear,affineCubicXY,commonCubicSource]
      ring
  have pl : boundedJointJet 1 (budget*h^4*ν) pre :=
    ⟨contDiff_iff_contDiffAt.mpr fun z=>(preJet z).regular,fun z k hk=>(preJet z).bound k hk⟩
  have ilip : LipschitzWith 2 τ := LipschitzWith.of_dist_le_mul fun z u=>by
    rw [dist_eq_norm,dist_eq_norm]; exact il z u
  intro z
  have j := scalar_over_base_jet (z:=z) (by norm_num : (1:ℝ)≤2) pl ir.contDiffAt (norm_fderiv_le_of_lipschitz ℝ ilip)
  refine (j.mono le_rfl (le_of_eq (by dsimp [budget,weightedTargetCubicBudget]; ring))).congr_eventuallyEq
    (Eventually.of_forall fun u=>?_ )
  change d (τ u)-ν*h^3*R3 (T (τ u))=_
  rw [show T (τ u)=u from right u]
  rfl

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
