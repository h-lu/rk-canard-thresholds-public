module
public import RKPilot.GeneralTableau.MatchedCommonWeightedSecondTime
import all RKPilot.GeneralTableau.MatchedCommonAmbientMap
import all RKPilot.GeneralTableau.MatchedCommonCompletionField
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport

/-! The literal corrected-input cubic coefficient, divided endpoint
and input cutoff at second state order. Keep the extra ν in the
base row. The local Taylor estimates are used on the old physical
agreement buffer, including its closed defect-support boundary. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def affineXYSecondJetBudget (P B A : ℝ) : ℝ :=
  A*(12*B^2+4*(8*P*B+1)*B)

theorem affine_cubic_xy_second_jet {ν a b P B A : ℝ} {Sf : Plane→ℝ} {z : Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (P1 : 1≤P) (hz : |z.1|≤P)
    (B0 : 0≤B) (A0 : 0≤A) (ha : |a|≤A) (hb : |b|≤A)
    (ref : boundedJointJet 6 B Sf) :
    FiniteJetBound 2 (affineXYSecondJetBudget P B A) (affineCubicXY ν a b Sf) z := by
  have f := jet_point (jet_mono' ref (by decide : 2≤6) le_rfl) z
  have x := affine_graph_x_second_jet P1 hz
  have df := jet_point (jet_mono' (axis_partial_jet (n:=5) (d:=(1,0)) (by norm_num [Prod.norm_def]) ref)
    (by decide : 2≤5) le_rfl) z
  have s := (scalar_product_second_jet f f).smul (2*a)
  rw [abs_mul,abs_of_nonneg zero_le_two] at s
  have s' := s.mono le_rfl (show 2*|a| *(4*B*B)≤8*A*B^2 by
    nlinarith only [mul_le_mul_of_nonneg_right ha (show 0≤8*B^2 by positivity)])
  have p := (scalar_product_second_jet x df).smul (2:ℝ)
  rw [abs_of_nonneg zero_le_two] at p
  have a1 := p.add (FiniteJetBound.const (1:ℝ) (C:=1) (by norm_num) 2 z)
  have b1 := (scalar_product_second_jet a1 f).smul b
  have b' := b1.mono le_rfl (show |b| *(4*(2*(4*P*B)+1)*B)≤A*(4*(8*P*B+1)*B) by
    nlinarith only [mul_le_mul_of_nonneg_right hb (show 0≤4*(8*P*B+1)*B by positivity)])
  have y := (scalar_product_second_jet f df).smul (b*ν)
  rw [abs_mul,abs_of_nonneg ν0] at y
  have y' := y.mono le_rfl (show |b| *ν*(4*B*B)≤4*A*B^2 by
    nlinarith only [mul_le_mul hb ν1 ν0 A0 |> fun h=>mul_le_mul_of_nonneg_right h (show 0≤4*B^2 by positivity)])
  have x' := (s'.add b').mono le_rfl (show 8*A*B^2+A*(4*(8*P*B+1)*B)≤affineXYSecondJetBudget P B A by
    unfold affineXYSecondJetBudget
    nlinarith only [mul_nonneg A0 (sq_nonneg B)])
  have y'' := y'.mono le_rfl (show 4*A*B^2≤affineXYSecondJetBudget P B A by
    unfold affineXYSecondJetBudget
    nlinarith only [mul_nonneg A0 (show 0≤8*B^2+4*(8*P*B+1)*B by positivity)])
  refine (x'.prodMk y'').congr_eventuallyEq (Eventually.of_forall fun u=>?_)
  apply Prod.ext
  · dsimp [affineCubicXY,commonCubicX]
    ring
  · dsimp [affineCubicXY,commonCubicY]
    ring

def affineCorrectionCubicSecondBudget (P A Jf M : ℝ) : ℝ :=
  A*((8*P+1)^2+16*Jf)*M

/-- The actual corrected graph is used in the cubic stage coefficient.
Changing it to the R09 reference coefficient costs O(ν h²) in
this second jet, and only after multiplication by h³ can that
difference be absorbed in the fourth-order remainder. -/
theorem corrected_affine_cubic_coefficient_second_jet {ν h P A Jf M a b : ℝ} {Sf V : Plane→ℝ} {z : Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (P1 : 1≤P) (hz : |z.1|≤P)
    (A0 : 0≤A) (Jf0 : 0≤Jf) (M0 : 0≤M) (ha : |a|≤A) (hb : |b|≤A)
    (vj : boundedJointJet 4 M V)
    (f : FiniteJetBound 2 Jf (affineGraphConstant ν (correctedReferenceGraph Sf V ν h)) z)
    (g : FiniteJetBound 2 Jf (affineGraphConstant ν Sf) z)
    (tang : ∀ᶠ u in 𝓝 z,u.1-ν*u.2+2*u.1*Sf u+ν*Sf u*axisPartial (1,0) Sf u=0) :
    let Sc := correctedReferenceGraph Sf V ν h
    FiniteJetBound 2 (ν*h^2*affineCorrectionCubicSecondBudget P A Jf M)
      (fun u=>b • affineGraphLinear ν u (affineGraphLinear ν u (affineGraphConstant ν Sc u))+
        (2*a) • affineGraphQuadratic ν (affineGraphConstant ν Sc u)-ν • affineCubicXY ν a b Sf u) z := by
  let Sc := correctedReferenceGraph Sf V ν h
  let F := affineGraphConstant ν Sc
  let G := affineGraphConstant ν Sf
  let L := affineGraphLinear ν
  let Q := affineGraphQuadratic ν
  let e := ν*h^2
  let B := 8*P+1
  have e0 : 0≤e := by positivity
  have v := jet_point (jet_mono' vj (by decide : 2≤4) le_rfl) z
  have zero : FiniteJetBound 2 M (fun _ : Plane=>(0:ℝ)) z :=
    FiniteJetBound.const _ (by simp; exact M0) 2 z
  have j : FiniteJetBound 2 (e*M) (fun u=>F u-G u) z := by
    have a := (v.neg.prodMk zero).smul e
    rw [abs_of_nonneg e0] at a
    refine a.congr_eventuallyEq (Eventually.of_forall fun u=>?_)
    apply Prod.ext <;> dsimp [F,G,affineGraphConstant,scaledRateConstant,Sc,correctedReferenceGraph,e] <;> ring
  have aa := affine_graph_linear_second_jet ν0 ν1 P1 hz (affine_graph_linear_second_jet ν0 ν1 P1 hz j)
  have bb := affine_graph_quadratic_difference_second_jet ν0 f g j
  have aa' := aa.smul b
  have bb' := bb.smul (2*a)
  rw [abs_mul,abs_of_nonneg zero_le_two] at bb'
  have ρ : |b| *(B*(B*(e*M)))+2*|a| *(4*ν*(e*M)*(Jf+Jf))≤e*affineCorrectionCubicSecondBudget P A Jf M := by
    have a := mul_le_mul_of_nonneg_right hb (show 0≤B*(B*(e*M)) by positivity)
    have b := mul_le_mul_of_nonneg_right ha (show 0≤8*ν*(e*M)*(Jf+Jf) by positivity)
    have c := mul_le_mul_of_nonneg_right ν1 (show 0≤16*A*e*M*Jf by positivity)
    unfold affineCorrectionCubicSecondBudget B at *
    nlinarith only [a,b,c]
  refine ((aa'.add bb').mono le_rfl ρ).congr_eventuallyEq (tang.mono fun u hu=>?_ )
  change b • L u (L u (F u-G u))+(2*a) • (Q (F u)-Q (G u))=
    b • L u (L u (F u))+(2*a) • Q (F u)-ν • affineCubicXY ν a b Sf u
  have r := reference_affine_cubic_coefficient ν a b Sf u hu
  change b • L u (L u (G u))+(2*a) • Q (G u)=_ at r
  rw [←r]
  dsimp only [L]
  rw [affine_graph_linear_sub,affine_graph_linear_sub]
  simp only [smul_sub]
  abel

/-- Combine the actual RK and time cubic expansions, not two
independently selected paths. Their difference has the R09
physical cubic source and O(h⁴ν) second-jet remainder. -/
theorem weighted_affine_cubic_defect_second_jet {n : ℕ} {T : Table n} {ν τ h Cr Cf Cc : ℝ}
    {Sf V : Plane→ℝ} {U W : Plane→Plane} {z : Plane}
    (ν0 : 0≤ν) (_h0 : 0≤h) (h1 : h≤1) (τabs : |τ|=h) (Cc0 : 0≤Cc)
    (rk : FiniteJetBound 2 (ν*Cr*h^4) (fun u=>U u-affineThirdPolynomial ν τ
      (2*Cubic.alpha T+1/3) (Cubic.beta T+1/6) (correctedReferenceGraph Sf V ν h) u) z)
    (ft : FiniteJetBound 2 (ν*Cf*h^4) (fun u=>W u-affineThirdPolynomial ν τ (1/3) (1/6)
      (correctedReferenceGraph Sf V ν h) u) z)
    (coef : FiniteJetBound 2 (ν*h^2*Cc)
      (fun u=>Cubic.beta T • affineGraphLinear ν u (affineGraphLinear ν u
        (affineGraphConstant ν (correctedReferenceGraph Sf V ν h) u))+
        (2*Cubic.alpha T) • affineGraphQuadratic ν (affineGraphConstant ν (correctedReferenceGraph Sf V ν h) u)-
        ν • affineCubicXY ν (Cubic.alpha T) (Cubic.beta T) Sf u) z) :
    FiniteJetBound 2 (ν*(Cr+Cf+Cc)*h^4)
      (fun u=>U u-W u-(ν*τ^3) • affineCubicXY ν (Cubic.alpha T) (Cubic.beta T) Sf u) z := by
  have j := coef.smul (τ^3)
  rw [abs_pow,τabs] at j
  have b := mul_le_mul_of_nonneg_right h1 (show 0≤ν*Cc*h^4 by positivity)
  refine (((rk.sub ft).add j).mono le_rfl (by nlinarith only [b])).congr_eventuallyEq (Eventually.of_forall fun u=>?_)
  unfold affineThirdPolynomial
  simp only [smul_add,smul_sub,smul_smul]
  rw [show τ^3*(Cubic.beta T+1/6)=τ^3*Cubic.beta T+τ^3*(1/6) by ring,
      show τ^3*(2*Cubic.alpha T+1/3)=τ^3*(2*Cubic.alpha T)+τ^3*(1/3) by ring,
      mul_comm (τ^3) ν]
  simp only [add_smul]
  abel


theorem affine_graph_divided_linear_second_jet {ν P J : ℝ} {z : Plane} {f : Plane→Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (P1 : 1≤P) (hz : |z.1|≤P)
    (j : FiniteJetBound 2 J f z) :
    FiniteJetBound 2 ((8*P+1)*J) (fun u=>affineGraphDividedLinear ν u (f u)) z ∧
      FiniteJetBound 2 (ν*J) (fun u=>(affineGraphDividedLinear ν u (f u)).1) z := by
  have J0 := (norm_nonneg _).trans j.value
  have P0 := zero_le_one.trans P1
  have x := affine_graph_x_second_jet P1 hz
  have u := secondJet_fst j
  have v := secondJet_snd j
  have b := u.smul ν
  rw [abs_of_nonneg ν0] at b
  have zero : FiniteJetBound 2 (ν*J) (fun _ : Plane=>(0:ℝ)) z :=
    FiniteJetBound.const _ (by simp; positivity) 2 z
  have base : FiniteJetBound 2 (ν*J) (fun u=>(affineGraphDividedLinear ν u (f u)).1) z := (b.prodMk zero)
  have a := (scalar_product_second_jet x u).smul (2:ℝ)
  rw [abs_of_nonneg zero_le_two] at a
  have c := (v.sub a).mono le_rfl (le_of_eq (by ring : J+2*(4*P*J)=(8*P+1)*J))
  have e : ν*J≤(8*P+1)*J := by
    nlinarith only [mul_le_mul_of_nonneg_right ν1 J0,mul_nonneg P0 J0]
  refine ⟨((base.mono le_rfl e).prodMk c).congr_eventuallyEq (Eventually.of_forall fun u=>?_),base⟩
  apply Prod.ext
  · rfl
  · dsimp [affineGraphDividedLinear,dividedIncrementLinear]; ring

def dividedCubicIncrementSecondBudget (P E Cxy Ju Jv : ℝ) : ℝ :=
  (8*P+1)*E+4*(Cxy+E)*(Ju+Jv)

set_option maxHeartbeats 2500000 in
/-- Conversion of the affine difference to the actual divided
endpoint, with its separate O(h⁴ν²) base remainder. The quadratic
height shift is a product of the difference and both increments. -/
theorem divided_weighted_cubic_increment_second_jet {ν τ h P E Cxy Ju Jv a b : ℝ}
    {Sf S : Plane→ℝ} {U W : Plane→Plane} {z : Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (h0 : 0≤h) (h1 : h≤1) (τabs : |τ|=h)
    (P1 : 1≤P) (hz : |z.1|≤P) (E0 : 0≤E) (Cxy0 : 0≤Cxy) (Ju0 : 0≤Ju) (Jv0 : 0≤Jv)
    (uj : FiniteJetBound 2 (Ju*h) U z) (wj : FiniteJetBound 2 (Jv*h) W z)
    (cj : FiniteJetBound 2 Cxy (affineCubicXY ν a b Sf) z)
    (dj : FiniteJetBound 2 (ν*E*h^4) (fun u=>U u-W u-(ν*τ^3) • affineCubicXY ν a b Sf u) z) :
    let res := fun u=>affineIncrementState ν (u,S u) (U u)-affineIncrementState ν (u,S u) (W u)-
      (ν*τ^3) • affineCubicDivided ν a b Sf u
    FiniteJetBound 2 (ν*dividedCubicIncrementSecondBudget P E Cxy Ju Jv*h^4) res z ∧
    FiniteJetBound 2 (ν^2*E*h^4) (fun u=>(res u).1) z := by
  let L := affineGraphDividedLinear ν
  let X := affineCubicXY ν a b Sf
  let R := fun u=>U u-W u-(ν*τ^3) • X u
  let res := fun u=>affineIncrementState ν (u,S u) (U u)-affineIncrementState ν (u,S u) (W u)-
    (ν*τ^3) • affineCubicDivided ν a b Sf u
  have a := cj.smul (ν*τ^3)
  rw [abs_mul,abs_of_nonneg ν0,abs_pow,τabs] at a
  have d : FiniteJetBound 2 (ν*(Cxy+E)*h^3) (fun u=>U u-W u) z := by
    refine ((dj.add a).mono le_rfl ?_).congr_eventuallyEq (Eventually.of_forall fun u=>?_ )
    · nlinarith only [mul_le_mul_of_nonneg_right h1 (show 0≤ν*E*h^3 by positivity)]
    · dsimp [X]; abel
  have lin := affine_graph_divided_linear_second_jet ν0 ν1 P1 hz dj
  have sq := affine_graph_quadratic_difference_second_jet ν0 uj wj d
  have qj := (secondJet_fst sq).neg
  have z0 : FiniteJetBound 2 (4*ν*(ν*(Cxy+E)*h^3)*(Ju*h+Jv*h)) (fun _ : Plane=>(0:Plane)) z :=
    FiniteJetBound.const _ (by simp; positivity) 2 z
  have quad := z0.prodMk qj
  have le : (8*P+1)*(ν*E*h^4)+4*ν*(ν*(Cxy+E)*h^3)*(Ju*h+Jv*h)≤
      ν*dividedCubicIncrementSecondBudget P E Cxy Ju Jv*h^4 := by
    unfold dividedCubicIncrementSecondBudget
    nlinarith only [mul_le_mul_of_nonneg_right ν1 (show 0≤4*ν*(Cxy+E)*(Ju+Jv)*h^4 by positivity)]
  have id (u : Plane) : res u=L u (R u)+((0:Plane),-(affineGraphQuadratic ν (U u)-affineGraphQuadratic ν (W u)).1) := by
    have a : L u (R u)=L u (U u)-L u (W u)-(ν*τ^3) • L u (X u) := by
      dsimp [R,L]
      rw [affine_graph_divided_linear_sub,affine_graph_divided_linear_sub,affine_graph_divided_linear_smul]
    rw [a]
    dsimp [res,L,X,affineIncrementState,affineCubicDivided,affineGraphDividedLinear,dividedIncrementLinear,
      affineGraphQuadratic,scaledRateQuadratic]
    apply Prod.ext
    · apply Prod.ext <;> dsimp <;> ring
    · dsimp; ring
  refine ⟨((lin.1.add quad).mono le_rfl le).congr_eventuallyEq (Eventually.of_forall fun u=>?_),
    (lin.2.mono le_rfl (le_of_eq (by ring))).congr_eventuallyEq (Eventually.of_forall fun u=>?_)⟩
  · exact (id u).symm
  · change (L u (R u)).1=(res u).1
    rw [id u]
    change (L u (R u)).1=(L u (R u)).1+0
    rw [add_zero]

theorem masked_weighted_cubic_increment_second_jet {ν h τ a b C E Q : ℝ}
    {χ Sf S : Plane→ℝ} {P RK time : State→State}
    (ν0 : 0≤ν) (_h0 : 0≤h) (C0 : 0≤C) (E0 : 0≤E) (Q0 : 0≤Q)
    (cut : boundedJointJet 2 Q χ)
    (identity : ∀ u, P (u,S u)-time (u,S u)=χ u • (RK (u,S u)-time (u,S u)))
    (localJet : ∀ z∈tsupport χ,
      let R := fun u=>RK (u,S u)-time (u,S u)-(ν*τ^3) • affineCubicDivided ν a b Sf u
      FiniteJetBound 2 (ν*C*h^4) R z ∧ FiniteJetBound 2 (ν^2*E*h^4) (fun u=>(R u).1) z) :
    ∀ z,
      let R := fun u=>P (u,S u)-time (u,S u)-(χ u*(ν*τ^3)) • affineCubicDivided ν a b Sf u
      FiniteJetBound 2 (4*Q*ν*C*h^4) R z ∧ FiniteJetBound 2 (4*Q*ν^2*E*h^4) (fun u=>(R u).1) z := by
  intro z
  let R := fun u=>RK (u,S u)-time (u,S u)-(ν*τ^3) • affineCubicDivided ν a b Sf u
  let A := fun u=>P (u,S u)-time (u,S u)-(χ u*(ν*τ^3)) • affineCubicDivided ν a b Sf u
  have eq (u : Plane) : A u=χ u • R u := by
    dsimp [A,R]
    simp only [identity u,smul_sub,smul_smul]
  have base (u : Plane) : (A u).1=χ u • (R u).1 := by rw [eq]; rfl
  by_cases hz : z∈tsupport χ
  · obtain ⟨j,k⟩ := localJet z hz
    have j' := (mask_divided_second_jet (jet_point cut z) j).mono le_rfl (show 4*Q*(ν*C*h^4)≤4*Q*ν*C*h^4 by ring_nf; rfl)
    have k' := (mask_plane_second_jet (jet_point cut z) k).mono le_rfl (show 4*Q*(ν^2*E*h^4)≤4*Q*ν^2*E*h^4 by ring_nf; rfl)
    exact ⟨j'.congr_eventuallyEq (Eventually.of_forall fun u=>(eq u).symm),
      k'.congr_eventuallyEq (Eventually.of_forall fun u=>(base u).symm)⟩
  · have zero := notMem_tsupport_iff_eventuallyEq.mp hz
    have j : FiniteJetBound 2 (4*Q*ν*C*h^4) (fun _ : Plane=>(0:State)) z :=
      FiniteJetBound.const _ (by simp; positivity) 2 z
    have k : FiniteJetBound 2 (4*Q*ν^2*E*h^4) (fun _ : Plane=>(0:Plane)) z :=
      FiniteJetBound.const _ (by simp; positivity) 2 z
    exact ⟨j.congr_eventuallyEq (zero.mono fun u hu=>by change 0=A u; rw [eq,hu]; simp),
      k.congr_eventuallyEq (zero.mono fun u hu=>by change 0=(A u).1; rw [base,hu]; simp)⟩



/-- Use the actual R24 paths, on their admitted open normal strip.
The coarse state second jet of the time increment is used only
to bound the affine readback before the weighted row absorption. -/
theorem ambient_actual_time_increment_second_jet {w : Wing} {ν κ H K γ h A M B : ℝ}
    {χ Sf : Plane→ℝ} {sat : ℝ→ℝ} {g : State→ℝ→State} {refg : Plane→ℝ→Plane}
    (Hp : 0<H) (hh : h∈Icc 0 H) (ν0 : 0≤ν) (K0 : 0≤K) (M1 : 1≤M)
    (small : 12*h*M≤1) (move : h*K≤1/2)
    (sr : boundedJointJet 6 B Sf) (cr : ContDiff ℝ ∞ χ) (strip : ∀ z, |Sf z|≤A)
    (tang : ∀ z, χ z≠0 → z.1-ν*z.2+2*z.1*Sf z+ν*Sf z*axisPartial (1,0) Sf z=0)
    (jet : ∀ p : State, |p.2|≤A+2 → FiniteJetBound 3 M (ambientCompletedRate w ν κ χ Sf id) p)
    (flow : AmbientTimeData w ν κ H K γ χ Sf sat g refg) :
    ∀ t∈Icc 0 h, ∀ p∈normalOpenStrip Sf,
      FiniteJetBound 2 ((2*K+8*M)*t) (fun u=>g u t-u) p := by
  have M0 := zero_le_one.trans M1
  have op : IsOpen (normalOpenStrip Sf) := isOpen_lt
    ((continuous_snd.sub (sr.1.continuous.comp continuous_fst)).abs) continuous_const
  intro t ht p ps
  have tH : t∈Icc 0 H := ⟨ht.1,ht.2.trans hh.2⟩
  rcases eq_or_lt_of_le ht.1 with he|tp
  · subst t
    have z := FiniteJetBound.const (0:State) (by simp : ‖(0:State)‖≤0) 2 p
    exact (z.mono le_rfl (by simp)).congr_eventuallyEq (Eventually.of_forall fun u=>by change 0=g u 0-u; rw [flow.short.initial,sub_self])
  have sm : 12*t*M≤1 := by nlinarith only [mul_le_mul_of_nonneg_right ht.2 M0,small]
  have mv : t*K≤1/2 := (mul_le_mul_of_nonneg_right ht.2 K0).trans move
  have data := ambient_actual_time_hessian_variation tp tH.2 K0 M1 sm mv sr cr strip tang jet flow
  have L : LipschitzOnWith ⟨8*t*M,by positivity⟩ (fderiv ℝ (fun u=>g u t)) (normalOpenStrip Sf) :=
    LipschitzOnWith.of_dist_le_mul fun p ps q qs=>by
      rw [dist_eq_norm,dist_eq_norm]; exact (data.2 p ps q qs).1
  have hess : ‖iteratedFDeriv ℝ 2 (fun u=>g u t) p‖≤8*t*M := by
    rw [←norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]
    exact norm_fderiv_le_of_lipschitzOn ℝ (op.mem_nhds ps) L
  have hd : ‖iteratedFDeriv ℝ 2 (fun u=>g u t-u) p‖≤8*t*M := by
    apply SecondVariation.norm_of_unit (by positivity)
    intro a b ha hb
    change ‖secondVariation (fun u=>g u t-id u) p a b‖≤_
    rw [SecondVariation.sub (data.1 p ps) contDiffAt_id,
      show secondVariation (id:State→State) p a b=0 from
        SecondVariation.linear (ContinuousLinearMap.id ℝ State) p a b,sub_zero]
    exact (SecondVariation.norm_bound hess a b).trans
      ((mul_le_of_le_one_right (show 0≤8*t*M*‖a‖ by positivity) hb).trans
        (mul_le_of_le_one_right (by positivity) ha))
  have j := (ambient_time_increment_jets flow ν0 K0 tH Hp p).1
  have b1 : 2*K*t≤(2*K+8*M)*t := by nlinarith only [show 0≤8*M*t by positivity]
  refine secondJet_of ((data.1 p ps).sub contDiffAt_id) (j.value.trans b1) ?_ ?_
  · rw [←norm_iteratedFDeriv_one]; exact (j.bound 1 le_rfl).trans b1
  · exact hd.trans (by nlinarith only [show 0≤2*K*t by positivity])


theorem scaled_constant_second_jet {ν P : ℝ} {p : State} (ν0 : 0≤ν) (ν1 : ν≤1)
    (P1 : 1≤P) (hp : ‖p‖≤P) :
    FiniteJetBound 2 (2*P) (scaledRateConstant ν) p := by
  have P0 := zero_le_one.trans P1
  have idj : FiniteJetBound 2 P (id : State→State) p :=
    FiniteJetBound.linear (ContinuousLinearMap.id ℝ State) (ContinuousLinearMap.norm_id_le.trans P1) hp 2
  have x := secondJet_fst (secondJet_fst idj)
  have l := secondJet_snd (secondJet_fst idj)
  have v := secondJet_snd idj
  have l' := l.smul ν
  rw [abs_of_nonneg ν0] at l'
  have z := x.sub l'
  have j := (v.neg.mono le_rfl (by linarith only [P0] : P≤2*P)).prodMk
    (z.mono le_rfl (by nlinarith only [mul_le_mul_of_nonneg_right ν1 P0] : P+ν*P≤2*P))
  change FiniteJetBound 2 (2*P) (fun q=>(-q.2,q.1.1-ν*q.1.2)) p
  exact j


def correctedSecondCubicAffineBudget (P Bt Ks B M L A : ℝ) : ℝ :=
  let Af := affineSecondTangencyBudget P B M
  let Jf := 2*P*(L^2+L)
  let Jr := 2*Bt*Ks*(L^2+L)
  let Jt := 2*Ks*(L^2+L)
  weightedStageThirdSecondBudget P Bt Af Jr Jf+
    weightedAffineTimeThirdSecondBudget P Af Jt Jf+
    affineCorrectionCubicSecondBudget P A Jf M

def correctedSecondCubicDividedBudget (P Bt Ks B M L A : ℝ) : ℝ :=
  dividedCubicIncrementSecondBudget P (correctedSecondCubicAffineBudget P Bt Ks B M L A)
    (affineXYSecondJetBudget P B A) (2*Bt*Ks*(L^2+L)) (2*Ks*(L^2+L))

def correctedSecondStepBudget (P Bt Ks B M L A Q : ℝ) : ℝ :=
  4*Q*(correctedSecondCubicDividedBudget P Bt Ks B M L A+
    correctedSecondCubicAffineBudget P Bt Ks B M L A+
    (8*P+1)*affineXYSecondJetBudget P B A+affineXYSecondJetBudget P B A)

set_option maxHeartbeats 9000000 in
/-- The actual fourth-order second joint base jet of the numerical
minus ambient-time increment restricted to the corrected graph,
with its separate ν² base bound. The sole local construction is
an open neighborhood of each point of the closed cutoff support;
the physical sections, maps and stage selector are untouched. -/
theorem actual_corrected_weighted_cubic_increment_second {n : ℕ} {T : Table n} {U : Uniform}
    {w : Wing} {m ν h H κ γ K P Bt Ks B M Mc L A Q strip : ℝ}
    {Sf V : Plane→ℝ} {sat : ℝ→ℝ} {g : State→ℝ→State} {refg : Plane→ℝ→Plane}
    {RK : State→State} (buf : CompletionBuffer U w m)
    (valid : U.valid) (mp : 0<m) (ms : m≤U.δ/512)
    (νp : 0<ν) (ν1 : ν≤1) (Hp : 0<H) (hh : h∈Icc 0 H) (h1 : h≤1)
    (K1 : 1≤K) (P1 : 1≤P) (Bt1 : 1≤Bt) (Ks1 : 1≤Ks) (B0 : 0≤B)
    (M0 : 0≤M) (Mc0 : 0≤Mc) (L1 : 1≤L) (BL : B≤L) (A0 : 0≤A) (Q0 : 0≤Q)
    (move : 4*h*K≤min m (1/32:ℝ)) (small : h*Bt*Ks≤1/4) (smallA : h*Bt*(8*P+1)≤1/2)
    (smallFirst : weightedAffineTimeJetBudget P (correctedTimeDisplacementBudget B M Mc L K)*h≤1)
    (ord : orderTwo T) (row : A06.RowBound T.1 Bt) (wt : ∑ i, |T.2.1 i|≤Bt)
    (ha : |Cubic.alpha T|≤A) (hb : |Cubic.beta T|≤A)
    (rateJet : ∀ p : State, ‖p‖≤P+1 → ∀ u : Plane, ‖u‖≤1 →
      FiniteJetBound 2 Ks (fun a : State×Plane=>scaledStageRate ν a.1 a.2) (p,u))
    (lip : ∀ p q : State, ‖p‖≤P+1 → ‖q‖≤P+1 → ∀ u v : Plane, ‖u‖≤1 → ‖v‖≤1 →
      ‖scaledStageRate ν p u-scaledStageRate ν q v‖≤Ks*max ‖p-q‖ ‖u-v‖)
    (reg : ContDiff ℝ ω (fun a : State×Plane=>scaledStageRate ν a.1 a.2))
    (ref : boundedJointJet 6 B Sf) (vj : boundedJointJet 4 M V)
    (cj : boundedJointJet 5 Mc (completedNormalDamping w ν κ buf.χ₁ Sf))
    (clo : ∀ z, 0≤completedNormalDamping w ν κ buf.χ₁ Sf z)
    (tang : ∀ z, buf.χ₁ z≠0 → z.1-ν*z.2+2*z.1*Sf z+ν*Sf z*axisPartial (1,0) Sf z=0)
    (flow : AmbientTimeData w ν κ H K γ buf.χ₁ Sf sat g refg)
    (sfBound : ∀ z, |Sf z|≤strip)
    (sampleBound : ∀ p∈ambientSample U strip, ‖p‖≤P)
    (sj : ∀ z, FiniteJetBound 2 L (correctedReferenceGraph Sf V ν h) z)
    (ssOpen : ∀ z, (z,correctedReferenceGraph Sf V ν h z)∈normalOpenStrip Sf)
    {Ktime : ℝ} (Ktime0 : 0≤Ktime)
    (timeJet : ∀ t∈Icc 0 h, ∀ p∈normalOpenStrip Sf, FiniteJetBound 2 (Ktime*t) (fun u=>g u t-u) p)
    (sl : ∀ z u, |correctedReferenceGraph Sf V ν h z-correctedReferenceGraph Sf V ν h u|≤L*‖z-u‖)
    (cut : boundedJointJet 2 Q buf.χ₀)
    (anchor : ∀ p : State, |p.2|<strip+2 →
      anchoredDifference buf.χ₀ Sf (localDifference RK (fun q=>g q h)) p=
        maskedDifference buf.χ₀ (localDifference RK (fun q=>g q h)) p)
    (actual : ∀ p∈normalStrip Sf, buf.χ₀ p.1≠0 → RK p=scaledDividedMap T ν (w.sign*h) p) :
    let Sc := correctedReferenceGraph Sf V ν h
    let time := fun p=>g p h
    let map := ambientCommonMap buf.χ₀ Sf RK time
    let R := fun u=>map (u,Sc u)-time (u,Sc u)-
      (buf.χ₀ u*(ν*(w.sign*h)^3)) • affineCubicDivided ν (Cubic.alpha T) (Cubic.beta T) Sf u
    (∀ z∈tsupport buf.χ₀,
      let ξ := w.sign*h
      let Jr := 2*Bt*Ks*(L^2+L)
      let Jt := 2*Ks*(L^2+L)
      let Jf := 2*P*(L^2+L)
      let Af := affineSecondTangencyBudget P B M
      FiniteJetBound 2 (Jr*h) (fun u=>scaledStageOutput T ν ξ (u,Sc u)) z ∧
      FiniteJetBound 2 (ν*weightedStageThirdSecondBudget P Bt Af Jr Jf*h^4)
        (fun u=>scaledStageOutput T ν ξ (u,Sc u)-
          affineThirdPolynomial ν ξ (2*Cubic.alpha T+1/3) (Cubic.beta T+1/6) Sc u) z ∧
      FiniteJetBound 2 (Jt*h) (fun u=>affineTimeReadback ν (u,Sc u) (time (u,Sc u))) z ∧
      FiniteJetBound 2 (ν*weightedAffineTimeThirdSecondBudget P Af Jt Jf*h^4)
        (fun u=>affineTimeReadback ν (u,Sc u) (time (u,Sc u))-
          affineThirdPolynomial ν ξ (1/3) (1/6) Sc u) z) ∧
    ∀ z, FiniteJetBound 2 (ν*(4*Q*correctedSecondCubicDividedBudget P Bt Ks B M L A)*h^4) R z ∧
      FiniteJetBound 2 (ν^2*(4*Q*correctedSecondCubicAffineBudget P Bt Ks B M L A)*h^4) (fun u=>(R u).1) z ∧
      FiniteJetBound 2 (ν*correctedSecondStepBudget P Bt Ks B M L A Q*h^3)
        (fun u=>map (u,Sc u)-time (u,Sc u)) z ∧
      FiniteJetBound 2 (ν^2*correctedSecondStepBudget P Bt Ks B M L A Q*h^3)
        (fun u=>(map (u,Sc u)).1-(time (u,Sc u)).1) z := by
  let Sc := correctedReferenceGraph Sf V ν h
  let lift := fun z : Plane=>(z,Sc z)
  let time := fun p=>g p h
  let map := ambientCommonMap buf.χ₀ Sf RK time
  let σ := w.sign*h
  let F := affineGraphConstant ν Sc
  let Jf := 2*P*(L^2+L)
  let Af := affineSecondTangencyBudget P B M
  let Jr := 2*Bt*Ks*(L^2+L)
  let C := correctedTimeDisplacementBudget B M Mc L K
  let Jt := 2*Ks*(L^2+L)
  let Jfirst := weightedAffineTimeJetBudget P C
  let Cxy := affineXYSecondJetBudget P B A
  let Cr := weightedStageThirdSecondBudget P Bt Af Jr Jf
  let Cf := weightedAffineTimeThirdSecondBudget P Af Jt Jf
  let Cc := affineCorrectionCubicSecondBudget P A Jf M
  let E := Cr+Cf+Cc
  let Cd := dividedCubicIncrementSecondBudget P E Cxy Jr Jt
  have h0 := hh.1
  have K0 := zero_le_one.trans K1
  have P0 := zero_le_one.trans P1
  have Bt0 := zero_le_one.trans Bt1
  have Ks0 := zero_le_one.trans Ks1
  have L0 := zero_le_one.trans L1
  have Jf0 : 0≤Jf := by positivity
  have Af0 : 0≤Af := by unfold Af affineSecondTangencyBudget; positivity
  have Jr0 : 0≤Jr := by positivity
  have C0 : 0≤C := by unfold C correctedTimeDisplacementBudget correctedNormalJetBudget; positivity
  have Jt0 : 0≤Jt := by unfold Jt; positivity
  have Cxy0 : 0≤Cxy := by unfold Cxy affineXYSecondJetBudget; positivity
  have Cr0 : 0≤Cr := by unfold Cr weightedStageThirdSecondBudget weightedStageSecondSecondBudget weightedStageFirstSecondBudget; positivity
  have Cf0 : 0≤Cf := by unfold Cf weightedAffineTimeThirdSecondBudget weightedAffineTimeSecondSecondBudget weightedAffineTimeFirstSecondBudget; positivity
  have Cc0 : 0≤Cc := by unfold Cc affineCorrectionCubicSecondBudget; positivity
  have E0 : 0≤E := by positivity
  have Cd0 : 0≤Cd := by unfold Cd dividedCubicIncrementSecondBudget; positivity
  have sg : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  have σabs : |σ|=h := by dsimp [σ]; rw [abs_mul,sg,one_mul,abs_of_nonneg h0]
  have htime (t : ℝ) (ht : t∈Icc 0 h) : t∈Icc (-(2*H)) (2*H) :=
    ⟨by linarith only [ht.1,Hp],by linarith only [ht.2,hh.2,Hp]⟩
  have sr2 : ContDiff ℝ 2 Sc := contDiff_iff_contDiffAt.mpr fun z=>(sj z).regular
  have sr : ContDiff ℝ 1 Sc := sr2.of_le (by decide)
  have lr : ContDiff ℝ 1 lift := contDiff_id.prodMk sr
  have ss (z : Plane) : (z,Sc z)∈normalStrip Sf := (show |Sc z-Sf z|<1 from ssOpen z).le
  have scd (z : Plane) : ‖fderiv ℝ Sc z‖≤L := by
    rw [←norm_iteratedFDeriv_one]; exact (sj z).bound 1 (by decide)
  have sch (z : Plane) : ‖iteratedFDeriv ℝ 2 Sc z‖≤L := (sj z).bound 2 le_rfl
  have gl (z : Plane) := graph_lift_second_bounds L1 L0 (sj z).regular (scd z) (sch z)
  have fl (z : Plane) := graph_lift_second_bounds L1 L0
    (ref.1.contDiffAt.of_le (by decide : (2:ℕ∞ω)≤6))
    (show ‖fderiv ℝ Sf z‖≤L by rw [←norm_iteratedFDeriv_one]; exact (ref.2 z 1 (by decide)).trans BL)
    (show ‖iteratedFDeriv ℝ 2 Sf z‖≤L from (ref.2 z 2 (by decide)).trans BL)
  have cap (z : Plane) : |Sc z|≤strip+1 := by
    have e := abs_add_le (Sc z-Sf z) (Sf z)
    rw [sub_add_cancel] at e
    have v : |Sc z-Sf z|≤1 := ss z
    linarith only [e,v,sfBound z]
  have disp := corrected_time_weighted_displacement (lam:=0) νp.le Hp hh h1 K0 B0 M0 Mc0 L1 le_rfl
    ref vj cj clo tang flow sr ss sl
  have fj {z : Plane} (pbd : ‖lift z‖≤P) : FiniteJetBound 2 Jf F z :=
    second_jet_comp_derivatives (g:=lift) (f:=scaledRateConstant ν)
      (scaled_constant_second_jet νp.le ν1 P1 pbd) (gl z).1 L1 L0 (gl z).2.1 (gl z).2.2
  have localJet (z : Plane) (hs : z∈tsupport buf.χ₀) :
      let R := fun u=>scaledDividedMap T ν σ (lift u)-time (lift u)-
        (ν*σ^3) • affineCubicDivided ν (Cubic.alpha T) (Cubic.beta T) Sf u
      FiniteJetBound 2 (ν*Cd*h^4) R z ∧ FiniteJetBound 2 (ν^2*E*h^4) (fun u=>(R u).1) z ∧
      (FiniteJetBound 2 (Jr*h) (fun u=>scaledStageOutput T ν σ (lift u)) z ∧
        FiniteJetBound 2 (ν*Cr*h^4) (fun u=>scaledStageOutput T ν σ (lift u)-
          affineThirdPolynomial ν σ (2*Cubic.alpha T+1/3) (Cubic.beta T+1/6) Sc u) z ∧
        FiniteJetBound 2 (Jt*h) (fun u=>affineTimeReadback ν (lift u) (time (lift u))) z ∧
        FiniteJetBound 2 (ν*Cf*h^4) (fun u=>affineTimeReadback ν (lift u) (time (lift u))-
          affineThirdPolynomial ν σ (1/3) (1/6) Sc u) z) ∧
      FiniteJetBound 2 Cxy (affineCubicXY ν (Cubic.alpha T) (Cubic.beta T) Sf) z := by
    let b := min m (1/32:ℝ)
    have bp : 0<b := lt_min mp (by norm_num)
    have closed := defect_tsupport_subset buf hs
    have mem : lift z∈ambientSample U strip := defect_base_in_sample valid ms closed ((cap z).trans_lt (by linarith))
    have mf : (z,Sf z)∈ambientSample U strip := defect_base_in_sample valid ms closed ((sfBound z).trans_lt (by linarith))
    have op : IsOpen (lift ⁻¹' ambientSample U strip) := (ambient_sample_open U strip).preimage lr.continuous
    obtain ⟨e,ep,sub⟩ := Metric.isOpen_iff.mp op z mem
    let ε := min e (b/4)
    have εp : 0<ε := lt_min ep (by positivity)
    have εe : ε≤e := min_le_left ..
    have εb : ε≤b/4 := min_le_right ..
    let O := ball z ε
    have zm : z∈O := mem_ball_self εp
    have pm (u : Plane) (hu : u∈O) : lift u∈ambientSample U strip := sub (ball_subset_ball εe hu)
    have pb (u : Plane) (hu : u∈O) : ‖lift u‖≤P := sampleBound _ (pm u hu)
    have xb (u : Plane) (hu : u∈O) : |u.1|≤P := (norm_fst_le u).trans ((norm_fst_le (lift u)).trans (pb u hu))
    obtain ⟨v,hv,vd⟩ := Metric.mem_closure_iff.mp hs (b/4) (by positivity)
    have vz : ‖z-v‖<b/4 := by rwa [dist_eq_norm] at vd
    have nz : buf.χ₀ v≠0 := hv
    have buffer (u : Plane) (hu : u∈O) (t : ℝ) (ht : t∈Icc 0 h) :
        buf.χ₁ (g (lift u) t).1=1 := by
      apply buf.buffer v nz
      have tr := flow.baseTravel (lift u) t (htime t ht)
      rw [abs_of_nonneg ht.1] at tr
      have trb : ‖(g (lift u) t).1-u‖≤h*K := tr.trans (by
        have a := mul_le_mul ν1 ht.2 ht.1 zero_le_one
        nlinarith only [mul_le_mul_of_nonneg_right a K0])
      have ud : ‖u-z‖<ε := by
        change u∈ball z ε at hu
        simpa only [mem_ball,dist_eq_norm] using hu
      have hb : h*K≤b/4 := by linarith only [move]
      calc
        ‖(g (lift u) t).1-v‖=‖((g (lift u) t).1-u)+((u-z)+(z-v))‖ := by congr 1; abel
        _≤‖(g (lift u) t).1-u‖+‖(u-z)+(z-v)‖ := norm_add_le ..
        _≤h*K+(ε+b/4) := add_le_add trb ((norm_add_le ..).trans (add_le_add ud.le vz.le))
        _≤b := by linarith only [hb,εb,bp]
    have tn (u : Plane) (hu : u∈O) : ∀ᶠ y in 𝓝 u, y.1-ν*y.2+2*y.1*Sf y+ν*Sf y*axisPartial (1,0) Sf y=0 :=
      (show ∀ᶠ y in 𝓝 u,y∈O from isOpen_ball.mem_nhds hu).mono fun y hy=>by
        have a := buffer y hy 0 ⟨le_rfl,h0⟩
        rw [flow.short.initial] at a
        exact tang y (by change buf.χ₁ (lift y).1≠0; rw [a]; norm_num)
    have timeRate (u : Plane) (hu : u∈O) (t : ℝ) (ht : t∈Icc 0 h) :
        HasDerivAt (g (lift u)) (w.sign • localDividedRate ν (g (lift u) t)) t := by
      apply (flow.exactRate (lift u) (ss u) t (htime t ht)).congr_deriv
      unfold dividedAmbientRate canonicalCompletedField localDividedRate
      rw [buffer u hu t ht]
      apply Prod.ext
      · apply Prod.ext
        · dsimp; ring
        · simp
      · dsimp; ring
    have fj' : FiniteJetBound 2 Jf (affineGraphConstant ν Sf) z :=
      second_jet_comp_derivatives (g:=fun z : Plane=>(z,Sf z)) (f:=scaledRateConstant ν)
        (scaled_constant_second_jet νp.le ν1 P1 (sampleBound _ mf)) (fl z).1 L1 L0 (fl z).2.1 (fl z).2.2
    have aj (u : Plane) (hu : u∈O) := corrected_affine_tangent_second_jet νp.le ν1
      (pow_le_one₀ h0 h1) P1 (xb u hu) B0 M0 ref vj (tn u hu)
    have rk := weighted_affine_scaled_stage_cubic_second (T:=T) νp.le ν1 P1 Bt1 Ks1 L1 Jf0 Af0
      (σabs ▸ h1) (σabs ▸ small) (σabs ▸ smallA) ord row wt rateJet lip reg
      (sj z).regular (scd z) (sch z) (pb z zm) (fj (pb z zm)) (aj z zm)
    have rk' : FiniteJetBound 2 (Jr*h) (fun u=>scaledStageOutput T ν σ (lift u)) z ∧
        FiniteJetBound 2 (ν*Cr*h^4) (fun u=>scaledStageOutput T ν σ (lift u)-
          affineThirdPolynomial ν σ (2*Cubic.alpha T+1/3) (Cubic.beta T+1/6) Sc u) z := by
      simpa only [σabs,Jr,Cr] using rk
    have first (t : ℝ) (ht : t∈Icc 0 h) (u : Plane) (hu : u∈O) :=
      affine_readback_first_jet νp ν1 ht.1 (ht.2.trans h1) P1 C0 (xb u hu) (disp t ht u)
    have bounded : ∃ M', ∀ t∈Icc 0 h, ∀ u∈O, FiniteJetBound 2 M'
        (fun a=>affineTimeReadback ν (a,Sc a) (g (a,Sc a) t)) u := by
      let D := Ktime*(L^2+L)
      have D0 : 0≤D := by unfold D; positivity
      refine ⟨D+D/ν+8*P*(D/ν)+4*ν*(D/ν)^2,?_⟩
      intro t ht u hu
      have j := second_jet_comp_derivatives (timeJet t ht (lift u) (ssOpen u))
        (gl u).1 L1 L0 (gl u).2.1 (gl u).2.2
      have d : FiniteJetBound 2 D (fun a=>g (a,Sc a) t-(a,Sc a)) u :=
        j.mono le_rfl (by unfold D; nlinarith only [
          mul_le_mul_of_nonneg_right (ht.2.trans h1) Ktime0 |> fun a=>
          mul_le_mul_of_nonneg_right a (show 0≤L^2+L by positivity)])
      exact affine_readback_bounded_second_jet νp ν1 P1 D0 (xb u hu) d
    have smU : h*Ks≤1/2 := by
      have e := mul_le_mul_of_nonneg_right Bt1 (show 0≤h*Ks by positivity)
      nlinarith only [small,e]
    have smA : h*(8*P+1)≤1/2 := by
      have e := mul_le_mul_of_nonneg_right Bt1 (show 0≤h*(8*P+1) by positivity)
      nlinarith only [smallA,e]
    have ft := weighted_affine_time_cubic_second (O:=O) νp ν1 h0 h1 P1 Ks1 L1
      (by change 0≤Jfirst; unfold Jfirst weightedAffineTimeJetBudget; positivity) Jf0 Af0 smU smA smallFirst
      isOpen_ball (convex_ball z ε) pb
      (fun u _=>⟨(sj u).regular,scd u,sch u⟩) rateJet flow.short.initial timeRate
      (fun u _ t ht=>flow.frozen (lift u) t (htime t ht)) first bounded
      (fun u hu=>fj (pb u hu)) aj z zm
    have coef := corrected_affine_cubic_coefficient_second_jet νp.le ν1 P1 (xb z zm) A0 Jf0 M0 ha hb vj (fj (pb z zm)) fj' (tn z zm)
    have dj := weighted_affine_cubic_defect_second_jet (T:=T) νp.le h0 h1 σabs Cc0 rk'.2 ft.2 coef
    have xy := affine_cubic_xy_second_jet νp.le ν1 P1 (xb z zm) B0 A0 ha hb ref
    have j := divided_weighted_cubic_increment_second_jet νp.le ν1 h0 h1 σabs P1 (xb z zm) E0 Cxy0 Jr0 Jt0
      rk'.1 ft.1 xy dj (S:=Sc)
    have fe (u : Plane) : time (lift u)=affineIncrementState ν (lift u) (affineTimeReadback ν (lift u) (time (lift u))) :=
      affine_time_divided_readback νp (flow.frozen (lift u) h (htime h ⟨h0,le_rfl⟩))
    have eq (u : Plane) : affineIncrementState ν (lift u) (scaledStageOutput T ν σ (lift u))-
        affineIncrementState ν (lift u) (affineTimeReadback ν (lift u) (time (lift u)))-
        (ν*σ^3) • affineCubicDivided ν (Cubic.alpha T) (Cubic.beta T) Sf u =
        scaledDividedMap T ν σ (lift u)-time (lift u)-(ν*σ^3) • affineCubicDivided ν (Cubic.alpha T) (Cubic.beta T) Sf u := by
      rw [←fe u]
      rfl
    exact ⟨j.1.congr_eventuallyEq (Eventually.of_forall eq),
      j.2.congr_eventuallyEq (Eventually.of_forall fun u=>congrArg Prod.fst (eq u)),
      ⟨rk'.1,rk'.2,ft.1,ft.2⟩,xy⟩
  have id (u : Plane) : map (lift u)-time (lift u)=buf.χ₀ u • (scaledDividedMap T ν σ (lift u)-time (lift u)) := by
    unfold map ambientCommonMap commonMap
    rw [anchor (lift u) ((cap u).trans_lt (by linarith))]
    change time (lift u)+buf.χ₀ u • (RK (lift u)-time (lift u))-time (lift u)=_
    by_cases hz : buf.χ₀ u=0
    · simp [hz]
    · rw [actual (lift u) (ss u) hz]; abel
  have j := masked_weighted_cubic_increment_second_jet (ν:=ν) (h:=h) (τ:=σ) (S:=Sc)
    νp.le h0 Cd0 E0 Q0 cut id (fun z hz=>⟨(localJet z hz).1,(localJet z hz).2.1⟩)
  let lead := fun u=> (buf.χ₀ u*(ν*σ^3)) • affineCubicDivided ν (Cubic.alpha T) (Cubic.beta T) Sf u
  have leading (z : Plane) : FiniteJetBound 2 (ν*4*Q*(8*P+1)*Cxy*h^3) lead z ∧
      FiniteJetBound 2 (ν^2*4*Q*Cxy*h^3) (fun u=>(lead u).1) z := by
    by_cases hs : z∈tsupport buf.χ₀
    · have mem : lift z∈ambientSample U strip := defect_base_in_sample valid ms (defect_tsupport_subset buf hs) ((cap z).trans_lt (by linarith))
      have xb : |z.1|≤P := (norm_fst_le z).trans ((norm_fst_le (lift z)).trans (sampleBound _ mem))
      have l := affine_graph_divided_linear_second_jet νp.le ν1 P1 xb (localJet z hs).2.2.2
      have a := (mask_divided_second_jet (jet_point cut z) l.1).smul (ν*σ^3)
      have b := (mask_plane_second_jet (jet_point cut z) l.2).smul (ν*σ^3)
      rw [abs_mul,abs_of_nonneg νp.le,abs_pow,σabs] at a b
      refine ⟨(a.mono le_rfl (le_of_eq (by ring))).congr_eventuallyEq (Eventually.of_forall fun u=>?_), 
        (b.mono le_rfl (le_of_eq (by ring))).congr_eventuallyEq (Eventually.of_forall fun u=>?_)⟩
      · simp only [lead,affineCubicDivided,smul_smul,mul_comm (ν*σ^3)]
      · change (ν*σ^3) • (buf.χ₀ u • (affineCubicDivided ν (Cubic.alpha T) (Cubic.beta T) Sf u).1)=(lead u).1
        simp only [lead,smul_smul,mul_comm (ν*σ^3)]
        rfl
    · have ze := notMem_tsupport_iff_eventuallyEq.mp hs
      have a : FiniteJetBound 2 (ν*4*Q*(8*P+1)*Cxy*h^3) (fun _ : Plane=>(0:State)) z :=
        FiniteJetBound.const _ (by simp; positivity) 2 z
      have b : FiniteJetBound 2 (ν^2*4*Q*Cxy*h^3) (fun _ : Plane=>(0:Plane)) z :=
        FiniteJetBound.const _ (by simp; positivity) 2 z
      exact ⟨a.congr_eventuallyEq (ze.mono fun u hu=>by change 0=lead u; simp [lead,show buf.χ₀ u=0 from hu]),
        b.congr_eventuallyEq (ze.mono fun u hu=>by change 0=(lead u).1; simp [lead,show buf.χ₀ u=0 from hu])⟩
  let Jstep := correctedSecondStepBudget P Bt Ks B M L A Q
  have Js : Jstep=4*Q*(Cd+E+(8*P+1)*Cxy+Cxy) := by
    unfold Jstep correctedSecondStepBudget Cd correctedSecondCubicDividedBudget correctedSecondCubicAffineBudget E Cr Cf Cc Jf Af Jr Jt Cxy
    rfl
  dsimp only
  refine ⟨fun z hz=>(localJet z hz).2.2.1,?_⟩
  intro z
  have a := (j z).1
  have b := (j z).2
  have a' : FiniteJetBound 2 (ν*(4*Q*correctedSecondCubicDividedBudget P Bt Ks B M L A)*h^4)
      (fun u=>map (u,Sc u)-time (u,Sc u)-lead u) z :=
    a.mono le_rfl (le_of_eq (by unfold Cd correctedSecondCubicDividedBudget correctedSecondCubicAffineBudget E Cr Cf Cc Jf Af Jr Jt Cxy; ring))
  have b' : FiniteJetBound 2 (ν^2*(4*Q*correctedSecondCubicAffineBudget P Bt Ks B M L A)*h^4)
      (fun u=>(map (u,Sc u)-time (u,Sc u)-lead u).1) z :=
    b.mono le_rfl (le_of_eq (by unfold correctedSecondCubicAffineBudget E Cr Cf Cc Jf Af Jr Jt; ring))
  have c := (a.add (leading z).1)
  have d := (b.add (leading z).2)
  have J0 : 0≤Jstep := by rw [Js]; positivity
  refine ⟨a',b',(c.mono le_rfl ?_).congr_eventuallyEq (Eventually.of_forall fun u=> by dsimp [lead]; abel),
    (d.mono le_rfl ?_).congr_eventuallyEq (Eventually.of_forall fun u=>by dsimp [lead]; abel)⟩
  · rw [show correctedSecondStepBudget P Bt Ks B M L A Q=Jstep from rfl,Js]
    have e := mul_le_mul_of_nonneg_right h1 (show 0≤4*Q*ν*Cd*h^3 by positivity)
    nlinarith only [e,show 0≤4*Q*ν*h^3*(E+Cxy) by positivity]
  · rw [show correctedSecondStepBudget P Bt Ks B M L A Q=Jstep from rfl,Js]
    have e := mul_le_mul_of_nonneg_right h1 (show 0≤4*Q*ν^2*E*h^3 by positivity)
    nlinarith only [e,show 0≤4*Q*ν^2*h^3*(Cd+(8*P+1)*Cxy) by positivity]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
