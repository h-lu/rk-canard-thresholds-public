module
public import RKPilot.GeneralTableau.MatchedCommonWeightedTimeCubic
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport

/-! Identify the differentiated affine cubic coefficient with the
literal R09 source, including the perturbation from the reference
to the corrected graph. Return to the divided chart with the
separate ν-small base increment. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def affineCubicXY (ν a b : ℝ) (Sf : Plane→ℝ) (z : Plane) : Plane :=
  (commonCubicX a b Sf z,commonCubicY ν b Sf z)

theorem reference_affine_cubic_coefficient (ν a b : ℝ) (Sf : Plane→ℝ) (z : Plane)
    (tang : z.1-ν*z.2+2*z.1*Sf z+ν*Sf z*axisPartial (1,0) Sf z=0) :
    b • affineGraphLinear ν z (affineGraphLinear ν z (affineGraphConstant ν Sf z))+
      (2*a) • affineGraphQuadratic ν (affineGraphConstant ν Sf z)=ν • affineCubicXY ν a b Sf z := by
  have eq : affineGraphLinear ν z (affineGraphConstant ν Sf z)=
      (ν*Sf z*axisPartial (1,0) Sf z,-ν*Sf z) := by
    apply Prod.ext
    · dsimp [affineGraphLinear,affineGraphConstant,scaledRateLinear,scaledRateConstant]
      linear_combination -tang
    · dsimp [affineGraphLinear,affineGraphConstant,scaledRateLinear,scaledRateConstant]
      ring
  rw [eq]
  apply Prod.ext <;> dsimp [affineGraphLinear,affineGraphConstant,scaledRateLinear,scaledRateConstant,
    affineGraphQuadratic,scaledRateQuadratic,affineCubicXY,commonCubicX,commonCubicY] <;> ring

def affineXYJetBudget (P B A : ℝ) : ℝ :=
  A*(6*B^2+2*(4*P*B+1)*B)

theorem affine_cubic_xy_first_jet {ν a b P B A : ℝ} {Sf : Plane→ℝ} {z : Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (P1 : 1≤P) (hz : |z.1|≤P)
    (B0 : 0≤B) (A0 : 0≤A) (ha : |a|≤A) (hb : |b|≤A)
    (ref : boundedJointJet 6 B Sf) :
    FiniteJetBound 1 (affineXYJetBudget P B A) (affineCubicXY ν a b Sf) z := by
  have f := jet_point (jet_mono' ref (by decide : 1≤6) le_rfl) z
  have x := affine_graph_x_first_jet P1 hz
  have df := jet_point (jet_mono' (axis_partial_jet (n:=5) (d:=(1,0)) (by norm_num [Prod.norm_def]) ref)
    (by decide : 1≤5) le_rfl) z
  have s := (scalar_product_first_jet f f).smul (2*a)
  rw [abs_mul,abs_of_nonneg zero_le_two] at s
  have s' := s.mono le_rfl (show 2*|a| *(2*B*B)≤4*A*B^2 by
    nlinarith only [mul_le_mul_of_nonneg_right ha (show 0≤4*B^2 by positivity)])
  have p := (scalar_product_first_jet x df).smul (2:ℝ)
  rw [abs_of_nonneg zero_le_two] at p
  have a1 := p.add (FiniteJetBound.const (1:ℝ) (C:=1) (by norm_num) 1 z)
  have b1 := (scalar_product_first_jet a1 f).smul b
  have b' := b1.mono le_rfl (show |b| *(2*(2*(2*P*B)+1)*B)≤A*(2*(4*P*B+1)*B) by
    nlinarith only [mul_le_mul_of_nonneg_right hb (show 0≤2*(4*P*B+1)*B by positivity)])
  have y := (scalar_product_first_jet f df).smul (b*ν)
  rw [abs_mul,abs_of_nonneg ν0] at y
  have y' := y.mono le_rfl (show |b| *ν*(2*B*B)≤2*A*B^2 by
    nlinarith only [mul_le_mul hb ν1 ν0 A0 |> fun h=>mul_le_mul_of_nonneg_right h (show 0≤2*B^2 by positivity)])
  have x' := (s'.add b').mono le_rfl (show 4*A*B^2+A*(2*(4*P*B+1)*B)≤affineXYJetBudget P B A by
    unfold affineXYJetBudget
    nlinarith only [mul_nonneg A0 (sq_nonneg B)])
  have y'' := y'.mono le_rfl (show 2*A*B^2≤affineXYJetBudget P B A by
    unfold affineXYJetBudget
    nlinarith only [mul_nonneg A0 (show 0≤4*B^2+2*(4*P*B+1)*B by positivity)])
  refine (x'.prodMk y'').congr_eventuallyEq (Eventually.of_forall fun u=>?_)
  apply Prod.ext
  · dsimp [affineCubicXY,commonCubicX]
    ring
  · dsimp [affineCubicXY,commonCubicY]
    ring

def affineCorrectionCubicBudget (P A Jf M : ℝ) : ℝ :=
  A*((4*P+1)^2+8*Jf)*M

/-- The actual corrected graph is used in the cubic stage coefficient.
Changing it to the R09 reference coefficient costs O(ν h²) in
this first jet, and only after multiplication by h³ can that
difference be absorbed in the fourth-order remainder. -/
theorem corrected_affine_cubic_coefficient_jet {ν h P A Jf M a b : ℝ} {Sf V : Plane→ℝ} {z : Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (P1 : 1≤P) (hz : |z.1|≤P)
    (A0 : 0≤A) (Jf0 : 0≤Jf) (M0 : 0≤M) (ha : |a|≤A) (hb : |b|≤A)
    (vj : boundedJointJet 4 M V)
    (f : FiniteJetBound 1 Jf (affineGraphConstant ν (correctedReferenceGraph Sf V ν h)) z)
    (g : FiniteJetBound 1 Jf (affineGraphConstant ν Sf) z)
    (tang : ∀ᶠ u in 𝓝 z,u.1-ν*u.2+2*u.1*Sf u+ν*Sf u*axisPartial (1,0) Sf u=0) :
    let Sc := correctedReferenceGraph Sf V ν h
    FiniteJetBound 1 (ν*h^2*affineCorrectionCubicBudget P A Jf M)
      (fun u=>b • affineGraphLinear ν u (affineGraphLinear ν u (affineGraphConstant ν Sc u))+
        (2*a) • affineGraphQuadratic ν (affineGraphConstant ν Sc u)-ν • affineCubicXY ν a b Sf u) z := by
  let Sc := correctedReferenceGraph Sf V ν h
  let F := affineGraphConstant ν Sc
  let G := affineGraphConstant ν Sf
  let L := affineGraphLinear ν
  let Q := affineGraphQuadratic ν
  let e := ν*h^2
  let B := 4*P+1
  have e0 : 0≤e := by positivity
  have v := jet_point (jet_mono' vj (by decide : 1≤4) le_rfl) z
  have zero : FiniteJetBound 1 M (fun _ : Plane=>(0:ℝ)) z :=
    FiniteJetBound.const _ (by simp; exact M0) 1 z
  have j : FiniteJetBound 1 (e*M) (fun u=>F u-G u) z := by
    have a := (v.neg.prodMk zero).smul e
    rw [abs_of_nonneg e0] at a
    refine a.congr_eventuallyEq (Eventually.of_forall fun u=>?_)
    apply Prod.ext <;> dsimp [F,G,affineGraphConstant,scaledRateConstant,Sc,correctedReferenceGraph,e] <;> ring
  have aa := affine_graph_linear_first_jet ν0 ν1 P1 hz (affine_graph_linear_first_jet ν0 ν1 P1 hz j)
  have bb := affine_graph_quadratic_difference_jet ν0 f g j
  have aa' := aa.smul b
  have bb' := bb.smul (2*a)
  rw [abs_mul,abs_of_nonneg zero_le_two] at bb'
  have ρ : |b| *(B*(B*(e*M)))+2*|a| *(2*ν*(e*M)*(Jf+Jf))≤e*affineCorrectionCubicBudget P A Jf M := by
    have a := mul_le_mul_of_nonneg_right hb (show 0≤B*(B*(e*M)) by positivity)
    have b := mul_le_mul_of_nonneg_right ha (show 0≤4*ν*(e*M)*(Jf+Jf) by positivity)
    have c := mul_le_mul_of_nonneg_right ν1 (show 0≤8*A*e*M*Jf by positivity)
    unfold affineCorrectionCubicBudget B at *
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
physical cubic source and O(h⁴ν) first-jet remainder. -/
theorem weighted_affine_cubic_defect_jet {n : ℕ} {T : Table n} {ν τ h Cr Cf Cc : ℝ}
    {Sf V : Plane→ℝ} {U W : Plane→Plane} {z : Plane}
    (ν0 : 0≤ν) (_h0 : 0≤h) (h1 : h≤1) (τabs : |τ|=h) (Cc0 : 0≤Cc)
    (rk : FiniteJetBound 1 (ν*Cr*h^4) (fun u=>U u-affineThirdPolynomial ν τ
      (2*Cubic.alpha T+1/3) (Cubic.beta T+1/6) (correctedReferenceGraph Sf V ν h) u) z)
    (ft : FiniteJetBound 1 (ν*Cf*h^4) (fun u=>W u-affineThirdPolynomial ν τ (1/3) (1/6)
      (correctedReferenceGraph Sf V ν h) u) z)
    (coef : FiniteJetBound 1 (ν*h^2*Cc)
      (fun u=>Cubic.beta T • affineGraphLinear ν u (affineGraphLinear ν u
        (affineGraphConstant ν (correctedReferenceGraph Sf V ν h) u))+
        (2*Cubic.alpha T) • affineGraphQuadratic ν (affineGraphConstant ν (correctedReferenceGraph Sf V ν h) u)-
        ν • affineCubicXY ν (Cubic.alpha T) (Cubic.beta T) Sf u) z) :
    FiniteJetBound 1 (ν*(Cr+Cf+Cc)*h^4)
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

def affineGraphDividedLinear (ν : ℝ) (z u : Plane) : State :=
  dividedIncrementLinear ν (z,0) u

def affineCubicDivided (ν a b : ℝ) (Sf : Plane→ℝ) (z : Plane) : State :=
  affineGraphDividedLinear ν z (affineCubicXY ν a b Sf z)

def affineIncrementState (ν : ℝ) (p : State) (u : Plane) : State :=
  ((p.1.1+ν*u.1,p.1.2),p.2+u.2-2*p.1.1*u.1-ν*u.1^2)

theorem affine_graph_divided_linear_sub (ν : ℝ) (z u v : Plane) :
    affineGraphDividedLinear ν z (u-v)=affineGraphDividedLinear ν z u-affineGraphDividedLinear ν z v := by
  apply Prod.ext
  · apply Prod.ext <;> dsimp [affineGraphDividedLinear,dividedIncrementLinear] <;> ring
  · dsimp [affineGraphDividedLinear,dividedIncrementLinear]; ring

theorem affine_graph_divided_linear_smul (ν : ℝ) (z u : Plane) (a : ℝ) :
    affineGraphDividedLinear ν z (a • u)=a • affineGraphDividedLinear ν z u := by
  apply Prod.ext
  · apply Prod.ext <;> dsimp [affineGraphDividedLinear,dividedIncrementLinear] <;> ring
  · dsimp [affineGraphDividedLinear,dividedIncrementLinear]; ring

theorem affine_graph_divided_linear_jet {ν P J : ℝ} {z : Plane} {f : Plane→Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (P1 : 1≤P) (hz : |z.1|≤P)
    (j : FiniteJetBound 1 J f z) :
    FiniteJetBound 1 ((4*P+1)*J) (fun u=>affineGraphDividedLinear ν u (f u)) z ∧
      FiniteJetBound 1 (ν*J) (fun u=>(affineGraphDividedLinear ν u (f u)).1) z := by
  have J0 := (norm_nonneg _).trans j.value
  have P0 := zero_le_one.trans P1
  have x := affine_graph_x_first_jet P1 hz
  have u := firstJet_fst j
  have v := firstJet_snd j
  have b := u.smul ν
  rw [abs_of_nonneg ν0] at b
  have zero : FiniteJetBound 1 (ν*J) (fun _ : Plane=>(0:ℝ)) z :=
    FiniteJetBound.const _ (by simp; positivity) 1 z
  have base : FiniteJetBound 1 (ν*J) (fun u=>(affineGraphDividedLinear ν u (f u)).1) z := (b.prodMk zero)
  have a := (scalar_product_first_jet x u).smul (2:ℝ)
  rw [abs_of_nonneg zero_le_two] at a
  have c := (v.sub a).mono le_rfl (le_of_eq (by ring : J+2*(2*P*J)=(4*P+1)*J))
  have e : ν*J≤(4*P+1)*J := by
    nlinarith only [mul_le_mul_of_nonneg_right ν1 J0,mul_nonneg P0 J0]
  refine ⟨((base.mono le_rfl e).prodMk c).congr_eventuallyEq (Eventually.of_forall fun u=>?_),base⟩
  apply Prod.ext
  · rfl
  · dsimp [affineGraphDividedLinear,dividedIncrementLinear]; ring

def dividedCubicIncrementBudget (P E Cxy Ju Jv : ℝ) : ℝ :=
  (4*P+1)*E+2*(Cxy+E)*(Ju+Jv)

set_option maxHeartbeats 2500000 in
/-- Conversion of the affine difference to the actual divided
endpoint, with its separate O(h⁴ν²) base remainder. The quadratic
height shift is a product of the difference and both increments. -/
theorem divided_weighted_cubic_increment_jet {ν τ h P E Cxy Ju Jv a b : ℝ}
    {Sf S : Plane→ℝ} {U W : Plane→Plane} {z : Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (h0 : 0≤h) (h1 : h≤1) (τabs : |τ|=h)
    (P1 : 1≤P) (hz : |z.1|≤P) (E0 : 0≤E) (Cxy0 : 0≤Cxy) (Ju0 : 0≤Ju) (Jv0 : 0≤Jv)
    (uj : FiniteJetBound 1 (Ju*h) U z) (wj : FiniteJetBound 1 (Jv*h) W z)
    (cj : FiniteJetBound 1 Cxy (affineCubicXY ν a b Sf) z)
    (dj : FiniteJetBound 1 (ν*E*h^4) (fun u=>U u-W u-(ν*τ^3) • affineCubicXY ν a b Sf u) z) :
    let res := fun u=>affineIncrementState ν (u,S u) (U u)-affineIncrementState ν (u,S u) (W u)-
      (ν*τ^3) • affineCubicDivided ν a b Sf u
    FiniteJetBound 1 (ν*dividedCubicIncrementBudget P E Cxy Ju Jv*h^4) res z ∧
    FiniteJetBound 1 (ν^2*E*h^4) (fun u=>(res u).1) z := by
  let L := affineGraphDividedLinear ν
  let X := affineCubicXY ν a b Sf
  let R := fun u=>U u-W u-(ν*τ^3) • X u
  let res := fun u=>affineIncrementState ν (u,S u) (U u)-affineIncrementState ν (u,S u) (W u)-
    (ν*τ^3) • affineCubicDivided ν a b Sf u
  have a := cj.smul (ν*τ^3)
  rw [abs_mul,abs_of_nonneg ν0,abs_pow,τabs] at a
  have d : FiniteJetBound 1 (ν*(Cxy+E)*h^3) (fun u=>U u-W u) z := by
    refine ((dj.add a).mono le_rfl ?_).congr_eventuallyEq (Eventually.of_forall fun u=>?_ )
    · nlinarith only [mul_le_mul_of_nonneg_right h1 (show 0≤ν*E*h^3 by positivity)]
    · dsimp [X]; abel
  have lin := affine_graph_divided_linear_jet ν0 ν1 P1 hz dj
  have sq := affine_graph_quadratic_difference_jet ν0 uj wj d
  have qj := (firstJet_fst sq).neg
  have z0 : FiniteJetBound 1 (2*ν*(ν*(Cxy+E)*h^3)*(Ju*h+Jv*h)) (fun _ : Plane=>(0:Plane)) z :=
    FiniteJetBound.const _ (by simp; positivity) 1 z
  have quad := z0.prodMk qj
  have le : (4*P+1)*(ν*E*h^4)+2*ν*(ν*(Cxy+E)*h^3)*(Ju*h+Jv*h)≤
      ν*dividedCubicIncrementBudget P E Cxy Ju Jv*h^4 := by
    unfold dividedCubicIncrementBudget
    nlinarith only [mul_le_mul_of_nonneg_right ν1 (show 0≤2*ν*(Cxy+E)*(Ju+Jv)*h^4 by positivity)]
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

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
