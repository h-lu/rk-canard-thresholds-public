module
public import RKPilot.GeneralTableau.MatchedCommonWeightedSecondProjection
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport
import all RKPilot.GeneralTableau.MatchedCommonCompletionField

/-! Second-order normal residual of the literal corrected time path.
The scalar normal ODE supplies the small normal jet by absorption,
then the R09 correction law cancels the actual cubic forcing.
The remaining projection from time base to numerical base is
performed before the corrected inverse. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def secondNormalCompositionBudget (Cz : ℝ) : ℝ := (1+Cz)^2+(1+Cz)

def secondNormalTimeBudget (M MR Mc Q Cz : ℝ) : ℝ :=
  let J := secondNormalCompositionBudget Cz
  let U := 8*Mc*J*M+secondScalarShiftBudget M 1 Cz*Cz
  4*Mc*J*U+secondScalarShiftBudget MR 1 Cz*Cz+32*Q*J^2*M^2

set_option maxHeartbeats 7000000 in
theorem actual_corrected_normal_time_second_residual {Sf V R3 χ : Plane→ℝ}
    {w : Wing} {ν κ H K γ h B M MR Mc Q L Ktime Cz : ℝ}
    {sat : ℝ→ℝ} {g : State→ℝ→State} {refg : Plane→ℝ→Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (Hp : 0<H) (hh : h∈Icc 0 H) (h1 : h≤1)
    (_B0 : 0≤B) (M0 : 0≤M) (MR0 : 0≤MR) (Mc0 : 0≤Mc) (Q0 : 0≤Q)
    (L1 : 1≤L) (Ktime0 : 0≤Ktime) (Cz0 : 0≤Cz)
    (small : h*(8*Mc*secondNormalCompositionBudget Cz)≤1)
    (ref : boundedJointJet 6 B Sf) (vj : boundedJointJet 4 M V)
    (rj : boundedJointJet 5 MR R3) (cutj : boundedJointJet 2 Q χ)
    (cj : boundedJointJet 5 Mc (completedNormalDamping w ν κ χ Sf))
    (tang : ∀ z, χ z≠0 → z.1-ν*z.2+2*z.1*Sf z+ν*Sf z*axisPartial (1,0) Sf z=0)
    (law : ∀ z, continuousNormalOperator w ν κ χ Sf V z=R3 z)
    (flow : AmbientTimeData w ν κ H K γ χ Sf sat g refg)
    (sj : ∀ z, FiniteJetBound 2 L (correctedReferenceGraph Sf V ν h) z)
    (ss : ∀ z, (z,correctedReferenceGraph Sf V ν h z)∈normalOpenStrip Sf)
    (timeJet : ∀ t∈Icc 0 h, ∀ p∈normalOpenStrip Sf, FiniteJetBound 2 (Ktime*t) (fun u=>g u t-u) p)
    (zinc : ∀ t∈Icc 0 h, ∀ z, FiniteJetBound 2 (ν*Cz*t)
      (fun u=>(g (u,correctedReferenceGraph Sf V ν h u) t).1-u) z) :
    let S := correctedReferenceGraph Sf V ν h
    ∀ z, FiniteJetBound 2 (ν*secondNormalTimeBudget M MR Mc Q Cz*h^4)
      (fun u=>relativeNormalOutput Sf (fun p=>g p h) (u,S u)-
        ν*h^2*V (g (u,S u) h).1+ν*h^3*R3 u) z := by
  let S := correctedReferenceGraph Sf V ν h
  let e := ν*h^2
  let c := completedNormalDamping w ν κ χ Sf
  let px := axisPartial (1,0) V
  let lift := fun z : Plane=>(z,S z)
  let Z := fun t z=>(g (lift z) t).1
  let N := fun t z=>relativeNormalOutput Sf (fun p=>g p t) (lift z)
  let R := fun t z=>N t z-e*V z
  let U := fun t z=>N t z-e*V (Z t z)
  let X := fun t z=>e*ν*w.sign*((χ (Z t z)*N t z)*px (Z t z))
  let rhs := fun t z=>-c (Z t z)*U t z-e*R3 (Z t z)+X t z
  let J := secondNormalCompositionBudget Cz
  let Ju := 8*Mc*J*M+secondScalarShiftBudget M 1 Cz*Cz
  let C := secondNormalTimeBudget M MR Mc Q Cz
  have h0 := hh.1
  have L0 := zero_le_one.trans L1
  have e0 : 0≤e := by positivity
  have eν : e*ν≤h := by
    have x := mul_le_mul ν1 ν1 ν0 zero_le_one
    have y := mul_le_mul_of_nonneg_right h1 h0
    unfold e
    nlinarith only [mul_le_mul_of_nonneg_right x (sq_nonneg h),y]
  have J0 : 0≤J := by unfold J secondNormalCompositionBudget; positivity
  have Ju0 : 0≤Ju := by unfold Ju secondScalarShiftBudget; positivity
  have C0 : 0≤C := by unfold C secondNormalTimeBudget secondScalarShiftBudget; positivity
  have refReg : ContDiff ℝ 1 Sf := ref.1.of_le (by decide)
  have vr : ContDiff ℝ 1 V := vj.1.of_le (by decide)
  have htime (t : ℝ) (ht : t∈Icc 0 h) : t∈Icc (-(2*H)) (2*H) :=
    ⟨by linarith only [Hp,ht.1],by linarith only [Hp,ht.2,hh.2]⟩
  have gl (z : Plane) := graph_lift_second_bounds L1 L0 (sj z).regular
    (show ‖fderiv ℝ S z‖≤L by rw [←norm_iteratedFDeriv_one]; exact (sj z).bound 1 (by decide))
    ((sj z).bound 2 le_rfl)
  have idreg (z : Plane) : ContDiffAt ℝ 2 (id:Plane→Plane) z ∧ ‖fderiv ℝ (id:Plane→Plane) z‖≤1 ∧
      ‖iteratedFDeriv ℝ 2 (id:Plane→Plane) z‖≤1 := by
    refine ⟨contDiffAt_id,by rw [fderiv_id]; exact ContinuousLinearMap.norm_id_le,?_⟩
    apply SecondVariation.norm_of_unit zero_le_one
    intro a b ha hb
    rw [show secondVariation (id:Plane→Plane) z a b=0 from SecondVariation.linear (ContinuousLinearMap.id ℝ Plane) z a b,norm_zero]
    norm_num
  have incsmall (t : ℝ) (ht : t∈Icc 0 h) : ν*Cz*t≤Cz := by
    have a := mul_le_mul ν1 (ht.2.trans h1) ht.1 zero_le_one
    nlinarith only [mul_le_mul_of_nonneg_right a Cz0]
  have Zdata (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) :
      ContDiffAt ℝ 2 (Z t) z ∧ ‖fderiv ℝ (Z t) z‖≤1+Cz ∧ ‖iteratedFDeriv ℝ 2 (Z t) z‖≤1+Cz :=
    second_increment_derivative_bounds (idreg z).1 (idreg z).2.1 (idreg z).2.2 ((zinc t ht z).mono le_rfl (incsmall t ht))
  have over (f : Plane→ℝ) (D : ℝ) (fj : boundedJointJet 2 D f) (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) :
      FiniteJetBound 2 (D*J) (fun u=>f (Z t u)) z :=
    second_jet_comp_derivatives (jet_point fj (Z t z)) (Zdata t ht z).1 (by linarith : 1≤1+Cz)
      (by positivity : 0≤1+Cz) (Zdata t ht z).2.1 (Zdata t ht z).2.2
  have c2 (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) := over c Mc (jet_mono' cj (by decide : 2≤5) le_rfl) t ht z
  have v2 (z : Plane) : FiniteJetBound 2 (e*M) (fun u=>e*V u) z := by
    have j := (jet_point (jet_mono' vj (by decide : 2≤4) le_rfl) z).smul e
    rw [abs_of_nonneg e0] at j
    exact j
  have rough (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) :
      FiniteJetBound 2 (Ktime*(L^2+L)+L+B*J) (N t) z := by
    have j := second_jet_comp_derivatives (g:=lift) (f:=fun p=>g p t-p) (z:=z) (timeJet t ht (lift z) (ss z))
      (gl z).1 L1 L0 (gl z).2.1 (gl z).2.2
    have j' := j.mono le_rfl (show Ktime*t*(L^2+L)≤Ktime*(L^2+L) by
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_of_le_one_right Ktime0 (ht.2.trans h1)) (show 0≤L^2+L by positivity)])
    have k := over Sf B (jet_mono' ref (by decide : 2≤6) le_rfl) t ht z
    exact (((secondJet_snd j').add (sj z)).sub k).congr_eventuallyEq
      (Eventually.of_forall fun u=>by dsimp [N,relativeNormalOutput,Z,lift]; ring)
  have Nzero (z : Plane) : N 0 z=e*V z := by
    change (g (lift z) 0).2-Sf (g (lift z) 0).1=e*V z
    rw [flow.short.initial]
    change Sf z+e*V z-Sf z=e*V z
    ring
  have nd (z : Plane) (t : ℝ) (ht : t∈Icc 0 h) :
      HasDerivAt (fun u=>N u z) (-c (Z t z)*N t z) t := by
    have d := flow.exactRate (lift z) (show |S z-Sf z|<1 from ss z).le t (htime t ht)
    exact completed_normal_path tang (refReg.differentiable (by decide) (Z t z)) d.fst d.snd
  have Rjet (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) :
      FiniteJetBound 2 (e*(8*Mc*J*M)*t) (R t) z := by
    have sm : t*(4*Mc*J)≤1/2 := by
      have a := mul_le_mul_of_nonneg_right ht.2 (show 0≤4*Mc*J by positivity)
      nlinarith only [small,a]
    have bd : ∃ A, ∀ u∈(univ:Set Plane), ∀ s∈Icc 0 t, FiniteJetBound 2 A (R s) u :=
      ⟨Ktime*(L^2+L)+L+B*J+e*M,fun u _ s hs=>(rough s ⟨hs.1,hs.2.trans ht.2⟩ u).sub (v2 u)⟩
    have force (A : ℝ) (A0 : 0≤A) (j : ∀ u∈(univ:Set Plane), ∀ s∈Icc 0 t, FiniteJetBound 2 A (R s) u)
        (u : Plane) (hu : u∈(univ:Set Plane)) (s : ℝ) (hs : s∈Icc 0 t) :
        FiniteJetBound 2 (4*Mc*J*e*M+4*Mc*J*A) (fun u=>-c (Z s u)*N s u) u := by
      have r := (j u hu s hs).add (v2 u)
      have n : FiniteJetBound 2 (A+e*M) (N s) u := r.congr_eventuallyEq (Eventually.of_forall fun u=>by dsimp [R]; ring)
      exact (scalar_product_second_jet ((c2 s ⟨hs.1,hs.2.trans ht.2⟩ u).neg) n).mono le_rfl (le_of_eq (by ring))
    have k := time_integrate_absorbed_second_jet (O:=univ) (R:=R) (A:=fun s u=>-c (Z s u)*N s u)
      (C:=4*Mc*J*e*M) (K:=4*Mc*J) (by positivity) (by positivity) ht.1 sm isOpen_univ convex_univ
      (fun u _=>sub_eq_zero.mpr (Nzero u)) (fun u _ s hs=>(nd u s ⟨hs.1,hs.2.trans ht.2⟩).sub_const (e*V u))
      bd force z (mem_univ z)
    exact k.mono le_rfl (le_of_eq (by ring))
  have Njet (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) : FiniteJetBound 2 (2*e*M) (N t) z := by
    refine (((Rjet t ht z).add (v2 z)).mono le_rfl ?_).congr_eventuallyEq
      (Eventually.of_forall fun u=>by dsimp [R]; ring)
    have a := (mul_le_mul_of_nonneg_right ht.2 (show 0≤8*Mc*J by positivity)).trans (by nlinarith only [small] : h*(8*Mc*J)≤1)
    nlinarith only [mul_le_mul_of_nonneg_right a (show 0≤e*M by positivity)]
  have shift (f : Plane→ℝ) (A : ℝ) (A0 : 0≤A) (fj : boundedJointJet 3 A f) (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) :
      FiniteJetBound 2 (ν*secondScalarShiftBudget A 1 Cz*Cz*t) (fun u=>f (Z t u)-f u) z :=
    (three_jet_scalar_base_difference_second (T:=Z t) (F:=id) A0 le_rfl (by have := ht.1; positivity)
      (incsmall t ht) fj idreg (zinc t ht) z).mono le_rfl (le_of_eq (by ring))
  have Ujet (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) : FiniteJetBound 2 (e*Ju*t) (U t) z := by
    have b := (shift V M M0 (jet_mono' vj (by decide : 3≤4) le_rfl) t ht z).smul e
    rw [abs_of_nonneg e0] at b
    refine (((Rjet t ht z).sub b).mono le_rfl ?_).congr_eventuallyEq
      (Eventually.of_forall fun u=>by dsimp [R,U,smul_eq_mul]; ring)
    unfold Ju
    nlinarith only [mul_le_mul_of_nonneg_right ν1 (show 0≤e*secondScalarShiftBudget M 1 Cz*Cz*t by
      have := ht.1; unfold secondScalarShiftBudget; positivity)]
  have pxj : boundedJointJet 2 M px :=
    jet_mono' (axis_partial_jet (n:=3) (d:=(1,0)) (by norm_num [Prod.norm_def]) vj) (by decide) le_rfl
  have Xjet (t : ℝ) (ht : t∈Icc 0 h) (z : Plane) :
      FiniteJetBound 2 (e*h*(32*Q*J^2*M^2)) (X t) z := by
    have a := scalar_product_second_jet (over χ Q cutj t ht z) (Njet t ht z)
    have b := (scalar_product_second_jet a (over px M pxj t ht z)).smul (e*ν*w.sign)
    rw [abs_mul,abs_mul,abs_of_nonneg e0,abs_of_nonneg ν0,
      show |w.sign|=1 by cases w <;> norm_num [Wing.sign],mul_one] at b
    refine b.mono le_rfl ?_
    nlinarith only [mul_le_mul_of_nonneg_right eν (show 0≤e*32*Q*J^2*M^2 by positivity)]
  have der (z : Plane) (t : ℝ) (ht : t∈Icc 0 h) :
      HasDerivAt (fun u=>U u z) (rhs t z) t := by
    have gd := flow.exactRate (lift z) (show |S z-Sf z|<1 from ss z).le t (htime t ht)
    let p := g (lift z) t
    let a := (canonicalCompletedField w ν κ χ Sf p.1 p.2).1
    have zd : HasDerivAt (fun u=>Z u z) (a,0) t := gd.fst
    have nd : HasDerivAt (fun u=>N u z) (-c (Z t z)*N t z) t :=
      completed_normal_path tang (refReg.differentiable (by decide) (Z t z)) zd gd.snd
    have vd := (vr.differentiable (by decide) (Z t z)).hasFDerivAt.comp_hasDerivAt t zd
    have dd := nd.sub (vd.const_mul e)
    apply dd.congr_deriv
    have lin : fderiv ℝ V (Z t z) (a,0)=a*px (Z t z) := by
      rw [show ((a,0):Plane)=a • ((1,0):Plane) by simp,map_smul,smul_eq_mul]
      rfl
    rw [lin]
    have ab : a=completedBaseSpeed w ν χ Sf (Z t z)-ν*w.sign*χ (Z t z)*N t z :=
      completed_base_normal_form w ν κ χ Sf p.1 p.2
    rw [ab]
    have l := law (Z t z)
    change completedBaseSpeed w ν χ Sf (Z t z)*px (Z t z)+c (Z t z)*V (Z t z)=R3 (Z t z) at l
    dsimp only [rhs,U,X]
    linear_combination -e*l
  let E := fun t z=>U t z+(e*t)*R3 z
  let E' := fun t z=>-c (Z t z)*U t z-e*(R3 (Z t z)-R3 z)+X t z
  have Ezero (z : Plane) : E 0 z=0 := by
    have u : U 0 z=0 := by change N 0 z-e*V (g (lift z) 0).1=0; rw [Nzero,flow.short.initial]; exact sub_self _
    simp [E,u]
  have Eder (z : Plane) (t : ℝ) (ht : t∈Icc 0 h) : HasDerivAt (fun u=>E u z) (E' t z) t := by
    have a := (((hasDerivAt_id t).const_mul e).mul_const (R3 z))
    have d := (der z t ht).add a
    apply d.congr_deriv
    dsimp [rhs,E']
    ring
  have Ej (z : Plane) (t : ℝ) (ht : t∈Icc 0 h) : FiniteJetBound 2 (e*h*C) (E' t) z := by
    have a := (scalar_product_second_jet (c2 t ht z) (Ujet t ht z)).neg
    have b := (shift R3 MR MR0 (jet_mono' rj (by decide : 3≤5) le_rfl) t ht z).smul e
    rw [abs_of_nonneg e0] at b
    refine (((a.sub b).add (Xjet t ht z)).mono le_rfl ?_).congr_eventuallyEq
      (Eventually.of_forall fun u=>by dsimp [E',smul_eq_mul]; ring)
    have c := mul_le_mul_of_nonneg_right ht.2 (show 0≤e*(4*Mc*J*Ju+secondScalarShiftBudget MR 1 Cz*Cz) by
      unfold secondScalarShiftBudget; positivity)
    have n := mul_le_mul_of_nonneg_right ν1 (show 0≤e*secondScalarShiftBudget MR 1 Cz*Cz*t by
      have := ht.1; unfold secondScalarShiftBudget; positivity)
    unfold C secondNormalTimeBudget
    change 4*(Mc*J)*(e*Ju*t)+e*(ν*secondScalarShiftBudget MR 1 Cz*Cz*t)+e*h*(32*Q*J^2*M^2)≤
      e*h*(4*Mc*J*Ju+secondScalarShiftBudget MR 1 Cz*Cz+32*Q*J^2*M^2)
    nlinarith only [c,n]
  dsimp only
  intro z
  have j := time_integrate_local_graph_second_jet (O:=univ) (R:=E) (A:=E') (C:=e*h*C) (by positivity)
    h0 isOpen_univ convex_univ (mem_univ z) (fun u _=>Ezero u)
    (fun u _ t ht=>Eder u t ht) (fun u _ t ht=>Ej u t ht)
    (fun u _=>((Ujet h ⟨h0,le_rfl⟩ u).regular.add (contDiffAt_const.mul (rj.1.contDiffAt.of_le (by decide : (2:ℕ∞ω)≤5)))))
  exact (j.mono le_rfl (le_of_eq (by unfold e; ring))).congr_eventuallyEq
    (Eventually.of_forall fun u=>by dsimp [E,U,e]; ring)

def alignedSecondTransportBudget (M MR Cnorm Cz Cs : ℝ) : ℝ :=
  (4+8*(Cz+Cs))*(Cnorm+secondScalarShiftBudget M (1+Cz) Cs*Cs+
    secondScalarShiftBudget MR 1 (Cz+Cs)*(Cz+Cs))

set_option maxHeartbeats 4000000 in
/-- Align the actual normal time remainder at the numerical
corrected source; the two base-output shifts have their distinct
weights. This closes the second corrected transport residual. -/
theorem aligned_corrected_transport_second {Sf V R3 : Plane→ℝ} {P time : State→State} {τ : Plane→Plane}
    {ν h M MR Cnorm Cz Cs : ℝ} (ν0 : 0≤ν) (ν1 : ν≤1) (h0 : 0≤h) (h1 : h≤1)
    (M0 : 0≤M) (MR0 : 0≤MR) (_Cnorm0 : 0≤Cnorm) (Cz0 : 0≤Cz) (Cs0 : 0≤Cs)
    (small : h*(Cz+Cs)≤1/2)
    (vj : boundedJointJet 4 M V) (rj : boundedJointJet 5 MR R3)
    (ir : ContDiff ℝ 2 τ) (il : ∀ z u, ‖τ z-τ u‖≤2*‖z-u‖)
    (right : Function.RightInverse τ (numericalGraphBase P (correctedReferenceGraph Sf V ν h)))
    (zinc : ∀ z, FiniteJetBound 2 (ν*Cz*h) (fun u=>(time (u,correctedReferenceGraph Sf V ν h u)).1-u) z)
    (tz : ∀ z, FiniteJetBound 2 (ν^2*Cs*h^3) (fun u=>(P (u,correctedReferenceGraph Sf V ν h u)).1-
      (time (u,correctedReferenceGraph Sf V ν h u)).1) z)
    (normal : ∀ z, let Sc := correctedReferenceGraph Sf V ν h
      FiniteJetBound 2 (ν*Cnorm*h^4)
        (fun u=>relativeNormalOutput Sf time (u,Sc u)-ν*h^2*V (time (u,Sc u)).1+ν*h^3*R3 u) z) :
    ∀ z, FiniteJetBound 2 (ν*alignedSecondTransportBudget M MR Cnorm Cz Cs*h^4)
      (correctedTargetTransportResidual Sf V R3 time ν h τ) z := by
  let Sc := correctedReferenceGraph Sf V ν h
  let T := numericalGraphBase P Sc
  let Z := fun u=>(time (u,Sc u)).1
  let A := Cz+Cs
  let D := secondScalarShiftBudget M (1+Cz) Cs*Cs
  let R := secondScalarShiftBudget MR 1 A*A
  have A0 : 0≤A := by unfold A; positivity
  have D0 : 0≤D := by unfold D secondScalarShiftBudget; positivity
  have R0 : 0≤R := by unfold R secondScalarShiftBudget; positivity
  have νh : ν*h≤1 := (mul_le_mul ν1 h1 h0 zero_le_one).trans_eq (one_mul _)
  have h3 : h^3≤h := by nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg h),mul_le_mul_of_nonneg_right h1 h0]
  have tzsmall : ν^2*Cs*h^3≤ν*Cs*h := by
    have e := mul_le_mul ν1 h3 (by positivity) zero_le_one
    nlinarith only [mul_le_mul_of_nonneg_right e (show 0≤ν*Cs by positivity)]
  have idreg (z : Plane) : ContDiffAt ℝ 2 (id:Plane→Plane) z ∧ ‖fderiv ℝ (id:Plane→Plane) z‖≤1 ∧
      ‖iteratedFDeriv ℝ 2 (id:Plane→Plane) z‖≤1 := by
    refine ⟨contDiffAt_id,by rw [fderiv_id]; exact ContinuousLinearMap.norm_id_le,?_⟩
    apply SecondVariation.norm_of_unit zero_le_one
    intro a b ha hb
    rw [show secondVariation (id:Plane→Plane) z a b=0 from SecondVariation.linear (ContinuousLinearMap.id ℝ Plane) z a b,norm_zero]
    norm_num
  have tinc (z : Plane) : FiniteJetBound 2 (ν*A*h) (fun u=>T u-u) z :=
    (((zinc z).add (tz z)).mono le_rfl (by unfold A; nlinarith only [tzsmall])).congr_eventuallyEq
      (Eventually.of_forall fun u=>by dsimp [T,Z]; abel)
  have CA : ν*A*h≤A := by nlinarith only [mul_le_mul_of_nonneg_right νh A0]
  have zsmall : ν*Cz*h≤Cz := by nlinarith only [mul_le_mul_of_nonneg_right νh Cz0]
  have zreg (z : Plane) : ContDiffAt ℝ 2 Z z ∧ ‖fderiv ℝ Z z‖≤1+Cz ∧ ‖iteratedFDeriv ℝ 2 Z z‖≤1+Cz :=
    second_increment_derivative_bounds (idreg z).1 (idreg z).2.1 (idreg z).2.2 ((zinc z).mono le_rfl zsmall)
  have smalltz : ν^2*Cs*h^3≤Cs := by
    have e := pow_le_one₀ ν0 ν1 (n:=2)
    have f := pow_le_one₀ h0 h1 (n:=3)
    nlinarith only [mul_le_mul e f (by positivity) zero_le_one |> fun l=>mul_le_mul_of_nonneg_right l Cs0]
  have vshift (z : Plane) : FiniteJetBound 2 (ν^2*D*h^3) (fun u=>V (T u)-V (Z u)) z :=
    (three_jet_scalar_base_difference_second (F:=Z) M0 (by linarith : 1≤1+Cz) (by positivity) smalltz
      (jet_mono' vj (by decide : 3≤4) le_rfl) zreg tz z).mono le_rfl (le_of_eq (by unfold D; ring))
  have rshift (z : Plane) : FiniteJetBound 2 (ν*R*h) (fun u=>R3 (T u)-R3 u) z :=
    (three_jet_scalar_base_difference_second (F:=id) MR0 le_rfl (by positivity) CA
      (jet_mono' rj (by decide : 3≤5) le_rfl) idreg tinc z).mono le_rfl (le_of_eq (by unfold R; ring))
  let pre := fun u=>relativeNormalOutput Sf time (u,Sc u)-ν*h^2*V (T u)+ν*h^3*R3 (T u)
  have preJet (z : Plane) : FiniteJetBound 2 (ν*(Cnorm+D+R)*h^4) pre z := by
    have v := (vshift z).smul (ν*h^2)
    have r := (rshift z).smul (ν*h^3)
    rw [abs_of_nonneg (show 0≤ν*h^2 by positivity)] at v
    rw [abs_of_nonneg (show 0≤ν*h^3 by positivity)] at r
    refine (((normal z).sub v).add r).mono le_rfl ?_ |>.congr_eventuallyEq
      (Eventually.of_forall fun u=>by dsimp [pre,Z,T,smul_eq_mul]; ring)
    have e := mul_le_mul_of_nonneg_right (pow_le_one₀ ν0 ν1 (n:=2)) (show 0≤ν*D*h^4*h by positivity)
    have f := mul_le_mul_of_nonneg_right h1 (show 0≤ν*D*h^4 by positivity)
    have g := mul_le_mul_of_nonneg_right ν1 (show 0≤ν*R*h^4 by positivity)
    nlinarith only [e,f,g]
  have ismall : ν*A*h≤1/2 := by
    unfold A
    nlinarith only [small,mul_le_mul_of_nonneg_right ν1 (show 0≤h*(Cz+Cs) by positivity)]
  have ij := second_inverse_base_bound (T:=T) (by positivity) ismall right ir il tinc
  intro z
  have j := second_jet_comp_derivatives (g:=τ) (f:=pre) (preJet (τ z)) ir.contDiffAt (by norm_num : (1:ℝ)≤2)
    (by positivity : 0≤8*A) (ij z).1 ((ij z).2.trans (by nlinarith only [mul_le_mul_of_nonneg_right CA (by norm_num : (0:ℝ)≤8)]))
  refine (j.mono le_rfl (le_of_eq (by unfold alignedSecondTransportBudget D R A; ring))).congr_eventuallyEq
    (Eventually.of_forall fun u=>?_)
  change relativeNormalOutput Sf time (τ u,Sc (τ u))-ν*h^2*V (T (τ u))+ν*h^3*R3 (T (τ u))=_
  rw [show T (τ u)=u from right u]
  rfl

/-- Accumulate the *actual* corrected graph Hessian recurrence.
The finite supremum is available from the accepted uncorrected
C² and corrected candidate jets. The deficit is order h. -/
theorem corrected_fixed_hessian_absorb {S Sc : Plane→ℝ} {σ Fc : Plane→Plane} {res : Plane→ℝ}
    {ν h D L C K lam β q M : ℝ}
    (ν0 : 0≤ν) (ν1 : ν≤1) (hp : 0<h) (h1 : h≤1) (D0 : 0≤D) (L0 : 0≤L)
    (_C0 : 0≤C) (_K0 : 0≤K) (lamp : 0<lam) (q0 : 0≤q)
    (gap : lam*h≤β^2-q)
    (bd : ∀ z, ‖iteratedFDeriv ℝ 2 (fun u=>S u-Sc u) z‖≤M)
    (resj : ∀ z, FiniteJetBound 2 (C*h^4*ν) res z)
    (recur : ∀ y, β^2*‖iteratedFDeriv ℝ 2 (fun u=>S u-Sc u) y‖≤
      q*‖iteratedFDeriv ℝ 2 (fun u=>S u-Sc u) (σ y)‖+
      (1+ν*D*h*L)^2*‖iteratedFDeriv ℝ 2 res (Fc (σ y))‖+K*h^4*ν) :
    ∀ y, ‖iteratedFDeriv ℝ 2 (fun u=>S u-Sc u) y‖≤
      (((1+D*L)^2*C+K)/lam)*h^3*ν := by
  let a := fun z=>‖iteratedFDeriv ℝ 2 (fun u=>S u-Sc u) z‖
  let J := (1+D*L)^2*C+K
  let sup := sSup (range a)
  have βp : 0<β^2 := by linarith only [gap,q0,mul_pos lamp hp]
  have bdd : BddAbove (range a) := ⟨M,fun x hx=>by obtain ⟨z,rfl⟩:=hx; exact bd z⟩
  have leM (z : Plane) : a z≤sup := le_csSup bdd (mem_range_self _)
  have M0 : 0≤sup := (norm_nonneg _).trans (leM 0)
  have coeff : (1+ν*D*h*L)^2≤(1+D*L)^2 := by
    apply pow_le_pow_left₀ (by positivity) ?_ 2
    have q := mul_le_mul ν1 h1 hp.le zero_le_one
    nlinarith only [mul_le_mul_of_nonneg_right q (show 0≤D*L by positivity)]
  have est (y : Plane) : β^2*a y≤q*sup+J*h^4*ν :=
    (recur y).trans ((add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (leM (σ y)) q0)
        (mul_le_mul coeff ((resj (Fc (σ y))).bound 2 le_rfl) (norm_nonneg _) (by positivity))) le_rfl).trans_eq (by unfold J; ring))
  have b : sup≤(q*sup+J*h^4*ν)/(β^2) := by
    apply csSup_le (range_nonempty _)
    intro x hx
    obtain ⟨z,rfl⟩ := hx
    apply (le_div_iff₀ βp).mpr
    rw [mul_comm]
    exact est z
  have c := (le_div_iff₀ βp).mp b
  have e := mul_le_mul_of_nonneg_right gap M0
  have fin : lam*h*sup≤J*h^4*ν := by nlinarith only [c,e]
  have s : sup≤(J/lam)*h^3*ν := by
    apply (le_of_mul_le_mul_left ?_ (mul_pos lamp hp))
    calc (lam*h)*sup≤J*h^4*ν := fin
      _=(lam*h)*((J/lam)*h^3*ν) := by field_simp
  exact fun y=>(leM y).trans s

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
