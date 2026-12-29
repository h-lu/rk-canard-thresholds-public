module
public import RKPilot.GeneralTableau.MatchedCommonDerivativeDefect
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-! The actual inverse source varies along the convex interpolation of
two input graphs. The parameter is the graph interpolation parameter,
not time or a reference-flow parameter. The inverse derivative below
uses the already differentiable numerical inverse in the base. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def interpolatedGraph (S Y : Plane→ℝ) (t : ℝ) (z : Plane) : ℝ :=
  (1-t)*S z+t*Y z

theorem interpolated_graph_zero (S Y : Plane→ℝ) :
    interpolatedGraph S Y 0=S := by
  funext z
  simp [interpolatedGraph]

theorem interpolated_graph_one (S Y : Plane→ℝ) :
    interpolatedGraph S Y 1=Y := by
  funext z
  simp [interpolatedGraph]

theorem interpolated_graph_regular {S Y : Plane→ℝ}
    (sr : ContDiff ℝ 1 S) (yr : ContDiff ℝ 1 Y) (t : ℝ) :
    ContDiff ℝ 1 (interpolatedGraph S Y t) := by
  unfold interpolatedGraph
  fun_prop

/-- Convex interpolation preserves exactly the closed normal strip
and the given global slope budget, without any assumption about
the output of a graph transform. -/
theorem interpolated_graph_test_bounds {Sf S Y : Plane→ℝ} {L t : ℝ}
    (ht : t∈Icc (0:ℝ) 1)
    (ss : ∀ z, (z,S z)∈normalStrip Sf) (ys : ∀ z, (z,Y z)∈normalStrip Sf)
    (sl : ∀ z u, |S z-S u|≤L*‖z-u‖)
    (yl : ∀ z u, |Y z-Y u|≤L*‖z-u‖) :
    (∀ z, (z,interpolatedGraph S Y t z)∈normalStrip Sf) ∧
      (∀ z u, |interpolatedGraph S Y t z-interpolatedGraph S Y t u|≤L*‖z-u‖) := by
  have t0 := ht.1
  have t1 := sub_nonneg.mpr ht.2
  constructor
  · intro z
    change |interpolatedGraph S Y t z-Sf z|≤1
    rw [show interpolatedGraph S Y t z-Sf z=(1-t)*(S z-Sf z)+t*(Y z-Sf z) by
      unfold interpolatedGraph; ring]
    have a : |S z-Sf z|≤1 := ss z
    have b : |Y z-Sf z|≤1 := ys z
    calc _≤|(1-t)*(S z-Sf z)|+|t*(Y z-Sf z)| := abs_add_le ..
      _=(1-t)*|S z-Sf z|+t*|Y z-Sf z| := by
        rw [abs_mul,abs_mul,abs_of_nonneg t1,abs_of_nonneg t0]
      _≤(1-t)*1+t*1 := add_le_add (mul_le_mul_of_nonneg_left a t1) (mul_le_mul_of_nonneg_left b t0)
      _=1 := by ring
  · intro z u
    rw [show interpolatedGraph S Y t z-interpolatedGraph S Y t u=
      (1-t)*(S z-S u)+t*(Y z-Y u) by unfold interpolatedGraph; ring]
    calc _≤|(1-t)*(S z-S u)|+|t*(Y z-Y u)| := abs_add_le ..
      _=(1-t)*|S z-S u|+t*|Y z-Y u| := by
        rw [abs_mul,abs_mul,abs_of_nonneg t1,abs_of_nonneg t0]
      _≤(1-t)*(L*‖z-u‖)+t*(L*‖z-u‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (sl z u) t1) (mul_le_mul_of_nonneg_left (yl z u) t0)
      _=_ := by ring

theorem interpolated_graph_difference {S Y : Plane→ℝ} {E : ℝ}
    (diff : ∀ z, |Y z-S z|≤E) (t u : ℝ) (z : Plane) :
    |interpolatedGraph S Y t z-interpolatedGraph S Y u z|≤|t-u| *E := by
  rw [show interpolatedGraph S Y t z-interpolatedGraph S Y u z=(t-u)*(Y z-S z) by
    unfold interpolatedGraph; ring,abs_mul]
  exact mul_le_mul_of_nonneg_left (diff z) (abs_nonneg _)

def interpolatedNumericalHeight (P : State→State) (S Y : Plane→ℝ)
    (σ : ℝ→Plane→Plane) (t : ℝ) (z : Plane) : ℝ :=
  numericalGraphHeight P (interpolatedGraph S Y t) (σ t) z

def interpolatedNumericalMultiplier (P : State→State) (S Y : Plane→ℝ)
    (σ : ℝ→Plane→Plane) (t : ℝ) (z : Plane) : ℝ :=
  numericalFixedTargetMultiplier P (interpolatedGraph S Y t) (σ t) z

/-- The explicit derivative uses the spatial derivative of the actual
inverse at the same target, applied to the vertical base column at its
actual source. -/
def interpolatedSourceVelocity (P : State→State) (S Y : Plane→ℝ)
    (σ : ℝ→Plane→Plane) (t : ℝ) (z : Plane) : Plane :=
  let q := σ t z
  let p := (q,interpolatedGraph S Y t q)
  show Plane from -(fderiv ℝ (σ t) z ((Y q-S q) • (verticalColumn P p).1))

/-- The derivative of the joint input lift has the usual graph tangent
and an additional vertical column given by the graph difference. -/
theorem interpolated_graph_lift_fderiv {S Y : Plane→ℝ}
    (sr : ContDiff ℝ 1 S) (yr : ContDiff ℝ 1 Y) (t : ℝ) (q : Plane) :
    HasFDerivAt (fun a : ℝ×Plane=>(a.2,interpolatedGraph S Y a.1 a.2))
      (((ContinuousLinearMap.id ℝ Plane).prod (fderiv ℝ (interpolatedGraph S Y t) q)).comp
        (ContinuousLinearMap.snd ℝ ℝ Plane)+
        (ContinuousLinearMap.fst ℝ ℝ Plane).smulRight ((Y q-S q) • verticalUnit)) (t,q) := by
  let X := ContinuousLinearMap.fst ℝ ℝ Plane
  let Z := ContinuousLinearMap.snd ℝ ℝ Plane
  let G := interpolatedGraph S Y t
  let D := fderiv ℝ G q
  have dg : HasFDerivAt G D q := (interpolated_graph_regular sr yr t |>.differentiable (by decide) q).hasFDerivAt
  have dz : HasFDerivAt (fun a : ℝ×Plane=>a.2) Z (t,q) := Z.hasFDerivAt
  have dG : HasFDerivAt (fun a : ℝ×Plane=>G a.2) (D.comp Z) (t,q) := by
    change HasFDerivAt (G ∘ fun a : ℝ×Plane=>a.2) (D.comp Z) (t,q)
    exact dg.comp (t,q) dz
  have dt : HasFDerivAt (fun a : ℝ×Plane=>a.1-t) X (t,q) := X.hasFDerivAt.sub_const t
  have dr : DifferentiableAt ℝ (fun a : ℝ×Plane=>Y a.2-S a.2) (t,q) := by
    have r : ContDiff ℝ 1 (fun a : ℝ×Plane=>Y a.2-S a.2) := by fun_prop
    exact r.differentiable (by decide) _
  have dm : HasFDerivAt (fun a : ℝ×Plane=>(a.1-t)*(Y a.2-S a.2)) ((Y q-S q) • X) (t,q) := by
    have d := dt.fun_mul dr.hasFDerivAt
    simpa only [sub_self,zero_smul,zero_add] using d
  have d := Z.hasFDerivAt.prodMk (dG.fun_add dm)
  have e : HasFDerivAt (fun a : ℝ×Plane=>(a.2,interpolatedGraph S Y a.1 a.2))
      (Z.prod (D.comp Z+(Y q-S q) • X)) (t,q) := by
    refine d.congr_of_eventuallyEq (Eventually.of_forall fun a=>?_)
    apply Prod.ext
    · rfl
    · change interpolatedGraph S Y a.1 a.2=G a.2+(a.1-t)*(Y a.2-S a.2)
      unfold G interpolatedGraph
      ring
  have j : Z.prod (D.comp Z+(Y q-S q) • X)=
      ((ContinuousLinearMap.id ℝ Plane).prod D).comp Z+X.smulRight ((Y q-S q) • verticalUnit) := by
    apply ContinuousLinearMap.ext
    intro a
    apply Prod.ext
    · change a.2=a.2+a.1 • ((Y q-S q) • ((0,1):State)).1
      simp
    · change D a.2+(Y q-S q)*a.1=D a.2+a.1*((Y q-S q)*1)
      ring
  rw [←j]
  exact e

set_option maxHeartbeats 2100000 in
/-- Differentiate the actual fixed-target inverse source and output.
The proof composes the augmented map (t,x) ↦ (t,T_t x) with the actual
source curve (t,σ_t z), whose image is the fixed target (t,z).
The left inverse of its block derivative is constructed from the
proved derivative of σ_t, not from a flow reference. Within-interval
derivatives also cover the two endpoints. -/
theorem interpolated_source_and_height_derivative {P : State→State} {S Y : Plane→ℝ}
    {σ : ℝ→Plane→Plane} {t : ℝ} {z : Plane}
    (ht : t∈Icc (0:ℝ) 1)
    (sr : ContDiff ℝ 1 S) (yr : ContDiff ℝ 1 Y)
    (left : Function.LeftInverse (σ t) (numericalGraphBase P (interpolatedGraph S Y t)))
    (right : ∀ u∈Icc (0:ℝ) 1, Function.RightInverse (σ u) (numericalGraphBase P (interpolatedGraph S Y u)))
    (si : DifferentiableAt ℝ (σ t) z)
    (sc : ContinuousWithinAt (fun u=>σ u z) (Icc (0:ℝ) 1) t)
    (dp : DifferentiableAt ℝ P (σ t z,interpolatedGraph S Y t (σ t z))) :
    HasDerivWithinAt (fun u=>σ u z) (interpolatedSourceVelocity P S Y σ t z) (Icc (0:ℝ) 1) t ∧
      HasDerivWithinAt (fun u=>interpolatedNumericalHeight P S Y σ u z)
        (interpolatedNumericalMultiplier P S Y σ t z*(Y (σ t z)-S (σ t z))) (Icc (0:ℝ) 1) t := by
  let q := σ t z
  let G := interpolatedGraph S Y t
  let p := (q,G q)
  let d := Y q-S q
  let T := numericalGraphBase P G
  let V := fun x=>(P (x,G x)).2
  let H := numericalGraphHeight P G (σ t)
  let X := ContinuousLinearMap.fst ℝ ℝ Plane
  let Z := ContinuousLinearMap.snd ℝ ℝ Plane
  let Xp := ContinuousLinearMap.fst ℝ Plane ℝ
  let Zp := ContinuousLinearMap.snd ℝ Plane ℝ
  let J0 := (ContinuousLinearMap.id ℝ Plane).prod (fderiv ℝ G q)
  let J := J0.comp Z+X.smulRight (d • verticalUnit)
  let D := fderiv ℝ P p
  let Dt := Xp.comp (D.comp J0)
  let Dv := Zp.comp (D.comp J0)
  let Ds := fderiv ℝ (σ t) z
  let b := d • (verticalColumn P p).1
  let v := -(Ds b)
  have dr := (interpolated_graph_regular sr yr t).differentiable (by decide) q
  have dG : HasFDerivAt (fun x=>(x,G x)) J0 q :=
    (hasFDerivAt_id q).prodMk dr.hasFDerivAt
  have db : HasFDerivAt T Dt q := (dp.hasFDerivAt.comp q dG).fst
  have dv : HasFDerivAt V Dv q := (dp.hasFDerivAt.comp q dG).snd
  have tgt : T q=z := right t ht z
  have dsAt : HasFDerivAt (σ t) Ds (T q) := by rw [tgt]; exact si.hasFDerivAt
  have compId : Ds.comp Dt=ContinuousLinearMap.id ℝ Plane := by
    have e := dsAt.comp q db
    have idDer : HasFDerivAt ((σ t) ∘ T) (ContinuousLinearMap.id ℝ Plane) q :=
      (hasFDerivAt_id q).congr_of_eventuallyEq (Eventually.of_forall left)
    exact e.unique idDer
  have leftD (u : Plane) : Ds (Dt u)=u := congrArg (fun L : Plane→L[ℝ] Plane=>L u) compId
  let L := fun a : ℝ×Plane=>(a.2,interpolatedGraph S Y a.1 a.2)
  have dl : HasFDerivAt L J (t,q) := interpolated_graph_lift_fderiv sr yr t q
  let aug := fun a : ℝ×Plane=>(a.1,numericalGraphBase P (interpolatedGraph S Y a.1) a.2)
  let M := X.prod (Dt.comp Z+X.smulRight b)
  have mder : HasFDerivAt aug M (t,q) := by
    have dAug : HasFDerivAt aug (X.prod (Xp.comp (D.comp J))) (t,q) :=
      X.hasFDerivAt.prodMk ((dp.hasFDerivAt.comp (t,q) dl).fst)
    have e : X.prod (Xp.comp (D.comp J))=M := by
      apply ContinuousLinearMap.ext
      intro a
      apply Prod.ext
      · rfl
      · change (D (J0 a.2+X a • (d • verticalUnit))).1=(Dt a.2+X a • b)
        rw [map_add,map_smul,map_smul]
        rfl
    rwa [e] at dAug
  let N := X.prod (Ds.comp (Z-X.smulRight b))
  have invD : Function.LeftInverse N M := by
    intro a
    apply Prod.ext
    · rfl
    · change Ds ((Dt a.2+a.1 • b)-a.1 • b)=a.2
      rw [add_sub_cancel_right,leftD]
  let path := fun u : ℝ=>(u,σ u z)
  let line := fun u : ℝ=>(u,z)
  have pc : ContinuousWithinAt path (Icc (0:ℝ) 1) t := continuousWithinAt_id.prodMk sc
  have ld : HasDerivAt line (1,0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
  have pathEq : aug ∘ path =ᶠ[𝓝[Icc (0:ℝ) 1] t] line :=
    (show ∀ᶠ u in 𝓝[Icc (0:ℝ) 1] t,u∈Icc 0 1 from self_mem_nhdsWithin).mono fun u hu=>by
      change (u,numericalGraphBase P (interpolatedGraph S Y u) (σ u z))=(u,z)
      rw [right u hu z]
  have pder := HasFDerivWithinAt.of_comp_of_leftInverse
    (g:=path) (f:=aug) (h:=line) (a:=t) (s:=Icc (0:ℝ) 1)
    (f'symm:=N) (t:=univ) (by simpa only [nhdsWithin_univ] using pc.tendsto)
    (show HasFDerivAt aug M (path t) from mder).hasFDerivWithinAt ld.hasFDerivAt.hasFDerivWithinAt pathEq invD ht
  have pD : HasDerivWithinAt path (1,v) (Icc (0:ℝ) 1) t := by
    have e := pder.hasDerivWithinAt
    change HasDerivWithinAt path ((N.comp (ContinuousLinearMap.toSpanSingleton ℝ (1,0))) 1) (Icc (0:ℝ) 1) t at e
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,one_smul] at e
    refine e.congr_deriv ?_
    apply Prod.ext
    · rfl
    · change Ds (0-(1:ℝ) • b)=v
      rw [one_smul,zero_sub,map_neg]
  have sD : HasDerivWithinAt (fun u=>σ u z) v (Icc (0:ℝ) 1) t :=
    by
      have e := pD.hasFDerivWithinAt.snd.hasDerivWithinAt
      rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,one_smul] at e
      exact e
  have vEq : v=interpolatedSourceVelocity P S Y σ t z := rfl
  refine ⟨sD.congr_deriv vEq,?_⟩
  have hd : HasFDerivAt H (Dv.comp Ds) z := dv.comp z si.hasFDerivAt
  have liftDer : HasDerivWithinAt (L ∘ path) (J (1,v)) (Icc (0:ℝ) 1) t :=
    dl.comp_hasDerivWithinAt t pD
  have outDer := dp.hasFDerivAt.comp_hasDerivWithinAt t liftDer
  have hDer : HasDerivWithinAt (fun u=>interpolatedNumericalHeight P S Y σ u z)
      (D (J (1,v))).2 (Icc (0:ℝ) 1) t :=
    by
      have e := outDer.hasFDerivWithinAt.snd.hasDerivWithinAt
      rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,one_smul] at e
      exact e
  refine hDer.congr_deriv ?_
  have e : (D (J (1,v))).2=Dv v+d*(verticalColumn P p).2 := by
    change (D (J0 v+(1:ℝ) • (d • verticalUnit))).2=_
    rw [one_smul,map_add,map_smul]
    rfl
  rw [e,show v=-(Ds (d • (verticalColumn P p).1)) by rfl,map_neg,map_smul,map_smul]
  change -(d • (Dv (Ds (verticalColumn P p).1)))+d*(verticalColumn P p).2=
    ((verticalColumn P p).2-fderiv ℝ H z (verticalColumn P p).1)*d
  rw [hd.fderiv]
  change -(d*(Dv (Ds (verticalColumn P p).1)))+d*(verticalColumn P p).2=
    ((verticalColumn P p).2-Dv (Ds (verticalColumn P p).1))*d
  ring

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
