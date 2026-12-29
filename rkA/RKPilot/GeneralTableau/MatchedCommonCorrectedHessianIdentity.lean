module
public import RKPilot.GeneralTableau.MatchedCommonActualBridgeSecondSecant
public import RKPilot.GeneralTableau.StripHessian

/-! Twice differentiate the actual invariant graph and subtract
the corrected input's own prealigned residual. The coefficient
of the unknown source Hessian is the literal fixed-target
normal multiplier; the two targets are not identified. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def correctedHessianFibreVariation (P : State→State) (S Sc : Plane→ℝ) (z : Plane) : ℝ :=
  ‖iteratedFDeriv ℝ 2 (relativeNormalOutput Sc P) (z,S z)-
    iteratedFDeriv ℝ 2 (relativeNormalOutput Sc P) (z,Sc z)‖

/-- The exact prealigned second variation of the corrected
graph. Its target is the corrected input's actual target. -/
theorem numerical_graph_lift_second {S : Plane→ℝ} {z : Plane}
    (sr : ContDiffAt ℝ 2 S z) (a b : Plane) :
    secondVariation (fun u : Plane=>(u,S u)) z a b=
      secondVariation S z a b • verticalUnit := by
  change secondVariation (fun u : Plane=>(id u,S u)) z a b=_
  rw [SecondVariation.prod contDiffAt_id sr]
  have e : secondVariation (id : Plane→Plane) z a b=0 :=
    SecondVariation.linear (ContinuousLinearMap.id ℝ Plane) z a b
  change (secondVariation id z a b,secondVariation S z a b)=_
  rw [e]
  simp [verticalUnit]; rfl

theorem relative_normal_output_c2 {P : State→State} {Sc : Plane→ℝ} {p : State}
    (cr : ContDiff ℝ 2 Sc) (pr : ContDiffAt ℝ 2 P p) :
    ContDiffAt ℝ 2 (relativeNormalOutput Sc P) p :=
  pr.snd.sub (cr.contDiffAt.comp p pr.fst)

set_option maxHeartbeats 3500000 in
/-- Second chain rule at the same actual source. The unknown
source Hessian of S-Sc appears only through the exact R11
multiplier. The reference (Sc) Hessian is evaluated at the
source, not at a substituted reference-flow target. -/
theorem actual_corrected_hessian_identity {P : State→State} {S Sc : Plane→ℝ} {σ : Plane→Plane}
    (sr : ContDiff ℝ 2 S) (cr : ContDiff ℝ 2 Sc)
    (ps : ∀ z, ContDiffAt ℝ 2 P (z,S z))
    (pc : ∀ z, ContDiffAt ℝ 2 P (z,Sc z))
    (left : Function.LeftInverse σ (numericalGraphBase P S))
    (right : Function.RightInverse σ (numericalGraphBase P S))
    (fixed : ∀ z,(P (z,S z)).2=S (P (z,S z)).1)
    (z a b : Plane) :
    let y := numericalGraphBase P S z
    let Q := relativeNormalOutput Sc P
    let E := fun u=>S u-Sc u
    let pre := fun u=>Q (u,Sc u)
    let X := fun p : State=>(P p).1
    let A := fderiv ℝ (numericalGraphBase P S) z
    let Js := graphPlane (fderiv ℝ S z)
    let Jc := graphPlane (fderiv ℝ Sc z)
    secondVariation E y (A a) (A b)=
      numericalFixedTargetMultiplier P S σ y * secondVariation E z a b+
      secondVariation pre z a b+
      (secondVariation Q (z,S z) (Js a) (Js b)-secondVariation Q (z,Sc z) (Jc a) (Jc b))+
      (fderiv ℝ Q (z,S z) verticalUnit-fderiv ℝ Q (z,Sc z) verticalUnit)*
        secondVariation Sc z a b-
      fderiv ℝ E y (secondVariation X (z,S z) (Js a) (Js b)+
        secondVariation Sc z a b • fderiv ℝ X (z,S z) verticalUnit) := by
  let T := numericalGraphBase P S
  let y := T z
  let E := fun u=>S u-Sc u
  let Q := relativeNormalOutput Sc P
  let pre := fun u=>Q (u,Sc u)
  let X := fun p : State=>(P p).1
  let Js := graphPlane (fderiv ℝ S z)
  let Jc := graphPlane (fderiv ℝ Sc z)
  let A := fderiv ℝ T z
  let ls := fun u : Plane=>(u,S u)
  let lc := fun u : Plane=>(u,Sc u)
  have lsreg : ContDiff ℝ 2 ls := contDiff_id.prodMk sr
  have lcreg : ContDiff ℝ 2 lc := contDiff_id.prodMk cr
  have er : ContDiff ℝ 2 E := sr.sub cr
  have treg : ContDiffAt ℝ 2 T z := (ps z).fst.comp (g:=X) (f:=ls) z lsreg.contDiffAt
  have qs : ContDiffAt ℝ 2 Q (ls z) := relative_normal_output_c2 cr (ps z)
  have qc : ContDiffAt ℝ 2 Q (lc z) := relative_normal_output_c2 cr (pc z)
  have ds : fderiv ℝ ls z=Js :=
    ((hasFDerivAt_id z).prodMk ((sr.differentiable (by decide) z).hasFDerivAt)).fderiv
  have dc : fderiv ℝ lc z=Jc :=
    ((hasFDerivAt_id z).prodMk ((cr.differentiable (by decide) z).hasFDerivAt)).fderiv
  have sread : secondVariation ls z a b=secondVariation S z a b • verticalUnit :=
    numerical_graph_lift_second sr.contDiffAt a b
  have cread : secondVariation lc z a b=secondVariation Sc z a b • verticalUnit :=
    numerical_graph_lift_second cr.contDiffAt a b
  have t2 : secondVariation T z a b=
      secondVariation S z a b • fderiv ℝ X (ls z) verticalUnit+
      secondVariation X (ls z) (Js a) (Js b) := by
    have d := SecondVariation.comp (f:=X) (g:=ls) (ps z).fst lsreg.contDiffAt a b
    change secondVariation T z a b=_ at d
    rw [sread,ds,map_smul] at d
    exact d
  have pre2 : secondVariation pre z a b=
      secondVariation Sc z a b * fderiv ℝ Q (lc z) verticalUnit+
      secondVariation Q (lc z) (Jc a) (Jc b) := by
    have d := SecondVariation.comp qc lcreg.contDiffAt a b
    rw [cread,dc,map_smul,smul_eq_mul] at d
    exact d
  have eq : (fun u=>E (T u))=(fun u=>Q (ls u)) := by
    funext u
    change S (P (u,S u)).1-Sc (P (u,S u)).1=(P (u,S u)).2-Sc (P (u,S u)).1
    rw [fixed u]
  have c1 := SecondVariation.comp (f:=E) (g:=T) (er.contDiffAt (x:=y)) treg a b
  have c2 := SecondVariation.comp qs lsreg.contDiffAt a b
  rw [eq,c2,t2,sread,ds,map_smul,smul_eq_mul,map_add,map_smul,smul_eq_mul] at c1
  have e2 : secondVariation S z a b=secondVariation E z a b+secondVariation Sc z a b := by
    have d := SecondVariation.sub (sr.contDiffAt (x:=z)) (cr.contDiffAt (x:=z)) a b
    change secondVariation E z a b=_ at d
    linarith only [d]
  have read : numericalGraphHeight P S σ=S := by
    funext u
    rw [numericalGraphHeight,fixed (σ u)]
    exact congrArg S (right u)
  have mult : numericalFixedTargetMultiplier P S σ y=
      fderiv ℝ Q (ls z) verticalUnit-fderiv ℝ E y (fderiv ℝ X (ls z) verticalUnit) := by
    rw [numericalFixedTargetMultiplier,read,show σ y=z from left z]
    have pq : fderiv ℝ Q (ls z)=
      fderiv ℝ (fun p : State=>(P p).2) (ls z)-
        (fderiv ℝ Sc y).comp (fderiv ℝ X (ls z)) :=
      (((ps z).snd.differentiableAt (by decide)).hasFDerivAt.sub
        (((cr.differentiable (by decide) y).hasFDerivAt).comp (ls z)
          ((ps z).fst.differentiableAt (by decide)).hasFDerivAt)).fderiv
    have e : fderiv ℝ E y=fderiv ℝ S y-fderiv ℝ Sc y :=
      (((sr.differentiable (by decide) y).hasFDerivAt).sub ((cr.differentiable (by decide) y).hasFDerivAt)).fderiv
    rw [pq,e,sub_apply,sub_apply,ContinuousLinearMap.comp_apply]
    have x := ((ps z).differentiableAt (by decide)).hasFDerivAt.fst.fderiv
    have v := ((ps z).differentiableAt (by decide)).hasFDerivAt.snd.fderiv
    change fderiv ℝ X (ls z)=_ at x
    rw [x,v]
    change (verticalColumn P (z,S z)).2-(fderiv ℝ S y) (verticalColumn P (z,S z)).1=
      (verticalColumn P (z,S z)).2-(fderiv ℝ Sc y) (verticalColumn P (z,S z)).1-
      ((fderiv ℝ S y) (verticalColumn P (z,S z)).1-(fderiv ℝ Sc y) (verticalColumn P (z,S z)).1)
    ring
  dsimp only
  change secondVariation E y (A a) (A b)=_ 
  rw [mult,pre2,map_add,map_smul,smul_eq_mul]
  change secondVariation E y (A a) (A b)=
    (fderiv ℝ Q (ls z) verticalUnit-fderiv ℝ E y (fderiv ℝ X (ls z) verticalUnit))*secondVariation E z a b+
    (secondVariation Sc z a b*fderiv ℝ Q (lc z) verticalUnit+secondVariation Q (lc z) (Jc a) (Jc b))+
    (secondVariation Q (ls z) (Js a) (Js b)-secondVariation Q (lc z) (Jc a) (Jc b))+
    (fderiv ℝ Q (ls z) verticalUnit-fderiv ℝ Q (lc z) verticalUnit)*secondVariation Sc z a b-
    (fderiv ℝ E y (secondVariation X (ls z) (Js a) (Js b))+
      secondVariation Sc z a b*fderiv ℝ E y (fderiv ℝ X (ls z) verticalUnit))
  rw [e2] at c1
  linarith only [c1]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
