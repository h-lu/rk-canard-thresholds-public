module
public import RKPilot.GeneralTableau.MatchedCommonDetuningRoomGraph
public import RKPilot.GeneralTableau.MatchedCommonActualBridgeLaunch
import all RKPilot.GeneralTableau.MatchedCommonActualBridgeLaunch
public import RKPilot.GeneralTableau.MatchedCommonBridgeLaunch
import all RKPilot.GeneralTableau.OverlapOrbit
import all RKPilot.GeneralTableau.ActualInnerTube
import all RKPilot.GeneralTableau.MatchedCommonCompletionField
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport
public import RKPilot.GeneralTableau.MatchedCommonActualBridgeSection
import all RKPilot.GeneralTableau.MatchedCommonActualBridgeSection
public import RKPilot.GeneralTableau.MatchedCommonBridgeSectionData
import all RKPilot.GeneralTableau.ActualZeroSection
public import RKPilot.GeneralTableau.MatchedCommonActualBridgeAdmission
import all RKPilot.GeneralTableau.MatchedCommonActualBridgeAdmission
public import RKPilot.GeneralTableau.MatchedCommonBridgeValueAdmission
public import RKPilot.GeneralTableau.MatchedCommonActualBridgeSecondSecant
import all RKPilot.GeneralTableau.MatchedCommonActualBridgeSecondSecant
public import RKPilot.GeneralTableau.MatchedCommonBridgeJointJet
import all RKPilot.GeneralTableau.MatchedCommonAmbientField
import all RKPilot.GeneralTableau.MatchedCommonFibreTimeDerivative
public import RKPilot.GeneralTableau.MatchedCommonActualBridgeHessianCenter
import all RKPilot.GeneralTableau.MatchedCommonActualBridgeHessianCenter
public import RKPilot.GeneralTableau.MatchedCommonCorrectedHessianAlignment
public import RKPilot.GeneralTableau.MatchedCommonSelectedCenterGerm
public import RKPilot.GeneralTableau.MatchedCommonActualBridgeHessianFibre
import all RKPilot.GeneralTableau.MatchedCommonActualBridgeHessianFibre
public import RKPilot.GeneralTableau.MatchedCommonMapHessianFibre
public import RKPilot.GeneralTableau.MatchedCommonActualBridgeCorrectedHessian
import all RKPilot.GeneralTableau.MatchedCommonActualBridgeCorrectedHessian
public import RKPilot.GeneralTableau.MatchedCommonWeightedSecondNormal

/-! R40. Generated, exact proof-source replay of the named accepted
construction stages, with the original detuning-window field carried
through their existential tuples. No local analytic lemma is replaced.
See generate-matched-common-detuning-room.py for the complete transform. -/
@[expose] public section

/-! Retained construction: MatchedCommonActualBridgeLaunch. -/
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction MeasureTheory
open OverlapOrbit ActualInnerTube CoupledTransport.SelectedWing
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def ActualAmbientBridgeLaunchWithRoom {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ H₀≥H, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0, ∃ Cd>0, ∃ Av>0, ∃ Aj>0,
    ∃ Mv>0, ∃ MR≥0, ∃ MC≥(1:ℝ), ∃ Cres>0, ∃ Ccorr>0,
    ∃ Ct>0, ∃ Cinc≥(0:ℝ), ∃ Cbase≥(0:ℝ), ∃ C17>0, ∃ Cmap>0, ∃ Cfibre>0, ∃ C18>0, ∃ Kbridge>0,
    ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d>0,
    ∃ old : TransitionCompletion U, ∃ m>0, m≤U.δ/512 ∧
    ∃ buf : (w : Wing)→CompletionBuffer U w m, ∃ sat : Wing→ℝ→ℝ,
    let U' := bridgeAdmissionGeometry U cap
    RetainedOriginalDetuningRoom U ∧ U.valid ∧ U'.valid ∧ critical J U' φ ∧
    U'.stageRegion=ball 0 d ∧ U'.graphRegion=ball 0 (d/2) ∧
    U'.driftLo=1/16 ∧ U'.driftHi=3 ∧
    (∀ x, |x|≤3*U.δ → φ x=x^2) ∧
    (∀ w v, |v|≤old.strip+2 → sat w v=v) ∧
    ∀ r∈Ioc 0 R, ∃ (Sf : Wing→Plane→ℝ) (f : Selection)
      (refg : Wing→Plane→ℝ→Plane) (g : Wing→State→ℝ→State),
      flowOK U' φ J r f ∧ enhanced U' φ J r B_enh ℓ_enh f ∧
      (∀ w, FlowCollarData J U φ w d r B (Sf w) ∧
        f.m w=(fun x L=>φ x+r^2*Sf w (x,L)) ∧
        TransitionReferenceWing F J φ U w d r B old (Sf w) ∧
        ReferenceTimePaths w (r^2) old.κ H₀ Kref (buf w).χ₁ (Sf w) (refg w) ∧
        AmbientTimeData w (r^2) old.κ H₀ K γ (buf w).χ₁ (Sf w) (sat w) (g w) (refg w) ∧
        (∀ p∈normalStrip (Sf w), (buf w).χ₀ p.1≠0 →
          ∃ y : ℝ→Plane, y 0=chartInput φ (r^2) p.2 p.1 ∧
            (∀ t∈Icc (-(2*H₀)) (2*H₀), ‖y t‖≤3*d/4 ∧
              HasDerivAt y (vector J (r^2) (r^2*p.1.2) (y t)) t) ∧
            ∀ h∈Icc (-(2*H₀)) (2*H₀), dividedEndpoint φ (r^2) p.1 (y (w.sign*h))=g w p h)) ∧
      ∀ θ : F.Param, ∃ V : Wing→Plane→ℝ,
        (∀ w z, continuousNormalOperator w (r^2) old.κ (buf w).χ₁ (Sf w) (V w) z=
          commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
            (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w) z) ∧
        (∀ w : Wing,
          let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
            (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
          let c := completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)
          boundedJointJet 5 MR R3 ∧ boundedJointJet 4 Mv (V w) ∧
          (∀ Y : Plane→ℝ, Differentiable ℝ Y → (∃ A, ∀ z, |Y z|≤A) →
            (∀ z, continuousNormalOperator w (r^2) old.κ (buf w).χ₁ (Sf w) Y z=R3 z) → Y=V w) ∧
          ∀ h∈Icc 0 H₀, ∀ z,
            V w z-normalTransport c (refg w) h (V w) z=
              (∫ t in 0..h, normalTransport c (refg w) t R3 z) ∧
            |V w z-normalTransport c (refg w) h (V w) z-h*R3 z|≤MR*(Kref+MC)*h^2) ∧
        ∀ h∈Ioc 0 H, ∀ w : Wing,
          let RK := originalMap (F.atParam θ) J φ w d (r^2) h
          let time := fun p=>g w p h
          let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
          let P_ref := referenceCommonStep (F.atParam θ) J φ w d (r^2) h (buf w).χ₀ (Sf w) (refg w)
          let c := completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)
          (∀ p : State, |p.2|<old.strip+2 →
            FiniteJetBound 1 (D*h) (fun q=>P q-q) p ∧
            FiniteJetBound 1 (r^2*D*h) (fun q=>(P q).1-q.1) p ∧
            anchoredDifference (buf w).χ₀ (Sf w) (localDifference RK time) p=
              maskedDifference (buf w).χ₀ (localDifference RK time) p) ∧
          (∀ p∈normalStrip (Sf w),
            FiniteJetBound 1 (Cd*h^3) (fun q=>P q-time q) p ∧
            FiniteJetBound 1 (r^2*Cd*h^3) (fun q=>(P q).1-(time q).1) p ∧
            (p.1∈tsupport (buf w).χ₀ →
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*p.1.2)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1) ∧
              FiniteJetBound 1 (Cd*h^3) (fun q=>RK q-time q) p ∧
              FiniteJetBound 1 (r^2*Cd*h^3) (fun q=>(RK q).1-(time q).1) p)) ∧
          (∀ S : Plane→ℝ, ContDiff ℝ 1 S →
            (∀ z, (z,S z)∈normalStrip (Sf w)) →
            (∀ z u, |S z-S u|≤(B+1)*‖z-u‖) →
            ∃ σ : Plane→Plane,
              Function.LeftInverse σ (numericalGraphBase P S) ∧
              Function.RightInverse σ (numericalGraphBase P S) ∧
              (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧
              ∀ z, DifferentiableAt ℝ σ z ∧
                DifferentiableAt ℝ (numericalGraphHeight P S σ) z ∧
                ‖fderiv ℝ (numericalGraphHeight P S σ) z‖≤4*(B+1) ∧
                HasDerivAt (fun s : ℝ=>
                  (P (σ z,S (σ z)+s)).2-
                    numericalGraphHeight P S σ (P (σ z,S (σ z)+s)).1)
                  (numericalFixedTargetMultiplier P S σ z) 0 ∧
                |numericalFixedTargetMultiplier P S σ z|≤1-min old.κ (7*U.δ/8)*h/2) ∧
          (0≤1-min old.κ (7*U.δ/8)*h/2 ∧ 1-min old.κ (7*U.δ/8)*h/2<1) ∧
          NumericalInterpolationSecant P (Sf w) (B+1) (r^2*D*h) (1-min old.κ (7*U.δ/8)*h/2) ∧
          NumericalFirstJetConeInvariance P (Sf w) (r^2) h Av Aj B D ∧
          (∀ p∈normalStrip (Sf w),
            (P p).1.2=p.1.2 ∧
            ‖P p-time p‖≤E*h^2 ∧
            |(P p).2-Sf w (P p).1|≤1-γ*h/4 ∧
            ((buf w).χ₀ p.1=0 → P p=time p) ∧
            (p.1∈(buf w).core → P p=RK p) ∧
            ((buf w).χ₀ p.1≠0 →
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*p.1.2)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1))) ∧
          (∀ (S Y : Plane→ℝ) (E : ℝ),
            (∀ z, (z,S z)∈normalStrip (Sf w)) →
            (∀ z, (z,Y z)∈normalStrip (Sf w)) →
            (∀ z u, |S z-S u|≤(B+1)*‖z-u‖) →
            (∀ z u, |Y z-Y u|≤(B+1)*‖z-u‖) →
            (∀ z, |S z-Y z|≤E) →
            ∃ σ τ : Plane→Plane,
              Function.LeftInverse σ (numericalGraphBase P S) ∧ Function.RightInverse σ (numericalGraphBase P S) ∧
              Function.LeftInverse τ (numericalGraphBase P Y) ∧ Function.RightInverse τ (numericalGraphBase P Y) ∧
              (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧ (∀ z u, ‖τ z-τ u‖≤2*‖z-u‖) ∧
              ∀ z, ‖σ z-τ z‖≤2*(r^2*D*h)*E) ∧
          (∀ z : Plane, P (z,Sf w z)=P_ref z ∧
            |(P (z,Sf w z)).2-Sf w (P (z,Sf w z)).1-r^2*h^2*
              (V w (P (z,Sf w z)).1-normalTransport c (refg w) h (V w) (P (z,Sf w z)).1)|≤Cr*h^4*r^2) ∧
          (∃ σ : Plane→Plane,
            Function.LeftInverse σ (numericalGraphBase P (Sf w)) ∧
            Function.RightInverse σ (numericalGraphBase P (Sf w)) ∧
            ∀ z : Plane,
              let v := (P (σ z,Sf w (σ z))).2
              let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
                (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
              let correction := r^2*h^2*(V w z-normalTransport c (refg w) h (V w) z)
              |v-Sf w z-h^3*r^2*R3 z|≤Cr*h^4*r^2 ∧
              |v-Sf w z-correction|≤Cr*h^4*r^2 ∧
              |(liftHeight φ (r^2) z.1 v).2-(liftHeight φ (r^2) z.1 (Sf w z+correction)).2|≤Cr*h^4*r^4) ∧
          (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
            x∈collarFirstEntry U' w r h ∧
            ∀ v, ((x,L),v)∈normalStrip (Sf w) → P ((x,L),v)=RK ((x,L),v)) ∧
          ∃ (S : Plane →ᵇ ℝ) (σ : Plane→Plane),
            C1ClosedConeFixedGraphData P (Sf w) (r^2) h Av Aj B S σ ∧
            (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
              let p : State := ((x,L),S (x,L))
              RK p=P p ∧ (RK p).2=S (RK p).1 ∧ (RK p).1.2=L ∧
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*L)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1) ∧
              chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1=
                liftHeight φ (r^2) (RK p).1.1 (S (RK p).1) ∧
              |(liftHeight φ (r^2) x (S (x,L))).2-f.m w x L|≤Av*h^2*r^4) ∧
            let Sc := correctedReferenceGraph (Sf w) (V w) (r^2) h
            ContDiff ℝ 1 Sc ∧ (∀ z, (z,Sc z)∈normalStrip (Sf w)) ∧
            (∀ z u, |Sc z-Sc u|≤(B+1)*‖z-u‖) ∧
            (∃ τ : Plane→Plane,
              Function.LeftInverse τ (numericalGraphBase P Sc) ∧
              Function.RightInverse τ (numericalGraphBase P Sc) ∧
              ContDiff ℝ 1 τ ∧ (∀ z u, ‖τ z-τ u‖≤2*‖z-u‖) ∧
              (∀ z,
                ‖τ z-refg w z (-h)‖≤correctedSourceBudget (B+1) D Cd Mv*h^3*r^2 ∧
                |numericalGraphHeight P Sc τ z-Sc z|≤Cres*h^4*r^2) ∧
              let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
                (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
              let res := fun z=>numericalGraphHeight P Sc τ z-Sc z
              let df := correctedTargetCubicDefectResidual (Sf w) (V w) R3 P time (r^2) h τ
              let Ctot := (2*((1+3*B)*Cd)*(B+1)+r^2*MR)*h^3+Ct*h^4*r^2
              ((fun s=>relativeNormalOutput Sc P (s,Sc s))=res ∘ numericalGraphBase P Sc) ∧
              ∀ z,
                FiniteJetBound 1 (Ct*h^4*r^2) (correctedTargetTransportResidual (Sf w) (V w) R3 time (r^2) h τ) z ∧
                FiniteJetBound 1 Ctot res z ∧
                FiniteJetBound 1 (r^2*Ctot)
                  (fun u=>(liftHeight φ (r^2) u.1 (numericalGraphHeight P Sc τ u)).2-
                    (liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
                ‖fderiv ℝ res z‖≤‖fderiv ℝ df z‖+Ct*h^4*r^2 ∧
                ‖fderiv ℝ df z‖≤‖fderiv ℝ res z‖+Ct*h^4*r^2 ∧
                ‖fderiv ℝ (fun s=>relativeNormalOutput Sc P (s,Sc s)) z‖≤
                  (1+r^2*D*h*(B+1))*‖fderiv ℝ res (numericalGraphBase P Sc z)‖ ∧
                let a := Cubic.alpha (oriented (F.atParam θ) w)
                let b := Cubic.beta (oriented (F.atParam θ) w)
                let R := fun u=>P (u,Sc u)-time (u,Sc u)-
                  ((buf w).χ₀ u*(r^2*(w.sign*h)^3)) • affineCubicDivided (r^2) a b (Sf w) u
                FiniteJetBound 1 (r^2*Cinc*h^4) R z ∧
                FiniteJetBound 1 (r^4*Cbase*h^4) (fun u=>(R u).1) z ∧
                FiniteJetBound 1 (C17*h^4*r^2) df z ∧
                FiniteJetBound 1 ((C17+Ct)*h^4*r^2) res z ∧
                FiniteJetBound 1 ((C17+Ct)*h^4*r^4)
                  (fun u=>(liftHeight φ (r^2) u.1 (numericalGraphHeight P Sc τ u)).2-
                    (liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
                ‖numericalGraphBase P Sc (σ z)-z‖≤D*Ccorr*h^4*r^4 ∧
                ‖σ z-τ z‖≤2*D*Ccorr*h^4*r^4) ∧
            (∀ z, |S z-Sc z|≤Ccorr*h^3*r^2 ∧
              |(liftHeight φ (r^2) z.1 (S z)).2-(liftHeight φ (r^2) z.1 (Sc z)).2|≤Ccorr*h^3*r^4) ∧
            (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
              |(liftHeight φ (r^2) x (S (x,L))).2-f.m w x L-h^2*r^4*V w (x,L)|≤Ccorr*h^3*r^4) ∧
            let β := 1-r^2*D*h*(B+1)
            let q := 1-min old.κ (7*U.δ/8)*h/2
            let Err := fun z=>S z-Sc z
            let pre := fun s=>relativeNormalOutput Sc P (s,Sc s)
            0≤q ∧ q<β ∧ min old.κ (7*U.δ/8)*h/4≤β-q ∧
            (∀ z, β*‖fderiv ℝ Err z‖≤q*‖fderiv ℝ Err (σ z)‖+
              ‖fderiv ℝ pre (σ z)‖+(B+1)*correctedFibreDerivativeVariation P S Sc (σ z)) ∧
            (∀ p∈normalOpenStrip (Sf w), ∀ q∈normalOpenStrip (Sf w), p.1=q.1 →
              ‖fderiv ℝ P p-fderiv ℝ P q‖≤Cmap*h*‖p-q‖ ∧
              ‖fderiv ℝ (relativeNormalOutput Sc P) p-fderiv ℝ (relativeNormalOutput Sc P) q‖≤Cfibre*h*‖p-q‖) ∧
            (∀ z, (z,S z)∈normalOpenStrip (Sf w) ∧ (z,Sc z)∈normalOpenStrip (Sf w) ∧
              correctedFibreDerivativeVariation P S Sc z≤Cfibre*h*|S z-Sc z| ∧
              correctedFibreDerivativeVariation P S Sc z≤Cfibre*Ccorr*h^4*r^2) ∧
            (∀ z, FiniteJetBound 1 (C18*h^3*r^2) Err z ∧
              FiniteJetBound 1 (C18*h^3*r^4)
                (fun u=>(liftHeight φ (r^2) u.1 (S u)).2-(liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
              FiniteJetBound 1 (C18*h^3*r^4)
                (fun u=>(liftHeight φ (r^2) u.1 (S u)).2-f.m w u.1 u.2-h^2*r^4*V w u) z) ∧
            SameCompletedBridgeData (ρ:=ρ) (F.atParam θ) φ U' w d r h Kbridge P S σ

set_option maxHeartbeats 12000000 in
/-- The same R18 outer graph supplies the actual inward arc and
its physical orbits. Positive faces shrink only independently;
the retained stage ball, δ, first-entry strip and launch/zero
sections are unchanged. -/
theorem theorem_a_ii_ambient_actual_bridge_launch_with_room {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientBridgeLaunchWithRoom (ρ:=ρ) F := by
  classical
  unfold ActualAmbientBridgeLaunchWithRoom
  have parent := theorem_a_ii_ambient_corrected_fixed_graph_slope_with_room hΩ F
  unfold ActualAmbientCorrectedFixedGraphSlopeWithRoom at parent
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,Cmap,Cmapp,Cfibre,CfibreP,C18,C18p,
    U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,select⟩ := parent
  let U' := bridgeAdmissionGeometry U cap
  have δp := valid.1
  have A0 := zero_le_one.trans old.strip_one
  have W0 : 0≤|U.Llo|+|U.Lhi|+2 := by positivity
  let W := |U.Llo|+|U.Lhi|+2
  have Wp : 0<W := by unfold W; positivity
  have width (l : ℝ) (hl : l∈Icc U.Llo U.Lhi) : |l|≤W := abs_le.mpr
    ⟨by dsimp [W]; linarith only [hl.1,neg_abs_le U.Llo,abs_nonneg U.Lhi],
      by dsimp [W]; linarith only [hl.2,le_abs_self U.Lhi,abs_nonneg U.Llo]⟩
  let P₀ := 2*U.δ+W+3
  have P₀1 : 1≤P₀ := by dsimp [P₀]; linarith only [δp,Wp]
  have P₀p := zero_lt_one.trans_le P₀1
  have pb (p : State) (xb : |p.1.1|≤2*U.δ) (lb : p.1.2∈Icc U.Llo U.Lhi) (vb : |p.2|≤1) :
      ‖p‖≤P₀ := by
    rw [norm_prod_le_iff,norm_prod_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
    exact ⟨⟨xb.trans (by dsimp [P₀]; linarith), (width _ lb).trans (by dsimp [P₀]; linarith)⟩,
      vb.trans P₀1⟩
  obtain ⟨Ks,Ks1,stageRates⟩ := uniform_scaled_stage_rates P₀ P₀1
  obtain ⟨Kphy,Kphy1,phys⟩ := canonical_uniform_physical_jets (ρ:=ρ) d W Wp.le
  obtain ⟨Bt,Bt1,tables⟩ := family_cubic_bounds F
  have Ksp := zero_lt_one.trans_le Ks1
  have Kphyp := zero_lt_one.trans_le Kphy1
  have Btp := zero_lt_one.trans_le Bt1
  let Ls := B+1
  have Ls1 : 1≤Ls := by dsimp [Ls]; linarith
  let Cn := bridgeNormalRemainderBudget P₀ Bt (2*Bt*Ks)
  have Cnp : 0<Cn := by unfold Cn bridgeNormalRemainderBudget bridgeNormalStageBudget; positivity
  let Cstart := (W+old.strip*B)/U.δ+Av
  have Cstartp : 0<Cstart := by unfold Cstart; positivity
  let Fforce := W+Cn
  have Fp : 0<Fforce := by positivity
  let Bstart := Cstart+4*Fforce
  let Kbridge := Bstart+8*Fforce
  have Kbridgep : 0<Kbridge := by unfold Kbridge Bstart; positivity
  have criticalRoom : ‖((2*U.δ,(2*U.δ)^2):Plane)‖<d/2 := by
    have mem : 2*U.δ∈Icc (-2*U'.δ) (2*U'.δ) := ⟨by change -2*U.δ≤2*U.δ; linarith,le_rfl⟩
    have q := (crit.2.2 _ mem).2
    rw [graph,curve _ (by rw [abs_of_pos (by positivity : 0<2*U.δ)]; linarith),mem_ball,dist_zero_right] at q
    exact q
  let margin := d/2-‖((2*U.δ,(2*U.δ)^2):Plane)‖
  have marginp : 0<margin := sub_pos.mpr criticalRoom
  let R' := min R (min 1 (min margin (min (d/8) (1/(128*Kbridge)))))
  have R'p : 0<R' := by unfold R'; positivity
  let H' := min H (min 1 (min (1/(4*Bt*Ks)) (min (U.δ/(Bt*Ks)) (min (1/(8*Bt*P₀))
    (min (1/(2*Bt*Kphy)) (min (d/(4*Bt*Kphy)) (min (1/(16*(Bt*Ks)^2))
    (min (1/Cn) (min (1/(4*U.δ)) (min (U.δ/24) (1/(2*D*Ls))))))))))))
  have H'p : 0<H' := by unfold H'; positivity
  have faces : H'≤H ∧ H'≤1 ∧ H'≤1/(4*Bt*Ks) ∧ H'≤U.δ/(Bt*Ks) ∧ H'≤1/(8*Bt*P₀) ∧
      H'≤1/(2*Bt*Kphy) ∧ H'≤d/(4*Bt*Kphy) ∧ H'≤1/(16*(Bt*Ks)^2) ∧ H'≤1/Cn ∧
      H'≤1/(4*U.δ) ∧ H'≤U.δ/24 ∧ H'≤1/(2*D*Ls) := by
    have e : H'≤H' := le_rfl
    simpa only [H',le_min_iff] using e
  obtain ⟨hH,hOne,hKs,hMove,hPs,hPhy,hStay,hEuler,hCn,hδ,hRoom,hBase⟩ := faces
  refine ⟨R',R'p,H',H'p,H₀,hH.trans H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,Cmap,Cmapp,Cfibre,CfibreP,C18,C18p,Kbridge,Kbridgep,
    U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,?_⟩
  intro r hr
  have rp := hr.1
  have facesR : R'≤R ∧ R'≤1 ∧ R'≤margin ∧ R'≤d/8 ∧ R'≤1/(128*Kbridge) := by
    have e : R'≤R' := le_rfl
    simpa only [R',le_min_iff] using e
  obtain ⟨rR,rOne,rMargin,rBall,rTube⟩ := facesR
  have r1 := hr.2.trans rOne
  have νp : 0<r^2 := by positivity
  have ν1 : r^2≤1 := pow_le_one₀ rp.le r1
  have νr : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have νmargin := νr.trans (hr.2.trans rMargin)
  have νball := νr.trans (hr.2.trans rBall)
  have tubeSmall : Kbridge*r≤1/64 := by
    have e := (le_div_iff₀ (show 0<128*Kbridge by positivity)).mp (hr.2.trans rTube)
    nlinarith only [e]
  obtain ⟨Sf,f,refg,g,hflow,henh,refs,selected⟩ := select r ⟨rp,hr.2.trans rR⟩
  have ref (w : Wing) := (refs w).2.2.1
  have tangent (w : Wing) (z : Plane) (nz : (buf w).χ₁ z≠0) :=
    canonical_reference_buffer_tangent valid rp curve (ref w) ((old.cut w).plateau z ((buf w).support₁ z nz).1)
  refine ⟨Sf,f,refg,g,hflow,henh,refs,?_⟩
  intro θ
  obtain ⟨V,Vlaw,Vbounded,maps⟩ := selected θ
  refine ⟨V,Vlaw,Vbounded,?_⟩
  intro h hh w
  let T := F.atParam θ
  let RK := originalMap T (canonicalDatum ρ) φ w d (r^2) h
  let time := fun p=>g w p h
  let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
  let Sc := correctedReferenceGraph (Sf w) (V w) (r^2) h
  have hp := hh.1
  have hH' : h∈Ioc 0 H := ⟨hp,hh.2.trans hH⟩
  have h1 := hh.2.trans hOne
  have sg : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  have τabs : |w.sign*h|=h := by rw [abs_mul,sg,one_mul,abs_of_pos hp]
  have sm : h*Bt*Ks≤1/4 := by
    have e := (le_div_iff₀ (show 0<4*Bt*Ks by positivity)).mp (hh.2.trans hKs); nlinarith only [e]
  have smP : h*Bt*(4*P₀)≤1/2 := by
    have e := (le_div_iff₀ (show 0<8*Bt*P₀ by positivity)).mp (hh.2.trans hPs); nlinarith only [e]
  have smPhy : h*Bt*Kphy≤1/2 := by
    have e := (le_div_iff₀ (show 0<2*Bt*Kphy by positivity)).mp (hh.2.trans hPhy); nlinarith only [e]
  have stay : h*Bt*Kphy≤d/4 := by
    have e := (le_div_iff₀ (show 0<4*Bt*Kphy by positivity)).mp (hh.2.trans hStay); nlinarith only [e]
  have move : h*Bt*Ks≤U.δ := by
    have e := (le_div_iff₀ (show 0<Bt*Ks by positivity)).mp (hh.2.trans hMove); nlinarith only [e]
  have eSmall : h*(Bt*Ks)^2≤1/16 := by
    have e := (le_div_iff₀ (show 0<16*(Bt*Ks)^2 by positivity)).mp (hh.2.trans hEuler); nlinarith only [e]
  have cSmall : Cn*h≤1 := by
    have e := (le_div_iff₀ Cnp).mp (hh.2.trans hCn); linarith only [e]
  have hδ' : 4*h*U.δ≤1 := by
    have e := (le_div_iff₀ (show 0<4*U.δ by positivity)).mp (hh.2.trans hδ); nlinarith only [e]
  have travel : 3*(h*r^2)≤U.δ/8 := by
    have e := hh.2.trans hRoom
    nlinarith only [e,mul_le_of_le_one_right hp.le ν1]
  have baseSmall : r^2*D*h*Ls≤1/2 := by
    have e := (le_div_iff₀ (show 0<2*D*Ls by positivity)).mp (hh.2.trans hBase)
    nlinarith only [e,mul_le_mul_of_nonneg_right ν1 (show 0≤D*h*Ls by positivity)]
  obtain ⟨ord₀,row₀,wt₀,ord₁,row₁,wt₁,_,_,_,_⟩ := tables θ
  have ord : orderTwo (oriented T w) := by cases w <;> first | exact ord₀ | exact ord₁
  have row : A06.RowBound (oriented T w).1 Bt := by cases w <;> first | exact row₀ | exact row₁
  have wt : ∑ i, |(oriented T w).2.1 i|≤Bt := by cases w <;> exact wt₀
  obtain ⟨sbd,slip,sreg⟩ := stageRates (r^2) ⟨νp.le,ν1⟩
  obtain ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,Sentry,scr,scs,scl,cand,fixval,corrEntry,
      q0,qgap,gap,recur,fibreMap,fibre,sharp⟩ := maps h hH' w
  refine ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,Sentry,scr,scs,scl,cand,fixval,corrEntry,
      q0,qgap,gap,recur,fibreMap,fibre,sharp,?_⟩
  have ss := Sdata.2.1.2.2.1
  have sl := Sdata.2.1.2.2.2
  have σleft := Sdata.2.2.2.1
  have σright := Sdata.2.2.2.2.1
  have fixed := Sdata.2.2.2.2.2.2.2.1
  have capS (z : Plane) : |S z|≤old.strip+1 := by
    have a := abs_add_le (S z-Sf w z) (Sf w z)
    rw [sub_add_cancel] at a
    have b : |S z-Sf w z|≤1 := ss z
    linarith only [a,b,(ref w).strip z]
  have physicalRoom (p : State) (xb : |p.1.1|≤2*U.δ) (vb : |p.2|≤1) :
      ‖chartInput φ (r^2) p.2 p.1‖≤d/2 := by
    have crv := curve p.1.1 (xb.trans (by linarith))
    have b : ‖((p.1.1,φ p.1.1):Plane)‖≤‖((2*U.δ,(2*U.δ)^2):Plane)‖ := by
      rw [crv,Prod.norm_def,Prod.norm_def]
      change max |p.1.1| |p.1.1^2|≤max |2*U.δ| |(2*U.δ)^2|
      rw [abs_of_nonneg (sq_nonneg p.1.1),abs_of_nonneg (sq_nonneg (2*U.δ)),abs_of_pos (by positivity : 0<2*U.δ)]
      exact max_le_max xb (by have a := pow_le_pow_left₀ (abs_nonneg _) xb 2; rwa [sq_abs] at a)
    have eq : chartInput φ (r^2) p.2 p.1=(p.1.1,φ p.1.1)+((0:ℝ),r^2*p.2) := by
      refine Prod.ext ?_ ?_
      · change p.1.1=p.1.1+0; ring
      · rfl
    rw [eq]
    have j := norm_add_le ((p.1.1,φ p.1.1):Plane) ((0:ℝ),r^2*p.2)
    have v : ‖((0:ℝ),r^2*p.2)‖≤r^2 := by
      rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg r)]
      exact (mul_le_mul_of_nonneg_left vb (sq_nonneg r)).trans_eq (mul_one _)
    have nm : r^2≤d/2-‖((2*U.δ,(2*U.δ)^2):Plane)‖ := νmargin
    linarith only [j,b,v,nm]
  have raw (p : State) (xb : |p.1.1|≤2*U.δ) (lb : p.1.2∈Icc U.Llo U.Lhi) (vb : |p.2|≤1) :
      let q := chartInput φ (r^2) p.2 p.1
      let y := advance T (canonicalDatum ρ) d (r^2) h p.1.2 w q
      (∀ dest, branch (oriented T w) (vector (canonicalDatum ρ) (r^2) (r^2*p.1.2)) U'.stageRegion w.sign h q dest↔dest=y) ∧
      dividedEndpoint φ (r^2) p.1 y=scaledDividedMap (oriented T w) (r^2) (w.sign*h) p := by
    have pbd := pb p xb lb vb
    have j := phys (r^2) ⟨νp.le,ν1⟩ p.1.2 (width _ lb)
    have vl (q s : Plane) (hq : ‖q‖≤d) (hs : ‖s‖≤d) :
      ‖vector (canonicalDatum ρ) (r^2) (r^2*p.1.2) q-vector (canonicalDatum ρ) (r^2) (r^2*p.1.2) s‖≤Kphy*‖q-s‖ :=
      (convex_closedBall (0:Plane) d).norm_image_sub_le_of_norm_fderiv_le
        (fun x hx=> (j x (by simpa using hx)).regular.differentiableAt (by decide))
        (fun x hx=>by rw [←norm_iteratedFDeriv_one]; exact (j x (by simpa using hx)).bound 1 (by decide))
        (show s∈closedBall 0 d by simpa using hs) (show q∈closedBall 0 d by simpa using hq)
    rw [region]
    exact canonical_bridge_scaled_readback (T:=T) (w:=w) νp hp.le dp Bt1 Ks1 Kphy1
      (physicalRoom p xb vb) νball (curve _ (xb.trans (by linarith))) (fun x hx=>curve x (by
        have a := abs_add_le (x-p.1.1) p.1.1
        rw [sub_add_cancel] at a
        have b := mul_le_mul_of_nonneg_right ν1 (show 0≤h*Bt*Ks by positivity)
        nlinarith only [a,hx,xb,b,move])) sm smPhy stay row wt
        (sbd p (by linarith)) (fun u v hu hv=>by simpa using slip p p (by linarith) (by linarith) u v hu hv)
        (fun q hq=>(j q hq).value) vl
  have drift (p : State) (xb : |p.1.1|≤2*U.δ) (lb : p.1.2∈Icc U.Llo U.Lhi) (center : |p.2+1/2|≤1/64) :
      let y := scaledDividedMap (oriented T w) (r^2) (w.sign*h) p
      outward w*(p.1.1-y.1.1)∈Icc (h*r^2/8) (3*(h*r^2)) := by
    have v : |p.2|≤1 := abs_le.mpr ⟨by linarith only [(abs_le.mp center).1],by linarith only [(abs_le.mp center).2]⟩
    have pbd := pb p xb lb v
    have j := scaled_stage_euler (T:=oriented T w) ord Ks1 Bt1 (by rw [τabs]; exact sm) row wt
      (sbd p (by linarith)) (fun u v hu hv=>by simpa using slip p p (by linarith) (by linarith) u v hu hv)
    exact canonical_scaled_bridge_drift νp.le hp.le center eSmall (by rw [τabs] at j; exact j)
  have damp (p : State) (xb : |p.1.1|≤2*U.δ) (lb : p.1.2∈Icc U.Llo U.Lhi) (center : |p.2+1/2|≤1/64)
      (pos : 0<outward w*p.1.1) :
      |(scaledDividedMap (oriented T w) (r^2) (w.sign*h) p).2+1/2|≤
        (1-h*(outward w*p.1.1)/4)*|p.2+1/2|+Fforce*h*r^2 := by
    have v : |p.2|≤1 := abs_le.mpr ⟨by linarith only [(abs_le.mp center).1],by linarith only [(abs_le.mp center).2]⟩
    have pbd := pb p xb lb v
    have j := canonical_bridge_normal_remainder_line (T:=oriented T w) (a:=0) νp.le ν1 hp.le h1 τabs P₀1 Bt1 Ks1
      pbd (by simp) sm smP ord row wt sbd slip sreg
    have a : |(scaledDividedMap (oriented T w) (r^2) (w.sign*h) p).2-p.2-(w.sign*h)*bridgeNormalRate (r^2) p|≤
        Cn*h^2*(|p.1.1| *|p.2+1/2|+r^2) := by
      simpa [Cn,bridgeDirectionalWeight,Real.norm_eq_abs] using j.value
    have u : outward w*p.1.1≤2*U.δ := by cases w <;> simp [outward] at pos ⊢ <;> linarith only [(abs_le.mp xb).1,(abs_le.mp xb).2]
    exact canonical_scaled_bridge_damping νp.le hp.le h1 Cnp.le Wp.le pos
      (by nlinarith only [mul_le_mul_of_nonneg_left u (show 0≤2*h by positivity),hδ']) cSmall (width _ lb) a
  have collar_center (z : Plane) (hz : z∈collar U.δ w×ˢ Icc U.Llo U.Lhi) : |S z+1/2|≤Cstart*r^2 := by
    have chi : (buf w).χ₀ z=1 := (buf w).core_one z ((buf w).core_collar hz)
    have one := (buf w).buffer z (by rw [chi]; norm_num) z (by rw [sub_self,norm_zero]; exact le_min mp.le (by norm_num))
    have dx : U.δ/2≤|z.1| := by
      cases w <;> have c := hz.1 <;> simp only [collar,mem_Icc] at c <;> linarith only [c.1,c.2,le_abs_self z.1,neg_abs_le z.1]
    have sx : |axisPartial (1,0) (Sf w) z|≤B := by
      have j := (axis_partial_jet (n:=5) (d:=(1,0)) (by norm_num [Prod.norm_def]) (ref w).joint).2 z 0 (by decide)
      simpa [norm_iteratedFDeriv_zero] using j
    have b := canonical_bridge_reference_center νp.le δp A0 Bp.le dx (width _ hz.2) ((ref w).strip z) sx
      (tangent w z (by rw [one]; norm_num))
    have c := Sdata.2.1.1 z
    have a := abs_add_le (S z-Sf w z) (Sf w z+1/2)
    rw [show S z-Sf w z+(Sf w z+1/2)=S z+1/2 by ring] at a
    have e := mul_le_mul_of_nonneg_right (show h^2≤1 from pow_le_one₀ hp.le h1) (show 0≤Av*r^2 by positivity)
    exact a.trans (by unfold Cstart; nlinarith only [b,c,e])
  intro l hl
  have fz (z : Plane) : (numericalGraphBase P S z).2=z.2 := (margins (z,S z) (ss z)).1
  have collarStep (u : ℝ) (hu : u∈Icc (U'.δ/2) (2*U'.δ)) :
      let p := collarGraphPoint φ (r^2) S (base w l u)
      let v := completedInwardRadius P S w l u
      u-v∈Icc (h*r^2/8) (3*(h*r^2)) ∧
      advance T (canonicalDatum ρ) d (r^2) h l w p=collarGraphPoint φ (r^2) S (base w l v) ∧
      ∀ y, branch (oriented T w) (vector (canonicalDatum ρ) (r^2) (r^2*l)) U'.stageRegion w.sign h p y↔
        y=advance T (canonicalDatum ρ) d (r^2) h l w p := by
    change u∈Icc (U.δ/2) (2*U.δ) at hu
    let z := base w l u
    let q : State := (z,S z)
    let p := collarGraphPoint φ (r^2) S z
    let v := completedInwardRadius P S w l u
    have hz : z∈collar U.δ w×ˢ Icc U.Llo U.Lhi := by
      refine ⟨?_,hl⟩
      cases w <;> simp only [z,base,outward,collar,mem_Icc,one_mul,neg_one_mul] <;> constructor <;> linarith only [hu.1,hu.2]
    have center := collar_center z hz
    have smallc : Cstart*r^2≤1/64 := by
      have a := mul_le_mul_of_nonneg_left νr Cstartp.le
      have b := mul_le_mul_of_nonneg_right (show Cstart≤Kbridge by unfold Kbridge Bstart; linarith only [Fp]) rp.le
      linarith only [tubeSmall,a,b]
    have cc := center.trans smallc
    have vb : |S z|≤1 := abs_le.mpr ⟨by linarith only [(abs_le.mp cc).1],by linarith only [(abs_le.mp cc).2]⟩
    have xb := collar_coordinate_bound valid w hz.1
    have b := raw q xb hz.2 vb
    let y := advance T (canonicalDatum ρ) d (r^2) h l w p
    have physRead : dividedEndpoint φ (r^2) z y=scaledDividedMap (oriented T w) (r^2) (w.sign*h) q := b.2
    have pq : P q=dividedEndpoint φ (r^2) z y := (margins q (ss z)).2.2.2.2.1 ((buf w).core_collar hz)
    have yd : base w l v=(P q).1 := OverlapOrbit.rebase (fz z)
    have vv : u-v∈Icc (h*r^2/8) (3*(h*r^2)) := by
      have j := drift q xb hz.2 cc
      change outward w*(z.1-(scaledDividedMap (oriented T w) (r^2) (w.sign*h) q).1.1)∈Icc _ _ at j
      rw [←physRead,←pq] at j
      have eq : u-v=outward w*(z.1-(P q).1.1) := by unfold v completedInwardRadius; change u-OverlapOrbit.radius w (P q).1=_; rw [←radius_base w l u]; unfold z OverlapOrbit.radius; ring
      exact eq ▸ j
    have full : y=collarGraphPoint φ (r^2) S (base w l v) := by
      rw [yd]
      have x : (P q).1.1=y.1 := congrArg (fun s : State=>s.1.1) pq
      have hgt : S (P q).1=dividedHeight φ (r^2) y := by
        rw [←fixed z]
        exact congrArg Prod.snd pq
      refine Prod.ext ?_ ?_
      · exact x.symm
      · dsimp [collarGraphPoint,chartInput,liftHeight]
        rw [hgt,x]
        unfold dividedHeight
        field_simp [rp.ne']; ring
    exact ⟨vv,full,b.1⟩
  obtain ⟨a,arange,ea,seam,fromEntry⟩ := actual_entry_to_fundamental_arc (ρ:=ρ) (T:=T) (U:=U') (w:=w)
    valid' rp hp hi (show 0≤r^2*D*h by positivity) Ls1 baseSmall travel capS sl (fun p hp=>(mapjets p hp).2.1)
      σleft σright fz collarStep
  let p := fun t=>collarGraphPoint φ (r^2) S (base w l t)
  have tube : PhysicalTube T (canonicalDatum ρ) φ U' w d r h l Fforce := by
    intro y loc excess
    change OverlapOrbit.radius w y∈Ioc 0 U.δ at loc
    let z : Plane := (y.1,l)
    let q : State := (z,dividedHeight φ (r^2) y)
    let v := advance T (canonicalDatum ρ) d (r^2) h l w y
    have rad := ActualInnerTube.radius_abs w y loc.1.le
    have xb : |y.1|≤2*U.δ := rad.trans_le (loc.2.trans (by change U.δ≤2*U.δ; linarith))
    have nz : y.1≠0 := by intro e; rw [e,abs_zero] at rad; linarith only [rad,loc.1]
    have gam := canonical_bridge_gamma (ρ:=ρ) (L:=l) curve (xb.trans_lt (by linarith)) nz
    have center : |q.2+1/2|≤1/64 := by
      unfold ActualInnerTube.excess at excess
      rw [gam] at excess
      simpa [q] using excess
    have vb : |q.2|≤1 := abs_le.mpr ⟨by linarith only [(abs_le.mp center).1],by linarith only [(abs_le.mp center).2]⟩
    have src : chartInput φ (r^2) q.2 z=y := by
      refine Prod.ext ?_ ?_
      · rfl
      · dsimp [chartInput,liftHeight,q,z,dividedHeight]
        field_simp [rp.ne']; ring
    have br := raw q xb hl vb
    have read : dividedEndpoint φ (r^2) z v=scaledDividedMap (oriented T w) (r^2) (w.sign*h) q := by
      have e := br.2
      change dividedEndpoint φ (r^2) z (advance T (canonicalDatum ρ) d (r^2) h l w (chartInput φ (r^2) q.2 z))=_ at e
      rwa [src] at e
    have j := drift q xb hl center
    change outward w*(y.1-(scaledDividedMap (oriented T w) (r^2) (w.sign*h) q).1.1)∈Icc _ _ at j
    rw [←read] at j
    have drop : OverlapOrbit.radius w y-OverlapOrbit.radius w v∈Icc (h*r^2/8) (3*(h*r^2)) := by
      change outward w*y.1-outward w*v.1∈Icc _ _
      rw [←mul_sub]; exact j
    refine ⟨?_,drop,?_⟩
    · intro dest
      have e := br.1 dest
      change branch (oriented T w) (vector (canonicalDatum ρ) (r^2) (r^2*l)) U'.stageRegion w.sign h (chartInput φ (r^2) q.2 z) dest↔
        dest=advance T (canonicalDatum ρ) d (r^2) h l w (chartInput φ (r^2) q.2 z) at e
      rwa [src] at e
    · intro positive
      have xn := ActualInnerTube.radius_abs w v positive.le
      have xbd : |v.1|≤U.δ := by rw [xn]; linarith only [drop.1,loc.2,mul_nonneg hp.le (sq_nonneg r)]
      have vn : v.1≠0 := by intro e; rw [e,abs_zero] at xn; linarith only [xn,positive]
      have g' := canonical_bridge_gamma (ρ:=ρ) (L:=l) curve (xbd.trans_lt (by linarith)) vn
      have e := damp q xb hl center (show 0<outward w*y.1 from loc.1)
      rw [←read,show q.2+1/2=ActualInnerTube.excess (canonicalDatum ρ) φ (r^2) l y by unfold ActualInnerTube.excess; rw [gam]; dsimp [q]; ring] at e
      change |ActualInnerTube.excess (canonicalDatum ρ) φ (r^2) l v|≤_
      have ge : ActualInnerTube.excess (canonicalDatum ρ) φ (r^2) l v=(dividedEndpoint φ (r^2) z v).2+1/2 := by
        unfold ActualInnerTube.excess
        rw [g']
        dsimp [dividedEndpoint]; ring
      rw [ge]
      exact e
  refine ⟨a,arange,ea,seam,?_⟩
  intro t ht
  obtain ⟨N,first,exit,inside,chain,edges⟩ := fromEntry t ht
  let u := fun i=>(completedOutwardRadius σ w l)^[i] t
  change t∈Icc (3*U.δ/4) a at ht
  change a∈Icc (3*U.δ/4+h*r^2/8) (3*U.δ/4+3*(h*r^2)) at arange
  have tp : 0<t := by linarith only [ht.1,δp]
  have td : t≤U.δ := by linarith only [ht.2,arange.2,travel,δp]
  have rad : OverlapOrbit.radius w (p t)=t := radius_base w l t
  have zt : base w l t∈collar U.δ w×ˢ Icc U.Llo U.Lhi := by
    refine ⟨?_,hl⟩
    cases w <;> simp only [base,outward,collar,mem_Icc,one_mul,neg_one_mul] <;> constructor <;> linarith only [ht.1,td,δp]
  have absx : |(p t).1|=t := ActualInnerTube.radius_abs w (p t) (rad.symm ▸ tp.le) |>.trans rad
  have nz : (p t).1≠0 := by intro e; rw [e,abs_zero] at absx; linarith only [absx,tp]
  have gam := canonical_bridge_gamma (ρ:=ρ) (L:=l) curve (absx.trans_lt (by linarith only [td,δp])) nz
  have eh : ActualInnerTube.excess (canonicalDatum ρ) φ (r^2) l (p t)=S (base w l t)+1/2 := by
    unfold ActualInnerTube.excess
    rw [gam]
    dsimp [p,collarGraphPoint,chartInput,liftHeight,dividedHeight]
    field_simp [rp.ne']; ring
  have ent : |ActualInnerTube.excess (canonicalDatum ρ) φ (r^2) l (p t)|≤Bstart*r := by
    rw [eh]
    have e := collar_center _ zt
    have b := mul_le_mul_of_nonneg_left νr Cstartp.le
    exact e.trans (by unfold Bstart; nlinarith only [b,mul_nonneg Fp.le rp.le])
  have timeRoom : h*U'.δ≤1 := by change h*U.δ≤1; linarith only [hδ']
  have startp : OverlapOrbit.radius w (p t)∈Ioc 0 U'.δ := by rw [rad]; exact ⟨tp,td⟩
  obtain ⟨M,kept⟩ := retain_on_fixed_bridge (p:=p t) rp hp Fp.le (show 4*Fforce≤Bstart by unfold Bstart; linarith)
    tubeSmall timeRoom startp ent tube
  have last : OverlapOrbit.radius w (orbit T (canonicalDatum ρ) d r h l w (p t) M)≤U'.δ/8 := by
    have v := (div_le_iff₀ rp).mp kept.terminal.2
    change _≤U.δ/8
    nlinarith only [v,travel]
  have Mp : 0<M := by
    by_contra! n
    obtain rfl := Nat.eq_zero_of_le_zero n
    change OverlapOrbit.radius w (p t)≤U.δ/8 at last
    linarith only [last,rad,ht.1,δp]
  refine ⟨N,first,exit,inside,chain,edges,M,Mp,kept,last,?_⟩
  intro i
  unfold orbit at chain ⊢
  rw [add_comm N i,Function.iterate_add_apply,chain]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

/-! Retained construction: MatchedCommonActualBridgeSection. -/
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction MeasureTheory
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

set_option maxHeartbeats 4000000 in
def ActualAmbientBridgeSectionWithRoom {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ H₀≥H, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0, ∃ Cd>0, ∃ Av>0, ∃ Aj>0,
    ∃ Mv>0, ∃ MR≥0, ∃ MC≥(1:ℝ), ∃ Cres>0, ∃ Ccorr>0,
    ∃ Ct>0, ∃ Cinc≥(0:ℝ), ∃ Cbase≥(0:ℝ), ∃ C17>0, ∃ Cmap>0, ∃ Cfibre>0, ∃ C18>0, ∃ Kbridge>0, ∃ Klaunch>0, ∃ Ccell>0, ∃ Csection>0,
    ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d>0,
    ∃ old : TransitionCompletion U, ∃ m>0, m≤U.δ/512 ∧
    ∃ buf : (w : Wing)→CompletionBuffer U w m, ∃ sat : Wing→ℝ→ℝ,
    let U' := bridgeAdmissionGeometry U cap
    RetainedOriginalDetuningRoom U ∧ U.valid ∧ U'.valid ∧ critical J U' φ ∧
    U'.stageRegion=ball 0 d ∧ U'.graphRegion=ball 0 (d/2) ∧
    U'.driftLo=1/16 ∧ U'.driftHi=3 ∧
    (∀ x, |x|≤3*U.δ → φ x=x^2) ∧
    (∀ w v, |v|≤old.strip+2 → sat w v=v) ∧
    ∀ r∈Ioc 0 R, ∃ (Sf : Wing→Plane→ℝ) (f : Selection)
      (refg : Wing→Plane→ℝ→Plane) (g : Wing→State→ℝ→State),
      flowOK U' φ J r f ∧ enhanced U' φ J r B_enh ℓ_enh f ∧
      (∀ w, FlowCollarData J U φ w d r B (Sf w) ∧
        f.m w=(fun x L=>φ x+r^2*Sf w (x,L)) ∧
        TransitionReferenceWing F J φ U w d r B old (Sf w) ∧
        ReferenceTimePaths w (r^2) old.κ H₀ Kref (buf w).χ₁ (Sf w) (refg w) ∧
        AmbientTimeData w (r^2) old.κ H₀ K γ (buf w).χ₁ (Sf w) (sat w) (g w) (refg w) ∧
        (∀ p∈normalStrip (Sf w), (buf w).χ₀ p.1≠0 →
          ∃ y : ℝ→Plane, y 0=chartInput φ (r^2) p.2 p.1 ∧
            (∀ t∈Icc (-(2*H₀)) (2*H₀), ‖y t‖≤3*d/4 ∧
              HasDerivAt y (vector J (r^2) (r^2*p.1.2) (y t)) t) ∧
            ∀ h∈Icc (-(2*H₀)) (2*H₀), dividedEndpoint φ (r^2) p.1 (y (w.sign*h))=g w p h)) ∧
      ∀ θ : F.Param, ∃ V : Wing→Plane→ℝ,
        (∀ w z, continuousNormalOperator w (r^2) old.κ (buf w).χ₁ (Sf w) (V w) z=
          commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
            (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w) z) ∧
        (∀ w : Wing,
          let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
            (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
          let c := completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)
          boundedJointJet 5 MR R3 ∧ boundedJointJet 4 Mv (V w) ∧
          (∀ Y : Plane→ℝ, Differentiable ℝ Y → (∃ A, ∀ z, |Y z|≤A) →
            (∀ z, continuousNormalOperator w (r^2) old.κ (buf w).χ₁ (Sf w) Y z=R3 z) → Y=V w) ∧
          ∀ h∈Icc 0 H₀, ∀ z,
            V w z-normalTransport c (refg w) h (V w) z=
              (∫ t in 0..h, normalTransport c (refg w) t R3 z) ∧
            |V w z-normalTransport c (refg w) h (V w) z-h*R3 z|≤MR*(Kref+MC)*h^2) ∧
        ∀ h∈Ioc 0 H, ∀ w : Wing,
          let RK := originalMap (F.atParam θ) J φ w d (r^2) h
          let time := fun p=>g w p h
          let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
          let P_ref := referenceCommonStep (F.atParam θ) J φ w d (r^2) h (buf w).χ₀ (Sf w) (refg w)
          let c := completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)
          (∀ p : State, |p.2|<old.strip+2 →
            FiniteJetBound 1 (D*h) (fun q=>P q-q) p ∧
            FiniteJetBound 1 (r^2*D*h) (fun q=>(P q).1-q.1) p ∧
            anchoredDifference (buf w).χ₀ (Sf w) (localDifference RK time) p=
              maskedDifference (buf w).χ₀ (localDifference RK time) p) ∧
          (∀ p∈normalStrip (Sf w),
            FiniteJetBound 1 (Cd*h^3) (fun q=>P q-time q) p ∧
            FiniteJetBound 1 (r^2*Cd*h^3) (fun q=>(P q).1-(time q).1) p ∧
            (p.1∈tsupport (buf w).χ₀ →
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*p.1.2)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1) ∧
              FiniteJetBound 1 (Cd*h^3) (fun q=>RK q-time q) p ∧
              FiniteJetBound 1 (r^2*Cd*h^3) (fun q=>(RK q).1-(time q).1) p)) ∧
          (∀ S : Plane→ℝ, ContDiff ℝ 1 S →
            (∀ z, (z,S z)∈normalStrip (Sf w)) →
            (∀ z u, |S z-S u|≤(B+1)*‖z-u‖) →
            ∃ σ : Plane→Plane,
              Function.LeftInverse σ (numericalGraphBase P S) ∧
              Function.RightInverse σ (numericalGraphBase P S) ∧
              (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧
              ∀ z, DifferentiableAt ℝ σ z ∧
                DifferentiableAt ℝ (numericalGraphHeight P S σ) z ∧
                ‖fderiv ℝ (numericalGraphHeight P S σ) z‖≤4*(B+1) ∧
                HasDerivAt (fun s : ℝ=>
                  (P (σ z,S (σ z)+s)).2-
                    numericalGraphHeight P S σ (P (σ z,S (σ z)+s)).1)
                  (numericalFixedTargetMultiplier P S σ z) 0 ∧
                |numericalFixedTargetMultiplier P S σ z|≤1-min old.κ (7*U.δ/8)*h/2) ∧
          (0≤1-min old.κ (7*U.δ/8)*h/2 ∧ 1-min old.κ (7*U.δ/8)*h/2<1) ∧
          NumericalInterpolationSecant P (Sf w) (B+1) (r^2*D*h) (1-min old.κ (7*U.δ/8)*h/2) ∧
          NumericalFirstJetConeInvariance P (Sf w) (r^2) h Av Aj B D ∧
          (∀ p∈normalStrip (Sf w),
            (P p).1.2=p.1.2 ∧
            ‖P p-time p‖≤E*h^2 ∧
            |(P p).2-Sf w (P p).1|≤1-γ*h/4 ∧
            ((buf w).χ₀ p.1=0 → P p=time p) ∧
            (p.1∈(buf w).core → P p=RK p) ∧
            ((buf w).χ₀ p.1≠0 →
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*p.1.2)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1))) ∧
          (∀ (S Y : Plane→ℝ) (E : ℝ),
            (∀ z, (z,S z)∈normalStrip (Sf w)) →
            (∀ z, (z,Y z)∈normalStrip (Sf w)) →
            (∀ z u, |S z-S u|≤(B+1)*‖z-u‖) →
            (∀ z u, |Y z-Y u|≤(B+1)*‖z-u‖) →
            (∀ z, |S z-Y z|≤E) →
            ∃ σ τ : Plane→Plane,
              Function.LeftInverse σ (numericalGraphBase P S) ∧ Function.RightInverse σ (numericalGraphBase P S) ∧
              Function.LeftInverse τ (numericalGraphBase P Y) ∧ Function.RightInverse τ (numericalGraphBase P Y) ∧
              (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧ (∀ z u, ‖τ z-τ u‖≤2*‖z-u‖) ∧
              ∀ z, ‖σ z-τ z‖≤2*(r^2*D*h)*E) ∧
          (∀ z : Plane, P (z,Sf w z)=P_ref z ∧
            |(P (z,Sf w z)).2-Sf w (P (z,Sf w z)).1-r^2*h^2*
              (V w (P (z,Sf w z)).1-normalTransport c (refg w) h (V w) (P (z,Sf w z)).1)|≤Cr*h^4*r^2) ∧
          (∃ σ : Plane→Plane,
            Function.LeftInverse σ (numericalGraphBase P (Sf w)) ∧
            Function.RightInverse σ (numericalGraphBase P (Sf w)) ∧
            ∀ z : Plane,
              let v := (P (σ z,Sf w (σ z))).2
              let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
                (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
              let correction := r^2*h^2*(V w z-normalTransport c (refg w) h (V w) z)
              |v-Sf w z-h^3*r^2*R3 z|≤Cr*h^4*r^2 ∧
              |v-Sf w z-correction|≤Cr*h^4*r^2 ∧
              |(liftHeight φ (r^2) z.1 v).2-(liftHeight φ (r^2) z.1 (Sf w z+correction)).2|≤Cr*h^4*r^4) ∧
          (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
            x∈collarFirstEntry U' w r h ∧
            ∀ v, ((x,L),v)∈normalStrip (Sf w) → P ((x,L),v)=RK ((x,L),v)) ∧
          ∃ (S : Plane →ᵇ ℝ) (σ : Plane→Plane),
            C1ClosedConeFixedGraphData P (Sf w) (r^2) h Av Aj B S σ ∧
            (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
              let p : State := ((x,L),S (x,L))
              RK p=P p ∧ (RK p).2=S (RK p).1 ∧ (RK p).1.2=L ∧
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*L)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1) ∧
              chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1=
                liftHeight φ (r^2) (RK p).1.1 (S (RK p).1) ∧
              |(liftHeight φ (r^2) x (S (x,L))).2-f.m w x L|≤Av*h^2*r^4) ∧
            let Sc := correctedReferenceGraph (Sf w) (V w) (r^2) h
            ContDiff ℝ 1 Sc ∧ (∀ z, (z,Sc z)∈normalStrip (Sf w)) ∧
            (∀ z u, |Sc z-Sc u|≤(B+1)*‖z-u‖) ∧
            (∃ τ : Plane→Plane,
              Function.LeftInverse τ (numericalGraphBase P Sc) ∧
              Function.RightInverse τ (numericalGraphBase P Sc) ∧
              ContDiff ℝ 1 τ ∧ (∀ z u, ‖τ z-τ u‖≤2*‖z-u‖) ∧
              (∀ z,
                ‖τ z-refg w z (-h)‖≤correctedSourceBudget (B+1) D Cd Mv*h^3*r^2 ∧
                |numericalGraphHeight P Sc τ z-Sc z|≤Cres*h^4*r^2) ∧
              let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
                (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
              let res := fun z=>numericalGraphHeight P Sc τ z-Sc z
              let df := correctedTargetCubicDefectResidual (Sf w) (V w) R3 P time (r^2) h τ
              let Ctot := (2*((1+3*B)*Cd)*(B+1)+r^2*MR)*h^3+Ct*h^4*r^2
              ((fun s=>relativeNormalOutput Sc P (s,Sc s))=res ∘ numericalGraphBase P Sc) ∧
              ∀ z,
                FiniteJetBound 1 (Ct*h^4*r^2) (correctedTargetTransportResidual (Sf w) (V w) R3 time (r^2) h τ) z ∧
                FiniteJetBound 1 Ctot res z ∧
                FiniteJetBound 1 (r^2*Ctot)
                  (fun u=>(liftHeight φ (r^2) u.1 (numericalGraphHeight P Sc τ u)).2-
                    (liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
                ‖fderiv ℝ res z‖≤‖fderiv ℝ df z‖+Ct*h^4*r^2 ∧
                ‖fderiv ℝ df z‖≤‖fderiv ℝ res z‖+Ct*h^4*r^2 ∧
                ‖fderiv ℝ (fun s=>relativeNormalOutput Sc P (s,Sc s)) z‖≤
                  (1+r^2*D*h*(B+1))*‖fderiv ℝ res (numericalGraphBase P Sc z)‖ ∧
                let a := Cubic.alpha (oriented (F.atParam θ) w)
                let b := Cubic.beta (oriented (F.atParam θ) w)
                let R := fun u=>P (u,Sc u)-time (u,Sc u)-
                  ((buf w).χ₀ u*(r^2*(w.sign*h)^3)) • affineCubicDivided (r^2) a b (Sf w) u
                FiniteJetBound 1 (r^2*Cinc*h^4) R z ∧
                FiniteJetBound 1 (r^4*Cbase*h^4) (fun u=>(R u).1) z ∧
                FiniteJetBound 1 (C17*h^4*r^2) df z ∧
                FiniteJetBound 1 ((C17+Ct)*h^4*r^2) res z ∧
                FiniteJetBound 1 ((C17+Ct)*h^4*r^4)
                  (fun u=>(liftHeight φ (r^2) u.1 (numericalGraphHeight P Sc τ u)).2-
                    (liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
                ‖numericalGraphBase P Sc (σ z)-z‖≤D*Ccorr*h^4*r^4 ∧
                ‖σ z-τ z‖≤2*D*Ccorr*h^4*r^4) ∧
            (∀ z, |S z-Sc z|≤Ccorr*h^3*r^2 ∧
              |(liftHeight φ (r^2) z.1 (S z)).2-(liftHeight φ (r^2) z.1 (Sc z)).2|≤Ccorr*h^3*r^4) ∧
            (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
              |(liftHeight φ (r^2) x (S (x,L))).2-f.m w x L-h^2*r^4*V w (x,L)|≤Ccorr*h^3*r^4) ∧
            let β := 1-r^2*D*h*(B+1)
            let q := 1-min old.κ (7*U.δ/8)*h/2
            let Err := fun z=>S z-Sc z
            let pre := fun s=>relativeNormalOutput Sc P (s,Sc s)
            0≤q ∧ q<β ∧ min old.κ (7*U.δ/8)*h/4≤β-q ∧
            (∀ z, β*‖fderiv ℝ Err z‖≤q*‖fderiv ℝ Err (σ z)‖+
              ‖fderiv ℝ pre (σ z)‖+(B+1)*correctedFibreDerivativeVariation P S Sc (σ z)) ∧
            (∀ p∈normalOpenStrip (Sf w), ∀ q∈normalOpenStrip (Sf w), p.1=q.1 →
              ‖fderiv ℝ P p-fderiv ℝ P q‖≤Cmap*h*‖p-q‖ ∧
              ‖fderiv ℝ (relativeNormalOutput Sc P) p-fderiv ℝ (relativeNormalOutput Sc P) q‖≤Cfibre*h*‖p-q‖) ∧
            (∀ z, (z,S z)∈normalOpenStrip (Sf w) ∧ (z,Sc z)∈normalOpenStrip (Sf w) ∧
              correctedFibreDerivativeVariation P S Sc z≤Cfibre*h*|S z-Sc z| ∧
              correctedFibreDerivativeVariation P S Sc z≤Cfibre*Ccorr*h^4*r^2) ∧
            (∀ z, FiniteJetBound 1 (C18*h^3*r^2) Err z ∧
              FiniteJetBound 1 (C18*h^3*r^4)
                (fun u=>(liftHeight φ (r^2) u.1 (S u)).2-(liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
              FiniteJetBound 1 (C18*h^3*r^4)
                (fun u=>(liftHeight φ (r^2) u.1 (S u)).2-f.m w u.1 u.2-h^2*r^4*V w u) z) ∧
            SameCompletedBridgeData (ρ:=ρ) (F.atParam θ) φ U' w d r h Kbridge P S σ ∧
            (∀ z∈collar U'.δ w×ˢ Icc U'.Llo U'.Lhi, |axisPartial (1,0) S z|≤Klaunch*r^2) ∧
            SameCompletedSectionData (ρ:=ρ) (F.atParam θ) φ U' w d r h Kbridge Ccell Csection P S σ

set_option maxHeartbeats 10000000 in
/-- The actual R19 witness, unchanged except for independently
smaller positive parameter faces, has a common ordered phase stack
and a unique physical zero-section phase on each wing. -/
theorem theorem_a_ii_ambient_actual_bridge_section_with_room {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientBridgeSectionWithRoom (ρ:=ρ) F := by
  classical
  unfold ActualAmbientBridgeSectionWithRoom
  have parent := theorem_a_ii_ambient_actual_bridge_launch_with_room hΩ F
  unfold ActualAmbientBridgeLaunchWithRoom at parent
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,Cmap,Cmapp,Cfibre,CfibreP,C18,C18p,Kbridge,Kbridgep,
    U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,select⟩ := parent
  let U' := bridgeAdmissionGeometry U cap
  have δp := valid.1
  let W := |U.Llo|+|U.Lhi|+2
  have Wp : 0<W := by unfold W; positivity
  have width (l : ℝ) (hl : l∈Icc U.Llo U.Lhi) : |l|≤W := abs_le.mpr
    ⟨by dsimp [W]; linarith only [hl.1,neg_abs_le U.Llo,abs_nonneg U.Lhi],
      by dsimp [W]; linarith only [hl.2,le_abs_self U.Lhi,abs_nonneg U.Llo]⟩
  have A0 := zero_le_one.trans old.strip_one
  let Kla := bridgeReferenceSlopeBudget U.δ old.strip B W+Mv+C18
  have Klap : 0<Kla := by unfold Kla bridgeReferenceSlopeBudget; positivity
  obtain ⟨Rj,Rjp,Hj,Hjp,Cj,Cjp,Rj1,Hj1,jets⟩ :=
    uniform_canonical_bridge_celljets (ρ:=ρ) F valid' dp Kbridgep.le crit graph curve
  let Bph := 8*Cj+4+Kla
  let Gph := 16*(2*Cj+1)
  let Csec := Cj*(1+Bph+Gph)+Bph+3*Gph+Cj
  have Bphp : 0<Bph := by unfold Bph; positivity
  have Bph1 : 1≤Bph := by unfold Bph; linarith only [Cjp,Klap]
  have Gphp : 0<Gph := by unfold Gph; positivity
  have Csecp : 0<Csec := by unfold Csec; positivity
  let R' := min R (min Rj (min (1/2) (min (1/(128*Kbridge)) (1/(Cj*(1+Bph+Gph)^2)))))
  let H' := min H (min Hj (U.δ/24))
  have R'p : 0<R' := by unfold R'; positivity
  have H'p : 0<H' := by unfold H'; positivity
  have rfaces : R'≤R ∧ R'≤Rj ∧ R'≤1/2 ∧ R'≤1/(128*Kbridge) ∧ R'≤1/(Cj*(1+Bph+Gph)^2) := by
    have e : R'≤R' := le_rfl
    simpa only [R',le_min_iff] using e
  obtain ⟨rR,rJ,rHalf,rTube,rSmall⟩ := rfaces
  have hfaces : H'≤H ∧ H'≤Hj ∧ H'≤U.δ/24 := by
    have e : H'≤H' := le_rfl
    simpa only [H',le_min_iff] using e
  obtain ⟨hH,hJ,hRoom⟩ := hfaces
  refine ⟨R',R'p,H',H'p,H₀,hH.trans H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,Cmap,Cmapp,Cfibre,CfibreP,C18,C18p,Kbridge,Kbridgep,
    Kla,Klap,Cj,Cjp,Csec,Csecp,U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,?_⟩
  intro r hr
  have rp := hr.1
  have rj : r∈Ioc 0 Rj := ⟨rp,hr.2.trans rJ⟩
  have half := hr.2.trans rHalf
  have r1 := rj.2.trans Rj1
  have ν1 : r^2≤1 := pow_le_one₀ rp.le r1
  have kr : Kbridge*r≤1/128 := by
    have e := (le_div_iff₀ (show 0<128*Kbridge by positivity)).mp (hr.2.trans rTube)
    linarith only [e]
  have small : Cj*r*(1+Bph+Gph)^2≤1 := by
    have e := (le_div_iff₀ (show 0<Cj*(1+Bph+Gph)^2 by positivity)).mp (hr.2.trans rSmall)
    nlinarith only [e]
  obtain ⟨Sf,f,refg,g,hflow,henh,refs,selected⟩ := select r ⟨rp,hr.2.trans rR⟩
  refine ⟨Sf,f,refg,g,hflow,henh,refs,?_⟩
  intro θ
  obtain ⟨V,Vlaw,Vbounded,maps⟩ := selected θ
  refine ⟨V,Vlaw,Vbounded,?_⟩
  intro h hh w
  let T := F.atParam θ
  let RK := originalMap T (canonicalDatum ρ) φ w d (r^2) h
  let time := fun p=>g w p h
  let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
  have hp := hh.1
  have hj : h∈Ioc 0 Hj := ⟨hp,hh.2.trans hJ⟩
  have h1 := hj.2.trans Hj1
  have mesh : h*r≤1/2 := (mul_le_of_le_one_left rp.le h1).trans half
  have room : 3*(h*r^2)≤U'.δ/8 := by
    change 3*(h*r^2)≤U.δ/8
    have e := hh.2.trans hRoom
    nlinarith only [e,mul_le_of_le_one_right hp.le ν1]
  obtain ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,Sentry,scr,scs,scl,cand,fixval,corrEntry,
    q0,qgap,gap,recur,fibreMap,fibre,sharp,bridgeData⟩ := maps h ⟨hp,hh.2.trans hH⟩ w
  have ref := (refs w).2.2.1
  have sreg : ContDiff ℝ 1 S := Sdata.2.2.1.1
  have sharpLaunch (z : Plane) (hz : z∈collar U'.δ w×ˢ Icc U'.Llo U'.Lhi) :
      |axisPartial (1,0) S z|≤Kla*r^2 := by
    have s := canonical_reference_launch_slope valid rp Bp.le mp curve ref (buf w) hz (width _ hz.2)
    exact corrected_bridge_launch_spatial_slope (sq_nonneg r) hp.le h1 Mvp.le C18p.le
      (ref.joint.1.differentiable (by decide) z) (sreg.differentiable (by decide) z) (Vbounded w).2.1 s (sharp z).1
  refine ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,Sentry,scr,scs,scl,cand,fixval,corrEntry,
    q0,qgap,gap,recur,fibreMap,fibre,sharp,bridgeData,sharpLaunch,?_⟩
  have seed (z : Plane) (hz : z∈collar U'.δ w×ˢ Icc U'.Llo U'.Lhi) :
      |axisPartial (1,0) S z|≤Bph := by
    exact (sharpLaunch z hz).trans ((mul_le_of_le_one_right Klap.le ν1).trans
      (by unfold Bph; linarith only [Cjp]))
  have frozen (z : Plane) : (numericalGraphBase P S z).2=z.2 :=
    (margins (z,S z) (Sdata.2.1.2.2.1 z)).1
  exact section_from_same_completed_bridge rp hp valid'.1 Cjp.le Bph1
    (by unfold Bph; linarith only [Klap]) (show 16*(2*Cj+1)≤Gph from le_rfl)
    small mesh kr room curve Sdata.2.2.2.1 Sdata.2.2.2.2.1 frozen sreg seed
    (jets r rj h hj θ w) bridgeData

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

/-! Retained construction: MatchedCommonActualBridgeAdmission. -/
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction MeasureTheory
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

set_option maxHeartbeats 4000000 in
def ActualAmbientBridgeAdmissionWithRoom {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ H₀≥H, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0, ∃ Cd>0, ∃ Av>0, ∃ Aj>0,
    ∃ Mv>0, ∃ MR≥0, ∃ MC≥(1:ℝ), ∃ Cres>0, ∃ Ccorr>0,
    ∃ Ct>0, ∃ Cinc≥(0:ℝ), ∃ Cbase≥(0:ℝ), ∃ C17>0, ∃ Cmap>0, ∃ Cfibre>0, ∃ C18>0, ∃ Kbridge>0, ∃ Klaunch>0, ∃ Ccell>0, ∃ Csection>0, ∃ η>0,
    ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d>0,
    ∃ old : TransitionCompletion U, ∃ m>0, m≤U.δ/512 ∧
    ∃ buf : (w : Wing)→CompletionBuffer U w m, ∃ sat : Wing→ℝ→ℝ,
    let U' := bridgeAdmissionGeometry U cap
    RetainedOriginalDetuningRoom U ∧ U.valid ∧ U'.valid ∧ critical J U' φ ∧
    U'.stageRegion=ball 0 d ∧ U'.graphRegion=ball 0 (d/2) ∧
    U'.driftLo=1/16 ∧ U'.driftHi=3 ∧
    (∀ x, |x|≤3*U.δ → φ x=x^2) ∧
    (∀ w v, |v|≤old.strip+2 → sat w v=v) ∧ η≤U.δ/8 ∧
    ∀ r∈Ioc 0 R, ∃ (Sf : Wing→Plane→ℝ) (f : Selection)
      (refg : Wing→Plane→ℝ→Plane) (g : Wing→State→ℝ→State),
      flowOK U' φ J r f ∧ enhanced U' φ J r B_enh ℓ_enh f ∧
      (∀ w, FlowCollarData J U φ w d r B (Sf w) ∧
        f.m w=(fun x L=>φ x+r^2*Sf w (x,L)) ∧
        TransitionReferenceWing F J φ U w d r B old (Sf w) ∧
        ReferenceTimePaths w (r^2) old.κ H₀ Kref (buf w).χ₁ (Sf w) (refg w) ∧
        AmbientTimeData w (r^2) old.κ H₀ K γ (buf w).χ₁ (Sf w) (sat w) (g w) (refg w) ∧
        (∀ p∈normalStrip (Sf w), (buf w).χ₀ p.1≠0 →
          ∃ y : ℝ→Plane, y 0=chartInput φ (r^2) p.2 p.1 ∧
            (∀ t∈Icc (-(2*H₀)) (2*H₀), ‖y t‖≤3*d/4 ∧
              HasDerivAt y (vector J (r^2) (r^2*p.1.2) (y t)) t) ∧
            ∀ h∈Icc (-(2*H₀)) (2*H₀), dividedEndpoint φ (r^2) p.1 (y (w.sign*h))=g w p h)) ∧
      ∀ θ : F.Param, ∃ V : Wing→Plane→ℝ,
        (∀ w z, continuousNormalOperator w (r^2) old.κ (buf w).χ₁ (Sf w) (V w) z=
          commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
            (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w) z) ∧
        (∀ w : Wing,
          let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
            (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
          let c := completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)
          boundedJointJet 5 MR R3 ∧ boundedJointJet 4 Mv (V w) ∧
          (∀ Y : Plane→ℝ, Differentiable ℝ Y → (∃ A, ∀ z, |Y z|≤A) →
            (∀ z, continuousNormalOperator w (r^2) old.κ (buf w).χ₁ (Sf w) Y z=R3 z) → Y=V w) ∧
          ∀ h∈Icc 0 H₀, ∀ z,
            V w z-normalTransport c (refg w) h (V w) z=
              (∫ t in 0..h, normalTransport c (refg w) t R3 z) ∧
            |V w z-normalTransport c (refg w) h (V w) z-h*R3 z|≤MR*(Kref+MC)*h^2) ∧
        ∀ h∈Ioc 0 H, ∀ w : Wing,
          let RK := originalMap (F.atParam θ) J φ w d (r^2) h
          let time := fun p=>g w p h
          let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
          let P_ref := referenceCommonStep (F.atParam θ) J φ w d (r^2) h (buf w).χ₀ (Sf w) (refg w)
          let c := completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)
          (∀ p : State, |p.2|<old.strip+2 →
            FiniteJetBound 1 (D*h) (fun q=>P q-q) p ∧
            FiniteJetBound 1 (r^2*D*h) (fun q=>(P q).1-q.1) p ∧
            anchoredDifference (buf w).χ₀ (Sf w) (localDifference RK time) p=
              maskedDifference (buf w).χ₀ (localDifference RK time) p) ∧
          (∀ p∈normalStrip (Sf w),
            FiniteJetBound 1 (Cd*h^3) (fun q=>P q-time q) p ∧
            FiniteJetBound 1 (r^2*Cd*h^3) (fun q=>(P q).1-(time q).1) p ∧
            (p.1∈tsupport (buf w).χ₀ →
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*p.1.2)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1) ∧
              FiniteJetBound 1 (Cd*h^3) (fun q=>RK q-time q) p ∧
              FiniteJetBound 1 (r^2*Cd*h^3) (fun q=>(RK q).1-(time q).1) p)) ∧
          (∀ S : Plane→ℝ, ContDiff ℝ 1 S →
            (∀ z, (z,S z)∈normalStrip (Sf w)) →
            (∀ z u, |S z-S u|≤(B+1)*‖z-u‖) →
            ∃ σ : Plane→Plane,
              Function.LeftInverse σ (numericalGraphBase P S) ∧
              Function.RightInverse σ (numericalGraphBase P S) ∧
              (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧
              ∀ z, DifferentiableAt ℝ σ z ∧
                DifferentiableAt ℝ (numericalGraphHeight P S σ) z ∧
                ‖fderiv ℝ (numericalGraphHeight P S σ) z‖≤4*(B+1) ∧
                HasDerivAt (fun s : ℝ=>
                  (P (σ z,S (σ z)+s)).2-
                    numericalGraphHeight P S σ (P (σ z,S (σ z)+s)).1)
                  (numericalFixedTargetMultiplier P S σ z) 0 ∧
                |numericalFixedTargetMultiplier P S σ z|≤1-min old.κ (7*U.δ/8)*h/2) ∧
          (0≤1-min old.κ (7*U.δ/8)*h/2 ∧ 1-min old.κ (7*U.δ/8)*h/2<1) ∧
          NumericalInterpolationSecant P (Sf w) (B+1) (r^2*D*h) (1-min old.κ (7*U.δ/8)*h/2) ∧
          NumericalFirstJetConeInvariance P (Sf w) (r^2) h Av Aj B D ∧
          (∀ p∈normalStrip (Sf w),
            (P p).1.2=p.1.2 ∧
            ‖P p-time p‖≤E*h^2 ∧
            |(P p).2-Sf w (P p).1|≤1-γ*h/4 ∧
            ((buf w).χ₀ p.1=0 → P p=time p) ∧
            (p.1∈(buf w).core → P p=RK p) ∧
            ((buf w).χ₀ p.1≠0 →
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*p.1.2)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1))) ∧
          (∀ (S Y : Plane→ℝ) (E : ℝ),
            (∀ z, (z,S z)∈normalStrip (Sf w)) →
            (∀ z, (z,Y z)∈normalStrip (Sf w)) →
            (∀ z u, |S z-S u|≤(B+1)*‖z-u‖) →
            (∀ z u, |Y z-Y u|≤(B+1)*‖z-u‖) →
            (∀ z, |S z-Y z|≤E) →
            ∃ σ τ : Plane→Plane,
              Function.LeftInverse σ (numericalGraphBase P S) ∧ Function.RightInverse σ (numericalGraphBase P S) ∧
              Function.LeftInverse τ (numericalGraphBase P Y) ∧ Function.RightInverse τ (numericalGraphBase P Y) ∧
              (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧ (∀ z u, ‖τ z-τ u‖≤2*‖z-u‖) ∧
              ∀ z, ‖σ z-τ z‖≤2*(r^2*D*h)*E) ∧
          (∀ z : Plane, P (z,Sf w z)=P_ref z ∧
            |(P (z,Sf w z)).2-Sf w (P (z,Sf w z)).1-r^2*h^2*
              (V w (P (z,Sf w z)).1-normalTransport c (refg w) h (V w) (P (z,Sf w z)).1)|≤Cr*h^4*r^2) ∧
          (∃ σ : Plane→Plane,
            Function.LeftInverse σ (numericalGraphBase P (Sf w)) ∧
            Function.RightInverse σ (numericalGraphBase P (Sf w)) ∧
            ∀ z : Plane,
              let v := (P (σ z,Sf w (σ z))).2
              let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
                (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
              let correction := r^2*h^2*(V w z-normalTransport c (refg w) h (V w) z)
              |v-Sf w z-h^3*r^2*R3 z|≤Cr*h^4*r^2 ∧
              |v-Sf w z-correction|≤Cr*h^4*r^2 ∧
              |(liftHeight φ (r^2) z.1 v).2-(liftHeight φ (r^2) z.1 (Sf w z+correction)).2|≤Cr*h^4*r^4) ∧
          (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
            x∈collarFirstEntry U' w r h ∧
            ∀ v, ((x,L),v)∈normalStrip (Sf w) → P ((x,L),v)=RK ((x,L),v)) ∧
          ∃ (S : Plane →ᵇ ℝ) (σ : Plane→Plane),
            C1ClosedConeFixedGraphData P (Sf w) (r^2) h Av Aj B S σ ∧
            (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
              let p : State := ((x,L),S (x,L))
              RK p=P p ∧ (RK p).2=S (RK p).1 ∧ (RK p).1.2=L ∧
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*L)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1) ∧
              chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1=
                liftHeight φ (r^2) (RK p).1.1 (S (RK p).1) ∧
              |(liftHeight φ (r^2) x (S (x,L))).2-f.m w x L|≤Av*h^2*r^4) ∧
            let Sc := correctedReferenceGraph (Sf w) (V w) (r^2) h
            ContDiff ℝ 1 Sc ∧ (∀ z, (z,Sc z)∈normalStrip (Sf w)) ∧
            (∀ z u, |Sc z-Sc u|≤(B+1)*‖z-u‖) ∧
            (∃ τ : Plane→Plane,
              Function.LeftInverse τ (numericalGraphBase P Sc) ∧
              Function.RightInverse τ (numericalGraphBase P Sc) ∧
              ContDiff ℝ 1 τ ∧ (∀ z u, ‖τ z-τ u‖≤2*‖z-u‖) ∧
              (∀ z,
                ‖τ z-refg w z (-h)‖≤correctedSourceBudget (B+1) D Cd Mv*h^3*r^2 ∧
                |numericalGraphHeight P Sc τ z-Sc z|≤Cres*h^4*r^2) ∧
              let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
                (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
              let res := fun z=>numericalGraphHeight P Sc τ z-Sc z
              let df := correctedTargetCubicDefectResidual (Sf w) (V w) R3 P time (r^2) h τ
              let Ctot := (2*((1+3*B)*Cd)*(B+1)+r^2*MR)*h^3+Ct*h^4*r^2
              ((fun s=>relativeNormalOutput Sc P (s,Sc s))=res ∘ numericalGraphBase P Sc) ∧
              ∀ z,
                FiniteJetBound 1 (Ct*h^4*r^2) (correctedTargetTransportResidual (Sf w) (V w) R3 time (r^2) h τ) z ∧
                FiniteJetBound 1 Ctot res z ∧
                FiniteJetBound 1 (r^2*Ctot)
                  (fun u=>(liftHeight φ (r^2) u.1 (numericalGraphHeight P Sc τ u)).2-
                    (liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
                ‖fderiv ℝ res z‖≤‖fderiv ℝ df z‖+Ct*h^4*r^2 ∧
                ‖fderiv ℝ df z‖≤‖fderiv ℝ res z‖+Ct*h^4*r^2 ∧
                ‖fderiv ℝ (fun s=>relativeNormalOutput Sc P (s,Sc s)) z‖≤
                  (1+r^2*D*h*(B+1))*‖fderiv ℝ res (numericalGraphBase P Sc z)‖ ∧
                let a := Cubic.alpha (oriented (F.atParam θ) w)
                let b := Cubic.beta (oriented (F.atParam θ) w)
                let R := fun u=>P (u,Sc u)-time (u,Sc u)-
                  ((buf w).χ₀ u*(r^2*(w.sign*h)^3)) • affineCubicDivided (r^2) a b (Sf w) u
                FiniteJetBound 1 (r^2*Cinc*h^4) R z ∧
                FiniteJetBound 1 (r^4*Cbase*h^4) (fun u=>(R u).1) z ∧
                FiniteJetBound 1 (C17*h^4*r^2) df z ∧
                FiniteJetBound 1 ((C17+Ct)*h^4*r^2) res z ∧
                FiniteJetBound 1 ((C17+Ct)*h^4*r^4)
                  (fun u=>(liftHeight φ (r^2) u.1 (numericalGraphHeight P Sc τ u)).2-
                    (liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
                ‖numericalGraphBase P Sc (σ z)-z‖≤D*Ccorr*h^4*r^4 ∧
                ‖σ z-τ z‖≤2*D*Ccorr*h^4*r^4) ∧
            (∀ z, |S z-Sc z|≤Ccorr*h^3*r^2 ∧
              |(liftHeight φ (r^2) z.1 (S z)).2-(liftHeight φ (r^2) z.1 (Sc z)).2|≤Ccorr*h^3*r^4) ∧
            (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
              |(liftHeight φ (r^2) x (S (x,L))).2-f.m w x L-h^2*r^4*V w (x,L)|≤Ccorr*h^3*r^4) ∧
            let β := 1-r^2*D*h*(B+1)
            let q := 1-min old.κ (7*U.δ/8)*h/2
            let Err := fun z=>S z-Sc z
            let pre := fun s=>relativeNormalOutput Sc P (s,Sc s)
            0≤q ∧ q<β ∧ min old.κ (7*U.δ/8)*h/4≤β-q ∧
            (∀ z, β*‖fderiv ℝ Err z‖≤q*‖fderiv ℝ Err (σ z)‖+
              ‖fderiv ℝ pre (σ z)‖+(B+1)*correctedFibreDerivativeVariation P S Sc (σ z)) ∧
            (∀ p∈normalOpenStrip (Sf w), ∀ q∈normalOpenStrip (Sf w), p.1=q.1 →
              ‖fderiv ℝ P p-fderiv ℝ P q‖≤Cmap*h*‖p-q‖ ∧
              ‖fderiv ℝ (relativeNormalOutput Sc P) p-fderiv ℝ (relativeNormalOutput Sc P) q‖≤Cfibre*h*‖p-q‖) ∧
            (∀ z, (z,S z)∈normalOpenStrip (Sf w) ∧ (z,Sc z)∈normalOpenStrip (Sf w) ∧
              correctedFibreDerivativeVariation P S Sc z≤Cfibre*h*|S z-Sc z| ∧
              correctedFibreDerivativeVariation P S Sc z≤Cfibre*Ccorr*h^4*r^2) ∧
            (∀ z, FiniteJetBound 1 (C18*h^3*r^2) Err z ∧
              FiniteJetBound 1 (C18*h^3*r^4)
                (fun u=>(liftHeight φ (r^2) u.1 (S u)).2-(liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
              FiniteJetBound 1 (C18*h^3*r^4)
                (fun u=>(liftHeight φ (r^2) u.1 (S u)).2-f.m w u.1 u.2-h^2*r^4*V w u) z) ∧
            SameCompletedBridgeData (ρ:=ρ) (F.atParam θ) φ U' w d r h Kbridge P S σ ∧
            (∀ z∈collar U'.δ w×ˢ Icc U'.Llo U'.Lhi, |axisPartial (1,0) S z|≤Klaunch*r^2) ∧
            SameCompletedSectionData (ρ:=ρ) (F.atParam θ) φ U' w d r h Kbridge Ccell Csection P S σ ∧
            ∃ (a : ℝ→ℝ) (N : ℝ→ℕ),
              SameCompletedWingAdmission (ρ:=ρ) (F.atParam θ) φ U' w d r h η Kbridge Ccell Csection P S σ a N

set_option maxHeartbeats 12000000 in
/-- The actual R20 witness has the literal original glued numerical
wing, overlap germ, strict graph room and every physical branch
clause of mapOK on the full admitted closed interval. The high
mixed-jet clauses of admittedGraphs are not asserted. -/
theorem theorem_a_ii_ambient_actual_bridge_admission_with_room {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientBridgeAdmissionWithRoom (ρ:=ρ) F := by
  classical
  unfold ActualAmbientBridgeAdmissionWithRoom
  have parent := theorem_a_ii_ambient_actual_bridge_section_with_room hΩ F
  unfold ActualAmbientBridgeSectionWithRoom at parent
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,Cmap,Cmapp,Cfibre,CfibreP,C18,C18p,
    Kbridge,Kbridgep,Klaunch,Klaunchp,Ccell,Ccellp,Csection,Csectionp,
    U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,select⟩ := parent
  let U' := bridgeAdmissionGeometry U cap
  have δp := valid.1
  obtain ⟨η,ηp,ηδ,core⟩ := completion_core_inner_margin valid buf
  obtain ⟨Rb,Rbp,Hb,Hbp,Db,Dbp,Fb,Fbp,Rb1,Hb1,bands⟩ :=
    uniform_canonical_admission_band (ρ:=ρ) F valid' dp crit graph region curve
  let W := |U.Llo|+|U.Lhi|+2
  have Wp : 0<W := by unfold W; positivity
  have width (l : ℝ) (hl : l∈Icc U.Llo U.Lhi) : |l|≤W := abs_le.mpr
    ⟨by dsimp [W]; linarith only [hl.1,neg_abs_le U.Llo,abs_nonneg U.Lhi],
      by dsimp [W]; linarith only [hl.2,le_abs_self U.Lhi,abs_nonneg U.Llo]⟩
  have A0 := zero_le_one.trans old.strip_one
  let Ccenter := (W+old.strip*B)/(U.δ/2)+Av
  have Ccp : 0<Ccenter := by unfold Ccenter; positivity
  let ℓ := B+1
  have ℓ1 : 1≤ℓ := by unfold ℓ; linarith only [Bp]
  have ℓp := zero_lt_one.trans_le ℓ1
  let R' := min R (min Rb (min (1/(64*(Kbridge+Fb))) (1/(64*Ccenter))))
  let H' := min H (min Hb (min (U.δ/24) (min (1/(2*D*ℓ))
    (min (1/(2*Db*max 1 ℓ)) (1/(2*Db*max 1 Csection))))))
  have R'p : 0<R' := by unfold R'; positivity
  have H'p : 0<H' := by unfold H'; positivity
  have rfaces : R'≤R ∧ R'≤Rb ∧ R'≤1/(64*(Kbridge+Fb)) ∧ R'≤1/(64*Ccenter) := by
    have e : R'≤R' := le_rfl
    simpa only [R',le_min_iff] using e
  obtain ⟨rR,rB,rTube,rCenter⟩ := rfaces
  have hfaces : H'≤H ∧ H'≤Hb ∧ H'≤U.δ/24 ∧ H'≤1/(2*D*ℓ) ∧
      H'≤1/(2*Db*max 1 ℓ) ∧ H'≤1/(2*Db*max 1 Csection) := by
    have e : H'≤H' := le_rfl
    simpa only [H',le_min_iff] using e
  obtain ⟨hH,hB,hRoom,hBase,hL,hC⟩ := hfaces
  refine ⟨R',R'p,H',H'p,H₀,hH.trans H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,Cmap,Cmapp,Cfibre,CfibreP,C18,C18p,
    Kbridge,Kbridgep,Klaunch,Klaunchp,Ccell,Ccellp,Csection,Csectionp,η,ηp,
    U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,ηδ,?_⟩
  intro r hr
  have rp := hr.1
  have rb : r∈Ioc 0 Rb := ⟨rp,hr.2.trans rB⟩
  have r1 := rb.2.trans Rb1
  have ν1 : r^2≤1 := pow_le_one₀ rp.le r1
  have νr : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have tube : (Kbridge+Fb)*r≤1/64 := by
    have b := (le_div_iff₀ (show 0<64*(Kbridge+Fb) by positivity)).mp (hr.2.trans rTube)
    linarith only [b]
  have center : Ccenter*r^2≤1/64 := by
    have b := (le_div_iff₀ (show 0<64*Ccenter by positivity)).mp (νr.trans (hr.2.trans rCenter))
    linarith only [b]
  obtain ⟨Sf,f,refg,g,hflow,henh,refs,selected⟩ := select r ⟨rp,hr.2.trans rR⟩
  refine ⟨Sf,f,refg,g,hflow,henh,refs,?_⟩
  intro θ
  obtain ⟨V,Vlaw,Vbounded,maps⟩ := selected θ
  refine ⟨V,Vlaw,Vbounded,?_⟩
  intro h hh w
  let T := F.atParam θ
  let RK := originalMap T (canonicalDatum ρ) φ w d (r^2) h
  let time := fun p=>g w p h
  let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
  have hp := hh.1
  have hb : h∈Ioc 0 Hb := ⟨hp,hh.2.trans hB⟩
  have h1 := hb.2.trans Hb1
  have room : 3*(h*r^2)≤U'.δ/8 := by
    change 3*(h*r^2)≤U.δ/8
    have e := hh.2.trans hRoom
    nlinarith only [e,mul_le_of_le_one_right hp.le ν1]
  have baseSmall : r^2*D*h*ℓ≤1/2 := by
    have e := (le_div_iff₀ (show 0<2*D*ℓ by positivity)).mp (hh.2.trans hBase)
    nlinarith only [e,mul_le_mul_of_nonneg_right ν1 (show 0≤D*h*ℓ by positivity)]
  have smallL : Db*h*r^2*max 1 ℓ≤1/2 := by
    have e := (le_div_iff₀ (show 0<2*Db*max 1 ℓ by positivity)).mp (hh.2.trans hL)
    nlinarith only [e,mul_le_mul_of_nonneg_right ν1 (show 0≤Db*h*max 1 ℓ by positivity)]
  have smallC : Db*h*r^2*max 1 Csection≤1/2 := by
    have e := (le_div_iff₀ (show 0<2*Db*max 1 Csection by positivity)).mp (hh.2.trans hC)
    nlinarith only [e,mul_le_mul_of_nonneg_right ν1 (show 0≤Db*h*max 1 Csection by positivity)]
  let band := bands r rb h hb θ
  obtain ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,Sentry,scr,scs,scl,cand,fixval,corrEntry,
    q0,qgap,gap,recur,fibreMap,fibre,sharp,bridgeData,sharpLaunch,sectionData⟩ := maps h ⟨hp,hh.2.trans hH⟩ w
  refine ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,Sentry,scr,scs,scl,cand,fixval,corrEntry,
    q0,qgap,gap,recur,fibreMap,fibre,sharp,bridgeData,sharpLaunch,sectionData,?_⟩
  have ref := (refs w).2.2.1
  have ss := Sdata.2.1.2.2.1
  have sl := Sdata.2.1.2.2.2
  have σleft := Sdata.2.2.2.1
  have σright := Sdata.2.2.2.2.1
  have fixed := Sdata.2.2.2.2.2.2.2.1
  have frozen (z : Plane) : (numericalGraphBase P S z).2=z.2 := (margins (z,S z) (ss z)).1
  have capS (z : Plane) : |S z|≤old.strip+1 := by
    have a := abs_add_le (S z-Sf w z) (Sf w z)
    rw [sub_add_cancel] at a
    have b : |S z-Sf w z|≤1 := ss z
    linarith only [a,b,ref.strip z]
  have mono (l : ℝ) : StrictMono (completedInwardRadius P S w l) :=
    actual_radial_base_strict_mono (w:=w) (L:=l) (show 0≤r^2*D*h by positivity)
      ℓ1 baseSmall capS sl (fun p hp=>(mapjets p hp).2.1)
  have collarData := canonical_completed_collar_band (θ:=θ) valid rp hp h1 Bp.le Avp.le mp ηp ηδ curve ref (buf w)
    (core w) width center Sdata.2.1.1 ss fixed frozen (fun p hp hc=>(margins p hp).2.2.2.2.1 hc) band
  exact same_completed_glued_wing_admission valid' rp hp r1 h1 ηp ηδ Kbridgep.le Fbp.le Dbp.le Csectionp.le ℓp.le
    room tube smallC smallL lo hi curve band collarData σleft σright frozen mono sl bridgeData sectionData

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

/-! Retained construction: MatchedCommonActualBridgeSecondSecant. -/
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction MeasureTheory
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback
open scoped Topology ContDiff BigOperators NNReal
noncomputable section
set_option maxRecDepth 5000

set_option maxHeartbeats 4000000 in
def ActualAmbientBridgeSecondSecantWithRoom {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ H₀≥H, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0, ∃ Cd>0, ∃ Av>0, ∃ Aj>0,
    ∃ Mv>0, ∃ MR≥0, ∃ MC≥(1:ℝ), ∃ Cres>0, ∃ Ccorr>0,
    ∃ Ct>0, ∃ Cinc≥(0:ℝ), ∃ Cbase≥(0:ℝ), ∃ C17>0, ∃ Cmap>0, ∃ Cfibre>0, ∃ C18>0, ∃ Kbridge>0, ∃ Klaunch>0, ∃ Ccell>0, ∃ Csection>0, ∃ η>0, ∃ Cjoint>0, ∃ M₂>0,
    ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d>0,
    ∃ old : TransitionCompletion U, ∃ m>0, m≤U.δ/512 ∧
    ∃ buf : (w : Wing)→CompletionBuffer U w m, ∃ sat : Wing→ℝ→ℝ,
    let U' := bridgeAdmissionGeometry U cap
    RetainedOriginalDetuningRoom U ∧ U.valid ∧ U'.valid ∧ critical J U' φ ∧
    U'.stageRegion=ball 0 d ∧ U'.graphRegion=ball 0 (d/2) ∧
    U'.driftLo=1/16 ∧ U'.driftHi=3 ∧
    (∀ x, |x|≤3*U.δ → φ x=x^2) ∧
    (∀ w v, |v|≤old.strip+2 → sat w v=v) ∧ η≤U.δ/8 ∧
    ∀ r∈Ioc 0 R, ∃ (Sf : Wing→Plane→ℝ) (f : Selection)
      (refg : Wing→Plane→ℝ→Plane) (g : Wing→State→ℝ→State),
      flowOK U' φ J r f ∧ enhanced U' φ J r B_enh ℓ_enh f ∧
      (∀ w, FlowCollarData J U φ w d r B (Sf w) ∧
        f.m w=(fun x L=>φ x+r^2*Sf w (x,L)) ∧
        TransitionReferenceWing F J φ U w d r B old (Sf w) ∧
        ReferenceTimePaths w (r^2) old.κ H₀ Kref (buf w).χ₁ (Sf w) (refg w) ∧
        AmbientTimeData w (r^2) old.κ H₀ K γ (buf w).χ₁ (Sf w) (sat w) (g w) (refg w) ∧
        (∀ p∈normalStrip (Sf w), (buf w).χ₀ p.1≠0 →
          ∃ y : ℝ→Plane, y 0=chartInput φ (r^2) p.2 p.1 ∧
            (∀ t∈Icc (-(2*H₀)) (2*H₀), ‖y t‖≤3*d/4 ∧
              HasDerivAt y (vector J (r^2) (r^2*p.1.2) (y t)) t) ∧
            ∀ h∈Icc (-(2*H₀)) (2*H₀), dividedEndpoint φ (r^2) p.1 (y (w.sign*h))=g w p h)) ∧
      ∀ θ : F.Param, ∃ V : Wing→Plane→ℝ,
        (∀ w z, continuousNormalOperator w (r^2) old.κ (buf w).χ₁ (Sf w) (V w) z=
          commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
            (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w) z) ∧
        (∀ w : Wing,
          let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
            (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
          let c := completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)
          boundedJointJet 5 MR R3 ∧ boundedJointJet 4 Mv (V w) ∧
          (∀ Y : Plane→ℝ, Differentiable ℝ Y → (∃ A, ∀ z, |Y z|≤A) →
            (∀ z, continuousNormalOperator w (r^2) old.κ (buf w).χ₁ (Sf w) Y z=R3 z) → Y=V w) ∧
          ∀ h∈Icc 0 H₀, ∀ z,
            V w z-normalTransport c (refg w) h (V w) z=
              (∫ t in 0..h, normalTransport c (refg w) t R3 z) ∧
            |V w z-normalTransport c (refg w) h (V w) z-h*R3 z|≤MR*(Kref+MC)*h^2) ∧
        ∀ h∈Ioc 0 H, ∀ w : Wing,
          let RK := originalMap (F.atParam θ) J φ w d (r^2) h
          let time := fun p=>g w p h
          let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
          let P_ref := referenceCommonStep (F.atParam θ) J φ w d (r^2) h (buf w).χ₀ (Sf w) (refg w)
          let c := completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)
          (∀ p : State, |p.2|<old.strip+2 →
            FiniteJetBound 1 (D*h) (fun q=>P q-q) p ∧
            FiniteJetBound 1 (r^2*D*h) (fun q=>(P q).1-q.1) p ∧
            anchoredDifference (buf w).χ₀ (Sf w) (localDifference RK time) p=
              maskedDifference (buf w).χ₀ (localDifference RK time) p) ∧
          (∀ p∈normalStrip (Sf w),
            FiniteJetBound 1 (Cd*h^3) (fun q=>P q-time q) p ∧
            FiniteJetBound 1 (r^2*Cd*h^3) (fun q=>(P q).1-(time q).1) p ∧
            (p.1∈tsupport (buf w).χ₀ →
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*p.1.2)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1) ∧
              FiniteJetBound 1 (Cd*h^3) (fun q=>RK q-time q) p ∧
              FiniteJetBound 1 (r^2*Cd*h^3) (fun q=>(RK q).1-(time q).1) p)) ∧
          (∀ S : Plane→ℝ, ContDiff ℝ 1 S →
            (∀ z, (z,S z)∈normalStrip (Sf w)) →
            (∀ z u, |S z-S u|≤(B+1)*‖z-u‖) →
            ∃ σ : Plane→Plane,
              Function.LeftInverse σ (numericalGraphBase P S) ∧
              Function.RightInverse σ (numericalGraphBase P S) ∧
              (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧
              ∀ z, DifferentiableAt ℝ σ z ∧
                DifferentiableAt ℝ (numericalGraphHeight P S σ) z ∧
                ‖fderiv ℝ (numericalGraphHeight P S σ) z‖≤4*(B+1) ∧
                HasDerivAt (fun s : ℝ=>
                  (P (σ z,S (σ z)+s)).2-
                    numericalGraphHeight P S σ (P (σ z,S (σ z)+s)).1)
                  (numericalFixedTargetMultiplier P S σ z) 0 ∧
                |numericalFixedTargetMultiplier P S σ z|≤1-min old.κ (7*U.δ/8)*h/2) ∧
          (0≤1-min old.κ (7*U.δ/8)*h/2 ∧ 1-min old.κ (7*U.δ/8)*h/2<1) ∧
          NumericalInterpolationSecant P (Sf w) (B+1) (r^2*D*h) (1-min old.κ (7*U.δ/8)*h/2) ∧
          NumericalFirstJetConeInvariance P (Sf w) (r^2) h Av Aj B D ∧
          (∀ p∈normalStrip (Sf w),
            (P p).1.2=p.1.2 ∧
            ‖P p-time p‖≤E*h^2 ∧
            |(P p).2-Sf w (P p).1|≤1-γ*h/4 ∧
            ((buf w).χ₀ p.1=0 → P p=time p) ∧
            (p.1∈(buf w).core → P p=RK p) ∧
            ((buf w).χ₀ p.1≠0 →
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*p.1.2)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1))) ∧
          (∀ (S Y : Plane→ℝ) (E : ℝ),
            (∀ z, (z,S z)∈normalStrip (Sf w)) →
            (∀ z, (z,Y z)∈normalStrip (Sf w)) →
            (∀ z u, |S z-S u|≤(B+1)*‖z-u‖) →
            (∀ z u, |Y z-Y u|≤(B+1)*‖z-u‖) →
            (∀ z, |S z-Y z|≤E) →
            ∃ σ τ : Plane→Plane,
              Function.LeftInverse σ (numericalGraphBase P S) ∧ Function.RightInverse σ (numericalGraphBase P S) ∧
              Function.LeftInverse τ (numericalGraphBase P Y) ∧ Function.RightInverse τ (numericalGraphBase P Y) ∧
              (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧ (∀ z u, ‖τ z-τ u‖≤2*‖z-u‖) ∧
              ∀ z, ‖σ z-τ z‖≤2*(r^2*D*h)*E) ∧
          (∀ z : Plane, P (z,Sf w z)=P_ref z ∧
            |(P (z,Sf w z)).2-Sf w (P (z,Sf w z)).1-r^2*h^2*
              (V w (P (z,Sf w z)).1-normalTransport c (refg w) h (V w) (P (z,Sf w z)).1)|≤Cr*h^4*r^2) ∧
          (∃ σ : Plane→Plane,
            Function.LeftInverse σ (numericalGraphBase P (Sf w)) ∧
            Function.RightInverse σ (numericalGraphBase P (Sf w)) ∧
            ∀ z : Plane,
              let v := (P (σ z,Sf w (σ z))).2
              let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
                (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
              let correction := r^2*h^2*(V w z-normalTransport c (refg w) h (V w) z)
              |v-Sf w z-h^3*r^2*R3 z|≤Cr*h^4*r^2 ∧
              |v-Sf w z-correction|≤Cr*h^4*r^2 ∧
              |(liftHeight φ (r^2) z.1 v).2-(liftHeight φ (r^2) z.1 (Sf w z+correction)).2|≤Cr*h^4*r^4) ∧
          (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
            x∈collarFirstEntry U' w r h ∧
            ∀ v, ((x,L),v)∈normalStrip (Sf w) → P ((x,L),v)=RK ((x,L),v)) ∧
          ∃ (S : Plane →ᵇ ℝ) (σ : Plane→Plane),
            C1ClosedConeFixedGraphData P (Sf w) (r^2) h Av Aj B S σ ∧
            (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
              let p : State := ((x,L),S (x,L))
              RK p=P p ∧ (RK p).2=S (RK p).1 ∧ (RK p).1.2=L ∧
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*L)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1) ∧
              chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1=
                liftHeight φ (r^2) (RK p).1.1 (S (RK p).1) ∧
              |(liftHeight φ (r^2) x (S (x,L))).2-f.m w x L|≤Av*h^2*r^4) ∧
            let Sc := correctedReferenceGraph (Sf w) (V w) (r^2) h
            ContDiff ℝ 1 Sc ∧ (∀ z, (z,Sc z)∈normalStrip (Sf w)) ∧
            (∀ z u, |Sc z-Sc u|≤(B+1)*‖z-u‖) ∧
            (∃ τ : Plane→Plane,
              Function.LeftInverse τ (numericalGraphBase P Sc) ∧
              Function.RightInverse τ (numericalGraphBase P Sc) ∧
              ContDiff ℝ 1 τ ∧ (∀ z u, ‖τ z-τ u‖≤2*‖z-u‖) ∧
              (∀ z,
                ‖τ z-refg w z (-h)‖≤correctedSourceBudget (B+1) D Cd Mv*h^3*r^2 ∧
                |numericalGraphHeight P Sc τ z-Sc z|≤Cres*h^4*r^2) ∧
              let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
                (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
              let res := fun z=>numericalGraphHeight P Sc τ z-Sc z
              let df := correctedTargetCubicDefectResidual (Sf w) (V w) R3 P time (r^2) h τ
              let Ctot := (2*((1+3*B)*Cd)*(B+1)+r^2*MR)*h^3+Ct*h^4*r^2
              ((fun s=>relativeNormalOutput Sc P (s,Sc s))=res ∘ numericalGraphBase P Sc) ∧
              ∀ z,
                FiniteJetBound 1 (Ct*h^4*r^2) (correctedTargetTransportResidual (Sf w) (V w) R3 time (r^2) h τ) z ∧
                FiniteJetBound 1 Ctot res z ∧
                FiniteJetBound 1 (r^2*Ctot)
                  (fun u=>(liftHeight φ (r^2) u.1 (numericalGraphHeight P Sc τ u)).2-
                    (liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
                ‖fderiv ℝ res z‖≤‖fderiv ℝ df z‖+Ct*h^4*r^2 ∧
                ‖fderiv ℝ df z‖≤‖fderiv ℝ res z‖+Ct*h^4*r^2 ∧
                ‖fderiv ℝ (fun s=>relativeNormalOutput Sc P (s,Sc s)) z‖≤
                  (1+r^2*D*h*(B+1))*‖fderiv ℝ res (numericalGraphBase P Sc z)‖ ∧
                let a := Cubic.alpha (oriented (F.atParam θ) w)
                let b := Cubic.beta (oriented (F.atParam θ) w)
                let R := fun u=>P (u,Sc u)-time (u,Sc u)-
                  ((buf w).χ₀ u*(r^2*(w.sign*h)^3)) • affineCubicDivided (r^2) a b (Sf w) u
                FiniteJetBound 1 (r^2*Cinc*h^4) R z ∧
                FiniteJetBound 1 (r^4*Cbase*h^4) (fun u=>(R u).1) z ∧
                FiniteJetBound 1 (C17*h^4*r^2) df z ∧
                FiniteJetBound 1 ((C17+Ct)*h^4*r^2) res z ∧
                FiniteJetBound 1 ((C17+Ct)*h^4*r^4)
                  (fun u=>(liftHeight φ (r^2) u.1 (numericalGraphHeight P Sc τ u)).2-
                    (liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
                ‖numericalGraphBase P Sc (σ z)-z‖≤D*Ccorr*h^4*r^4 ∧
                ‖σ z-τ z‖≤2*D*Ccorr*h^4*r^4) ∧
            (∀ z, |S z-Sc z|≤Ccorr*h^3*r^2 ∧
              |(liftHeight φ (r^2) z.1 (S z)).2-(liftHeight φ (r^2) z.1 (Sc z)).2|≤Ccorr*h^3*r^4) ∧
            (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
              |(liftHeight φ (r^2) x (S (x,L))).2-f.m w x L-h^2*r^4*V w (x,L)|≤Ccorr*h^3*r^4) ∧
            let β := 1-r^2*D*h*(B+1)
            let q := 1-min old.κ (7*U.δ/8)*h/2
            let Err := fun z=>S z-Sc z
            let pre := fun s=>relativeNormalOutput Sc P (s,Sc s)
            0≤q ∧ q<β ∧ min old.κ (7*U.δ/8)*h/4≤β-q ∧
            (∀ z, β*‖fderiv ℝ Err z‖≤q*‖fderiv ℝ Err (σ z)‖+
              ‖fderiv ℝ pre (σ z)‖+(B+1)*correctedFibreDerivativeVariation P S Sc (σ z)) ∧
            (∀ p∈normalOpenStrip (Sf w), ∀ q∈normalOpenStrip (Sf w), p.1=q.1 →
              ‖fderiv ℝ P p-fderiv ℝ P q‖≤Cmap*h*‖p-q‖ ∧
              ‖fderiv ℝ (relativeNormalOutput Sc P) p-fderiv ℝ (relativeNormalOutput Sc P) q‖≤Cfibre*h*‖p-q‖) ∧
            (∀ z, (z,S z)∈normalOpenStrip (Sf w) ∧ (z,Sc z)∈normalOpenStrip (Sf w) ∧
              correctedFibreDerivativeVariation P S Sc z≤Cfibre*h*|S z-Sc z| ∧
              correctedFibreDerivativeVariation P S Sc z≤Cfibre*Ccorr*h^4*r^2) ∧
            (∀ z, FiniteJetBound 1 (C18*h^3*r^2) Err z ∧
              FiniteJetBound 1 (C18*h^3*r^4)
                (fun u=>(liftHeight φ (r^2) u.1 (S u)).2-(liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
              FiniteJetBound 1 (C18*h^3*r^4)
                (fun u=>(liftHeight φ (r^2) u.1 (S u)).2-f.m w u.1 u.2-h^2*r^4*V w u) z) ∧
            SameCompletedBridgeData (ρ:=ρ) (F.atParam θ) φ U' w d r h Kbridge P S σ ∧
            (∀ z∈collar U'.δ w×ˢ Icc U'.Llo U'.Lhi, |axisPartial (1,0) S z|≤Klaunch*r^2) ∧
            SameCompletedSectionData (ρ:=ρ) (F.atParam θ) φ U' w d r h Kbridge Ccell Csection P S σ ∧
            ∃ (a : ℝ→ℝ) (N : ℝ→ℕ),
              SameCompletedWingAdmission (ρ:=ρ) (F.atParam θ) φ U' w d r h η Kbridge Ccell Csection P S σ a N ∧
              (∀ p∈normalOpenStrip (Sf w), ∀ q∈normalOpenStrip (Sf w),
                ‖fderiv ℝ P p-fderiv ℝ P q‖≤Cjoint*h*‖p-q‖) ∧
              (∀ z u, ‖fderiv ℝ S z-fderiv ℝ S u‖≤M₂*‖z-u‖) ∧
              (∀ z u, |S u-S z-fderiv ℝ S z (u-z)|≤M₂*‖u-z‖^2) ∧
              (∀ z u, |r^2*S u-r^2*S z-r^2*fderiv ℝ S z (u-z)|≤r^2*M₂*‖u-z‖^2) ∧
              (∀ p∈normalOpenStrip (Sf w), ContDiffAt ℝ 2 P p ∧ ‖iteratedFDeriv ℝ 2 P p‖≤Cjoint*h) ∧
              (∀ z, outward w*z.1-outward w*(numericalGraphBase P S z).1≥h*r^2/8) ∧
              (∀ z, 2*U.δ+2*m<outward w*z.1 → S z=Sf w z) ∧
              ContDiff ℝ 2 (S:Plane→ℝ) ∧
              (∀ z, ‖iteratedFDeriv ℝ 2 (S:Plane→ℝ) z‖≤M₂ ∧
                ‖iteratedFDeriv ℝ 2 (fun b=>r^2*S b) z‖≤r^2*M₂) ∧
              (∀ L∈Icc U'.Llo U'.Lhi,
                BranchRegular (F.atParam θ) J U' w d (r^2) h L ∧
                (∀ i≤N L+1, ∀ t∈Icc (3*U'.δ/4) (a L),
                  let q := phaseImage (F.atParam θ) J φ w d r h S i
                  ContDiffAt ℝ 2 q (t,L) ∧ Nonempty (TargetChart q (t,L))) ∧
                ∀ i≤N L,
                  let q := phaseImage (F.atParam θ) J φ w d r h S
                  ∀ (j : TargetChart (q i) (3*U'.δ/4,L)) (k : TargetChart (q (i+1)) (a L,L)),
                    TargetSeam j k)


set_option maxHeartbeats 15000000 in
/-- For the literal accepted R21 witness, the divided height
has a uniform joint second-order secant and the physical
height after subtracting the critical curve retains ν=r².
The classical Hessian is recovered along the same outward predecessor chain. -/
theorem theorem_a_ii_ambient_bridge_second_secant_with_room {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientBridgeSecondSecantWithRoom (ρ:=ρ) F := by
  classical
  unfold ActualAmbientBridgeSecondSecantWithRoom
  have parent := theorem_a_ii_ambient_actual_bridge_admission_with_room hΩ F
  unfold ActualAmbientBridgeAdmissionWithRoom at parent
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,Cmap,Cmapp,Cfibre,CfibreP,C18,C18p,
    Kbridge,Kbridgep,Klaunch,Klaunchp,Ccell,Ccellp,Csection,Csectionp,margin,marginp,
    U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,marginδ,select⟩ := parent
  let U' := bridgeAdmissionGeometry U cap
  let L := B+1
  have L1 : 1≤L := by dsimp [L]; linarith
  have L0 := zero_le_one.trans L1
  have δp := valid.1
  have A0 := zero_le_one.trans old.strip_one
  let lam := min old.κ (7*U.δ/8)/4
  have lamp : 0<lam := by dsimp [lam]; exact div_pos (lt_min old.κ_pos (by positivity)) (by norm_num)
  have coeff (w : Wing) := uniform_completed_normal_coefficients valid old (buf w) Bp.le
  choose η ηp Mb Mb1 Mc Mc1 cb using coeff
  let η₀ := min (η .attracting) (η .repelling)
  have η₀p : 0<η₀ := lt_min (ηp _) (ηp _)
  have ηle (w : Wing) : η₀≤η w := by cases w <;> first | exact min_le_left .. | exact min_le_right ..
  have aux (w : Wing) := uniform_ambient_rate (buf w) Bp.le (Mb1 w) (Mc1 w) A0
  choose satAux satAuxSame Ka Ka1 auxj using aux
  let Kaux := max (Ka .attracting) (Ka .repelling)
  have Kaux1 : 1≤Kaux := (Ka1 _).trans (le_max_left ..)
  have Kaux0 := zero_le_one.trans Kaux1
  have Kale (w : Wing) : Ka w≤Kaux := by cases w <;> first | exact le_max_left .. | exact le_max_right ..
  have cut (w : Wing) : ∃ Q≥1, boundedJointJet 2 Q (buf w).χ₀ := by
    have c : IsCompact (defectClosedBase U m) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨Q,Q1,j⟩ := masked_joint_jet (f:=fun _=>1) (n:=2) c (defect_closed_support (buf w))
      (by simpa using (buf w).smooth₀)
    exact ⟨Q,Q1,by simpa using j⟩
  choose Qw Qw1 cutJ using cut
  let Q := max (Qw .attracting) (Qw .repelling)
  have Q1 : 1≤Q := (Qw1 _).trans (le_max_left ..)
  have Q0 := zero_le_one.trans Q1
  have Qle (w : Wing) : Qw w≤Q := by cases w <;> first | exact le_max_left .. | exact le_max_right ..
  let W := |U.Llo|+|U.Lhi|+2
  have W0 : 0≤W := by positivity
  let Pbase := 1+9*U.δ/4+W+(old.strip+2)
  let P₀ := Pbase+1
  have P₀1 : 1≤P₀ := by dsimp [P₀,Pbase]; linarith only [δp,W0,A0]
  have Lbound (l : ℝ) (hl : l∈Ioo (U.Llo-2) (U.Lhi+2)) : |l|≤W :=
    abs_le.mpr ⟨by dsimp [W]; linarith only [hl.1,neg_abs_le U.Llo,abs_nonneg U.Lhi],
      by dsimp [W]; linarith only [hl.2,le_abs_self U.Lhi,abs_nonneg U.Llo]⟩
  have sampleBound (p : State) (mem : p∈ambientSample U old.strip) : ‖p‖<P₀ := by
    have b : ‖p‖≤Pbase := by
      obtain ⟨x,l,v⟩ := mem
      rw [norm_prod_le_iff,norm_prod_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
      exact ⟨⟨x.le.trans (by dsimp [Pbase]; linarith only [W0,A0]),
        (Lbound _ l).trans (by dsimp [Pbase]; linarith only [δp,A0])⟩,
        v.le.trans (by dsimp [Pbase]; linarith only [δp,W0])⟩
    exact b.trans_lt (by dsimp [P₀]; linarith)
  obtain ⟨Ks,Ks1,stageRates⟩ := uniform_scaled_rate_derivative_bounds P₀ P₀1
  obtain ⟨Bt,Bt1,tables⟩ := family_cubic_bounds F
  have Ksp := zero_lt_one.trans_le Ks1
  have Btp := zero_lt_one.trans_le Bt1
  have Pp := zero_lt_one.trans_le P₀1
  let Crk := (8*P₀+5)*(2*Bt*Ks)
  let Ctime := 8*Kaux
  have Crkp : 0<Crk := by unfold Crk; positivity
  have Ctimep : 0<Ctime := by unfold Ctime; positivity

  let Cjoint := completedJointMapBudget Crk Ctime K Q
  have CjointP : 0<Cjoint := by unfold Cjoint completedJointMapBudget; positivity
  let M₂ := (1+L)*Cjoint*L^2/lam
  have M₂p : 0<M₂ := by unfold M₂; positivity
  let R' := min R (min 1 (min η₀ (lam/(2*D*L))))
  have R'p : 0<R' := lt_min Rp (lt_min zero_lt_one (lt_min η₀p (by positivity)))
  let H' := min H (min 1 (min (1/K) (min (1/(2*Kaux))
    (min (1/(4*Bt*Ks)) (1/(2*D*L))))))
  have H'p : 0<H' := lt_min Hp (lt_min zero_lt_one (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  have faces : H'≤H ∧ H'≤1 ∧ H'≤1/K ∧ H'≤1/(2*Kaux) ∧
      H'≤1/(4*Bt*Ks) ∧ H'≤1/(2*D*L) := by
    have e : H'≤H' := le_rfl
    simpa only [H',le_min_iff] using e
  let Ccenter := (W+old.strip*B)/(U.δ/2)
  have CcenterP : 0<Ccenter := by unfold Ccenter W; positivity
  obtain ⟨Kphy,Kphy1,phys⟩ := canonical_uniform_physical_jets (ρ:=ρ) d W W0
  let Rnew := min R' (1/(8*Ccenter))
  have RnewP : 0<Rnew := lt_min R'p (by positivity)
  let Hnew := min H' (min (1/(10*Kaux)) (min (1/(2*K)) (min (1/(8*Av))
    (min (1/(8*Cd)) (min (1/(2*Bt*Kphy)) (U.δ/24))))))
  have HnewP : 0<Hnew := lt_min H'p (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))
  have newfaces : Hnew≤H' ∧ Hnew≤1/(10*Kaux) ∧ Hnew≤1/(2*K) ∧ Hnew≤1/(8*Av) ∧
      Hnew≤1/(8*Cd) ∧ Hnew≤1/(2*Bt*Kphy) ∧ Hnew≤U.δ/24 := by
    have e : Hnew≤Hnew := le_rfl
    simpa only [Hnew,le_min_iff] using e
  refine ⟨Rnew,RnewP,Hnew,HnewP,H₀,newfaces.1.trans (faces.1.trans H₀H),B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,Cmap,Cmapp,Cfibre,CfibreP,C18,C18p,
    Kbridge,Kbridgep,Klaunch,Klaunchp,Ccell,Ccellp,Csection,Csectionp,margin,marginp,Cjoint,CjointP,M₂,M₂p,
    U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,marginδ,?_⟩
  intro r hr0
  have hr : r∈Ioc 0 R' := ⟨hr0.1,hr0.2.trans (min_le_left ..)⟩
  have rp := hr.1
  have r1 : r≤1 := hr.2.trans ((min_le_right ..).trans (min_le_left ..))
  have νp : 0<r^2 := by positivity
  have ν1 : r^2≤1 := pow_le_one₀ rp.le r1
  have νr : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have rR : r∈Ioc 0 R := ⟨rp,hr.2.trans (min_le_left ..)⟩
  have hn (w : Wing) : r^2∈Icc 0 (η w) :=
    ⟨νp.le,νr.trans (hr.2.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_left ..).trans (ηle w)))))⟩
  have νsmall : r^2*D*L≤lam/2 := by
    have a := (le_div_iff₀ (show 0<2*D*L by positivity)).mp
      (νr.trans (hr.2.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))))
    linarith only [a]
  obtain ⟨Sf,f,refg,g,hflow,henh,refs,selected⟩ := select r rR
  have ref (w : Wing) := (refs w).2.2.1
  have flow (w : Wing) := (refs w).2.2.2.2.1
  have tangent (w : Wing) (z : Plane) (nz : (buf w).χ₁ z≠0) :=
    canonical_reference_buffer_tangent valid rp curve (ref w) ((old.cut w).plateau z ((buf w).support₁ z nz).1)
  have cs (w : Wing) := (cb w).2.2 (r^2) (hn w) (Sf w) (ref w).joint
  have auxJet (w : Wing) (p : State) : FiniteJetBound 2 Kaux
      (ambientCompletedRate w (r^2) old.κ (buf w).χ₁ (Sf w) (satAux w)) p := by
    have j := (auxj w (ν:=r^2) (κ:=old.κ) (Sf:=Sf w) ⟨νp.le,ν1⟩ (ref w).joint (cs w).1 (cs w).2.1).1 p
    exact j.mono le_rfl (Kale w)
  refine ⟨Sf,f,refg,g,hflow,henh,refs,?_⟩
  intro θ
  obtain ⟨V,Vlaw,Vbounded,maps⟩ := selected θ
  refine ⟨V,Vlaw,Vbounded,?_⟩
  intro h hh0 w
  have hh : h∈Ioc 0 H' := ⟨hh0.1,hh0.2.trans newfaces.1⟩
  let T := F.atParam θ
  let RK := originalMap T (canonicalDatum ρ) φ w d (r^2) h
  let time := fun p=>g w p h
  let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
  have hp := hh.1
  have hH : h∈Ioc 0 H := ⟨hp,hh.2.trans faces.1⟩
  have hH₀ : h∈Icc 0 H₀ := ⟨hp.le,hH.2.trans H₀H⟩
  have h1 : h≤1 := hh.2.trans faces.2.1
  have move : h*K≤1 := by
    have e := (le_div_iff₀ (zero_lt_one.trans_le K1)).mp (hh.2.trans faces.2.2.1)
    exact e
  have timeSmall : 2*h*Kaux≤1 := by
    have e := (le_div_iff₀ (show 0<2*Kaux by positivity)).mp (hh.2.trans faces.2.2.2.1)
    nlinarith only [e]
  have small : h*Bt*Ks≤1/4 := by
    have e := (le_div_iff₀ (show 0<4*Bt*Ks by positivity)).mp (hh.2.trans faces.2.2.2.2.1)
    nlinarith only [e]
  have sg : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  have τabs : |w.sign*h|=h := by rw [abs_mul,sg,one_mul,abs_of_pos hp]
  obtain ⟨_,row₀,wt₀,_,row₁,wt₁,_,_,_,_⟩ := tables θ
  have row : A06.RowBound (oriented T w).1 Bt := by cases w <;> first | exact row₀ | exact row₁
  have wt : ∑ i, |(oriented T w).2.1 i|≤Bt := by cases w <;> exact wt₀
  obtain ⟨sbd,slip,sreg,sfd,sfdlip⟩ := stageRates (r^2) ⟨νp.le,ν1⟩

  obtain ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,Sentry,scr,scs,scl,cand,fixval,corrEntry,
    q0,qgap,gap,recur,fibreMap,fibre,sharp,bridgeData,sharpLaunch,sectionData,a,N,admit⟩ := maps h hH w
  have refReg : ContDiff ℝ 1 (Sf w) := (ref w).joint.1.of_le (by decide)
  have sr : ContDiff ℝ 1 (S:Plane→ℝ) := Sdata.2.2.1.1
  have ss := Sdata.2.1.2.2.1
  have sl := Sdata.2.1.2.2.2
  have σleft := Sdata.2.2.2.1
  have σright := Sdata.2.2.2.2.1
  have σreg := Sdata.2.2.2.2.2.1
  have fixed := Sdata.2.2.2.2.2.2.2.1
  have tang := Sdata.2.2.2.2.2.2.2.2.2.1
  have capS (z : Plane) : |S z|≤old.strip+1 := by
    have a := abs_add_le (S z-Sf w z) (Sf w z)
    rw [sub_add_cancel] at a
    have b : |S z-Sf w z|≤1 := ss z
    linarith only [a,b,(ref w).strip z]
  have rj (p : State) (pb : ‖p‖<P₀) :
      FiniteJetBound 2 (Crk*h) (fun q=>scaledDividedMap (oriented T w) (r^2) (w.sign*h) q-q) p := by
    have s := scaled_stage_output_second_jet (T:=oriented T w) P₀1 Ks1 Bt1 (by rw [τabs]; exact small)
      row wt sbd slip sreg sfd sfdlip p pb
    have b : 2*|w.sign*h| *Bt*Ks≤1 := by rw [τabs]; linarith only [small]
    have j := scaled_divided_increment_second_jet νp.le ν1 P₀1 pb.le b s
    exact j.1.mono le_rfl (le_of_eq (by rw [τabs]; unfold Crk; ring))
  have ht : h∈Icc (-(2*H₀)) (2*H₀) := ⟨by linarith only [hp,Hp,H₀H],by linarith only [hH₀.2,Hp,H₀H]⟩
  have td := ambient_actual_time_derivative_lip hp hH₀.2 (zero_le_one.trans K1) Kaux1 timeSmall move
    refReg (ref w).strip (satAuxSame w) (tangent w) (auxJet w) (flow w)
  have td' (p : State) (ps : p∈normalOpenStrip (Sf w)) (q : State) (qs : q∈normalOpenStrip (Sf w)) :
      ‖fderiv ℝ time p-fderiv ℝ time q‖≤Ctime*h*‖p-q‖ := (td p ps q qs).trans_eq (by unfold Ctime; ring)
  have md := actual_completed_joint_map_derivative_lip (T:=oriented T w) (RK:=RK) (buf w) valid ms hp.le Crkp.le Ctimep.le
    (zero_le_one.trans K1) Q0 refReg (ref w).strip sampleBound
    (jet_mono' (cutJ w) le_rfl (Qle w)) ((flow w).short.regular h ht)
    (fun p=>(ambient_time_increment_jets (flow w) νp.le (zero_le_one.trans K1) hH₀ (Hp.trans_le H₀H) p).1) td' rj
    (fun p hv=>(mapjets p hv).2.2) (fun p ps nz=>((margins p ps).2.2.2.2.2 nz).1)

  let β := 1-r^2*D*h*L
  let q := 1-min old.κ (7*U.δ/8)*h/2
  have baseSmall : r^2*D*h*L≤1/2 := by
    have e := (le_div_iff₀ (show 0<2*D*L by positivity)).mp (hh.2.trans faces.2.2.2.2.2)
    nlinarith only [e,mul_le_mul_of_nonneg_right ν1 (show 0≤D*h*L by positivity)]
  have gap₂ : lam*h≤β^2-q := by
    have e := mul_le_mul_of_nonneg_right νsmall hp.le
    dsimp [β,q,lam] at *
    nlinarith only [e,sq_nonneg (r^2*D*h*L)]
  obtain ⟨σ',li,ri,il,mb⟩ := mult S sr ss sl
  have σeq : σ'=σ := funext fun z=>by rw [←σleft (σ' z),ri z]
  have mb' (z : Plane) : |numericalFixedTargetMultiplier P S σ z|≤q := by
    rw [←σeq]; exact (mb z).2.2.2.2
  have dl := numerical_fixed_graph_joint_derivative_lip νp.le hp Dp.le L1 CjointP.le lamp
    baseSmall gap₂ q0 sr σreg capS sl σright fixed tang (fun z=>(fibre z).1)
    (fun p hv=>⟨(mapjets p hv).1,(mapjets p hv).2.1⟩) mb' md
  have rem := numerical_fixed_graph_second_remainder M₂p.le νp.le sr dl

  have bigTime : 10*h*Kaux≤1 := by
    have e := (le_div_iff₀ (show 0<10*Kaux by positivity)).mp (hh0.2.trans newfaces.2.1)
    nlinarith only [e]
  have halfMove : h*K≤1/2 := by
    have e := (le_div_iff₀ (show 0<2*K by positivity)).mp (hh0.2.trans newfaces.2.2.1)
    nlinarith only [e]
  have tc2 := ambient_actual_time_c2 hp hH₀.2 (zero_le_one.trans K1) Kaux1 bigTime halfMove
    (ref w).joint (buf w).smooth₁ (ref w).strip (satAuxSame w) (tangent w) (auxJet w) (flow w)
  have pc2 := actual_completed_map_c2 (T:=oriented T w) (RK:=RK) (buf w) valid ms refReg
    (ref w).strip sampleBound tc2 rj (fun p hv=>(mapjets p hv).2.2)
    (fun p ps nz=>((margins p ps).2.2.2.2.2 nz).1)
  have centerSmall : Ccenter*r^2≤1/8 := by
    have e := (le_div_iff₀ (show 0<8*Ccenter by positivity)).mp (νr.trans (hr0.2.trans (min_le_right ..)))
    linarith only [e]
  have center (z : Plane) (nz : (buf w).χ₁ z≠0) : Sf w z≤ -(3/8) := by
    have one := (old.cut w).plateau z ((buf w).support₁ z nz).1
    have ne : old.χ w z≠0 := by rw [one]; norm_num
    have side := ((old.cut w).support z ne).1.2
    have dx : (U.δ/2)/2≤|z.1| := by
      cases w <;> dsimp [Wing.sign] at side <;>
      linarith only [side,δp,le_abs_self z.1,neg_abs_le z.1]
    have lw : |z.2|≤W := Lbound _ ⟨by linarith only [((buf w).support₁ z nz).2.2.1],
      by linarith only [((buf w).support₁ z nz).2.2.2]⟩
    have sx : |axisPartial (1,0) (Sf w) z|≤B := by
      have a := (axis_partial_jet (n:=5) (d:=(1,0)) (by norm_num [Prod.norm_def]) (ref w).joint).2 z 0 (by decide)
      simpa [norm_iteratedFDeriv_zero] using a
    have b := canonical_bridge_reference_center νp.le (half_pos δp) A0 Bp.le dx lw ((ref w).strip z) sx (tangent w z nz)
    have e : |Sf w z+1/2|≤1/8 := b.trans centerSmall
    linarith only [(abs_le.mp e).2]
  have close (z : Plane) : |S z-Sf w z|≤1/8 := by
    have e := (le_div_iff₀ (show 0<8*Av by positivity)).mp (hh0.2.trans newfaces.2.2.2.1)
    have b := mul_le_mul_of_nonneg_left (mul_le_mul h1 ν1 νp.le zero_le_one)
      (show 0≤Av*h by positivity)
    have a := Sdata.2.1.1 z
    nlinarith only [e,b,a]
  have smallD : Cd*h^2≤1/8 := by
    have e := (le_div_iff₀ (show 0<8*Cd by positivity)).mp (hh0.2.trans newfaces.2.2.2.2.1)
    nlinarith only [e,mul_le_mul_of_nonneg_right h1 (show 0≤Cd*h by positivity)]
  have drift := numerical_completed_global_drift νp hp hH₀.2 γp.le (buf w).range₁ center close smallD (flow w)
    (fun z=>((defect (z,S z) (ss z)).2.1).value)
  have tail : ∀ z, 2*U.δ+2*m<outward w*z.1 →
      |S (numericalGraphBase P S z)-Sf w (numericalGraphBase P S z)|≤Real.exp (-γ*h)*|S z-Sf w z| := by
    intro z hz
    have zero : (buf w).χ₀ z=0 := by
      by_contra nz
      have a := ((buf w).support₀ z nz).1
      cases w <;> dsimp [outward] at hz <;> linarith only [a,hz,le_abs_self z.1,neg_abs_le z.1]
    have eq := (margins (z,S z) (ss z)).2.2.2.1 zero
    have normal := ((flow w).normal (z,S z) (ss z) h ⟨hp.le,hH₀.2⟩).2
    have ye : S (numericalGraphBase P S z)=(g w (z,S z) h).2 :=
      (fixed z).symm.trans (congrArg Prod.snd eq)
    have xe : numericalGraphBase P S z=(g w (z,S z) h).1 := congrArg Prod.fst eq
    rw [ye,xe]
    exact normal
  have tailData := numerical_exterior_reference_germ (w:=w) (show 0<h*r^2/8 by positivity)
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by nlinarith only [mul_pos γp hp]))
    σright drift (fun z=>ss z) tail
  have s2 := numerical_fixed_graph_c2_from_exterior sr σreg ((ref w).joint.1.of_le (by decide))
    σleft σright fixed (fun z=>pc2 (z,S z) (fibre z).1) tailData.1 tailData.2
  have op : IsOpen (normalOpenStrip (Sf w)) := isOpen_lt
    (continuous_snd.sub (refReg.continuous.comp continuous_fst)).abs continuous_const
  have mLip : LipschitzOnWith ⟨Cjoint*h,by positivity⟩ (fderiv ℝ P) (normalOpenStrip (Sf w)) :=
    LipschitzOnWith.of_dist_le_mul fun p ps q qs=>by rw [dist_eq_norm,dist_eq_norm]; exact md p ps q qs
  have pjet (p : State) (ps : p∈normalOpenStrip (Sf w)) :
      ContDiffAt ℝ 2 P p ∧ ‖iteratedFDeriv ℝ 2 P p‖≤Cjoint*h := by
    refine ⟨pc2 p ps,?_⟩
    rw [←norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]
    exact norm_fderiv_le_of_lipschitzOn ℝ (op.mem_nhds ps) mLip
  have sLip : LipschitzWith ⟨M₂,M₂p.le⟩ (fderiv ℝ (S:Plane→ℝ)) :=
    LipschitzWith.of_dist_le_mul fun z u=>by rw [dist_eq_norm,dist_eq_norm]; exact dl z u
  have sj2 (z : Plane) : ‖iteratedFDeriv ℝ 2 (S:Plane→ℝ) z‖≤M₂ ∧
      ‖iteratedFDeriv ℝ 2 (fun b=>r^2*S b) z‖≤r^2*M₂ := by
    have b : ‖iteratedFDeriv ℝ 2 (S:Plane→ℝ) z‖≤M₂ := by
      rw [←norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]
      exact norm_fderiv_le_of_lipschitz ℝ sLip
    refine ⟨b,?_⟩
    have eq : iteratedFDeriv ℝ 2 (fun b=>r^2*S b) z=r^2 • iteratedFDeriv ℝ 2 (S:Plane→ℝ) z := by
      change iteratedFDeriv ℝ 2 (r^2 • (S:Plane→ℝ)) z=r^2 • iteratedFDeriv ℝ 2 (S:Plane→ℝ) z
      exact iteratedFDeriv_const_smul_apply (a:=r^2) s2.contDiffAt
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg νp.le]
    exact mul_le_mul_of_nonneg_left b νp.le
  have psmall : |w.sign*h| *Bt*Kphy≤1/2 := by
    rw [τabs]
    have e := (le_div_iff₀ (show 0<2*Bt*Kphy by positivity)).mp (hh0.2.trans newfaces.2.2.2.2.2.1)
    nlinarith only [e]
  have pl (l : ℝ) (hl : |l|≤W) (p q : Plane) (pb : ‖p‖≤d) (qb : ‖q‖≤d) :
      ‖vector (canonicalDatum ρ) (r^2) (r^2*l) p-vector (canonicalDatum ρ) (r^2) (r^2*l) q‖≤Kphy*‖p-q‖ := by
    exact (convex_closedBall (0:Plane) d).norm_image_sub_le_of_norm_fderiv_le
      (fun v hv=>(phys (r^2) ⟨νp.le,ν1⟩ l hl v (by simpa using hv)).regular.differentiableAt (by simp))
      (fun v hv=>by rw [←norm_iteratedFDeriv_one]; exact (phys (r^2) ⟨νp.le,ν1⟩ l hl v (by simpa using hv)).bound 1 (by decide))
      (show q∈closedBall 0 d by simpa using qb) (show p∈closedBall 0 d by simpa using pb)
  have roomh : 3*(h*r^2)≤U.δ/8 := by
    have e := hh0.2.trans newfaces.2.2.2.2.2.2
    nlinarith only [e,mul_le_of_le_one_right hp.le ν1]
  have tc (l : ℝ) (hl : l∈Icc U'.Llo U'.Lhi) := admit.arcs l hl
  have launch (l : ℝ) (hl : l∈Icc U'.Llo U'.Lhi) (t : ℝ) (ht : t∈Icc (3*U'.δ/4) (a l)) :
      base w l t∈collar U.δ w×ˢ Icc U.Llo U.Lhi := by
    have g := tc l hl
    have tu : t≤U.δ := by
      have e : t≤3*U.δ/4+3*(h*r^2) := ht.2.trans g.range.2
      linarith only [e,roomh,δp]
    have tl : 3*U.δ/4≤t := ht.1
    refine ⟨?_,hl⟩
    cases w <;> simp only [base,outward,collar,mem_Icc,one_mul,neg_one_mul] <;>
      constructor <;> linarith only [tl,tu,δp]
  have cu (l : ℝ) (hl : l∈Icc U'.Llo U'.Lhi) (t : ℝ) (ht : t∈Icc (3*U'.δ/4) (a l)) :
      ContDiffAt ℝ 2 φ (outward w*t) := by
    have a := launch l hl t ht
    have hx : |outward w*t|<3*U.δ := by
      cases w <;> simp only [base,outward,collar,one_mul,neg_one_mul] at a ⊢ <;>
        exact abs_lt.mpr ⟨by linarith only [a.1.1,a.1.2,δp],by linarith only [a.1.1,a.1.2,δp]⟩
    apply (show ContDiffAt ℝ 2 (fun x : ℝ=>x^2) (outward w*t) by fun_prop).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hx] with x hx
    exact curve x hx.le
  have fz (z : Plane) : (numericalGraphBase P S z).2=z.2 := (margins (z,S z) (ss z)).1
  have agree (z : Plane) (zs : z∈(buf w).core) : P (z,S z)=RK (z,S z) :=
    (margins (z,S z) (ss z)).2.2.2.2.1 zs
  have cbase : Continuous (numericalGraphBase P S) := by
    have sr' : ContDiff ℝ 1 (fun z : Plane=>(z,S z)) := contDiff_id.prodMk sr
    have r : ContDiff ℝ 1 (numericalGraphBase P S) := by
      apply contDiff_iff_contDiffAt.mpr
      intro z
      change ContDiffAt ℝ 1 ((fun p : State=>(P p).1) ∘ (fun z : Plane=>(z,S z))) z
      exact ((pc2 (z,S z) (fibre z).1).of_le (by decide : (1:ℕ∞ω)≤2)).fst.comp z sr'.contDiffAt
    exact r.continuous
  refine ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,Sentry,scr,scs,scl,cand,fixval,corrEntry,
    q0,qgap,gap,recur,fibreMap,fibre,sharp,bridgeData,sharpLaunch,sectionData,a,N,admit,md,dl,rem.1,rem.2,pjet,drift,tailData.1,s2,sj2,?_⟩
  intro l hl
  have low : U.Llo≤l := hl.1
  have high : l≤U.Lhi := hl.2
  have lw : |l|<W := abs_lt.mpr ⟨by unfold W; linarith only [low,neg_abs_le U.Llo,abs_nonneg U.Lhi],
    by unfold W; linarith only [high,le_abs_self U.Lhi,abs_nonneg U.Llo]⟩
  have st := canonical_branch_joint_regular (T:=T) (w:=w) region dp Kphy1 lw hp.le row psmall pl
  have g := tc l hl
  refine ⟨st,?_,?_⟩
  · intro i hi t ht
    exact ⟨same_completed_phase_joint_regular st s2 (cu l hl t ht) g hi ht,
      same_completed_target_joint_chart st s2 (cu l hl t ht) g hi ht⟩
  · intro i hi
    dsimp only
    intro j k
    have ha : base w l (a l)∈(buf w).core :=
      (buf w).core_collar (launch l hl (a l) ⟨by linarith only [g.range.1,mul_pos hp νp],le_rfl⟩)
    exact same_completed_target_seam_jet rp (buf w) ha agree fixed fz cbase g.endpoint j k

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

/-! Retained construction: MatchedCommonActualBridgeHessianCenter. -/
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction MeasureTheory
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback
open scoped Topology ContDiff BigOperators NNReal
noncomputable section
set_option maxRecDepth 5000

set_option maxHeartbeats 4000000 in
def ActualAmbientBridgeHessianCenterWithRoom {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ H₀≥H, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0, ∃ Cd>0, ∃ Av>0, ∃ Aj>0,
    ∃ Mv>0, ∃ MR≥0, ∃ MC≥(1:ℝ), ∃ Cres>0, ∃ Ccorr>0,
    ∃ Ct>0, ∃ Cinc≥(0:ℝ), ∃ Cbase≥(0:ℝ), ∃ C17>0, ∃ Cmap>0, ∃ Cfibre>0, ∃ C18>0, ∃ Kbridge>0, ∃ Klaunch>0, ∃ Ccell>0, ∃ Csection>0, ∃ η>0, ∃ Cjoint>0, ∃ M₂>0, ∃ K23>0,
    ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d>0,
    ∃ old : TransitionCompletion U, ∃ m>0, m≤U.δ/512 ∧
    ∃ buf : (w : Wing)→CompletionBuffer U w m, ∃ sat : Wing→ℝ→ℝ,
    let U' := bridgeAdmissionGeometry U cap
    RetainedOriginalDetuningRoom U ∧ U.valid ∧ U'.valid ∧ critical J U' φ ∧
    U'.stageRegion=ball 0 d ∧ U'.graphRegion=ball 0 (d/2) ∧
    U'.driftLo=1/16 ∧ U'.driftHi=3 ∧
    (∀ x, |x|≤3*U.δ → φ x=x^2) ∧
    (∀ w v, |v|≤old.strip+2 → sat w v=v) ∧ η≤U.δ/8 ∧
    ∀ r∈Ioc 0 R, ∃ (Sf : Wing→Plane→ℝ) (f : Selection)
      (refg : Wing→Plane→ℝ→Plane) (g : Wing→State→ℝ→State),
      flowOK U' φ J r f ∧ enhanced U' φ J r B_enh ℓ_enh f ∧
      (∀ w, FlowCollarData J U φ w d r B (Sf w) ∧
        f.m w=(fun x L=>φ x+r^2*Sf w (x,L)) ∧
        TransitionReferenceWing F J φ U w d r B old (Sf w) ∧
        ReferenceTimePaths w (r^2) old.κ H₀ Kref (buf w).χ₁ (Sf w) (refg w) ∧
        AmbientTimeData w (r^2) old.κ H₀ K γ (buf w).χ₁ (Sf w) (sat w) (g w) (refg w) ∧
        (∀ p∈normalStrip (Sf w), (buf w).χ₀ p.1≠0 →
          ∃ y : ℝ→Plane, y 0=chartInput φ (r^2) p.2 p.1 ∧
            (∀ t∈Icc (-(2*H₀)) (2*H₀), ‖y t‖≤3*d/4 ∧
              HasDerivAt y (vector J (r^2) (r^2*p.1.2) (y t)) t) ∧
            ∀ h∈Icc (-(2*H₀)) (2*H₀), dividedEndpoint φ (r^2) p.1 (y (w.sign*h))=g w p h)) ∧
      ∀ θ : F.Param, ∃ V : Wing→Plane→ℝ,
        (∀ w z, continuousNormalOperator w (r^2) old.κ (buf w).χ₁ (Sf w) (V w) z=
          commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
            (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w) z) ∧
        (∀ w : Wing,
          let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
            (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
          let c := completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)
          boundedJointJet 5 MR R3 ∧ boundedJointJet 4 Mv (V w) ∧
          (∀ Y : Plane→ℝ, Differentiable ℝ Y → (∃ A, ∀ z, |Y z|≤A) →
            (∀ z, continuousNormalOperator w (r^2) old.κ (buf w).χ₁ (Sf w) Y z=R3 z) → Y=V w) ∧
          ∀ h∈Icc 0 H₀, ∀ z,
            V w z-normalTransport c (refg w) h (V w) z=
              (∫ t in 0..h, normalTransport c (refg w) t R3 z) ∧
            |V w z-normalTransport c (refg w) h (V w) z-h*R3 z|≤MR*(Kref+MC)*h^2) ∧
        ∀ h∈Ioc 0 H, ∀ w : Wing,
          let RK := originalMap (F.atParam θ) J φ w d (r^2) h
          let time := fun p=>g w p h
          let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
          let P_ref := referenceCommonStep (F.atParam θ) J φ w d (r^2) h (buf w).χ₀ (Sf w) (refg w)
          let c := completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)
          (∀ p : State, |p.2|<old.strip+2 →
            FiniteJetBound 1 (D*h) (fun q=>P q-q) p ∧
            FiniteJetBound 1 (r^2*D*h) (fun q=>(P q).1-q.1) p ∧
            anchoredDifference (buf w).χ₀ (Sf w) (localDifference RK time) p=
              maskedDifference (buf w).χ₀ (localDifference RK time) p) ∧
          (∀ p∈normalStrip (Sf w),
            FiniteJetBound 1 (Cd*h^3) (fun q=>P q-time q) p ∧
            FiniteJetBound 1 (r^2*Cd*h^3) (fun q=>(P q).1-(time q).1) p ∧
            (p.1∈tsupport (buf w).χ₀ →
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*p.1.2)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1) ∧
              FiniteJetBound 1 (Cd*h^3) (fun q=>RK q-time q) p ∧
              FiniteJetBound 1 (r^2*Cd*h^3) (fun q=>(RK q).1-(time q).1) p)) ∧
          (∀ S : Plane→ℝ, ContDiff ℝ 1 S →
            (∀ z, (z,S z)∈normalStrip (Sf w)) →
            (∀ z u, |S z-S u|≤(B+1)*‖z-u‖) →
            ∃ σ : Plane→Plane,
              Function.LeftInverse σ (numericalGraphBase P S) ∧
              Function.RightInverse σ (numericalGraphBase P S) ∧
              (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧
              ∀ z, DifferentiableAt ℝ σ z ∧
                DifferentiableAt ℝ (numericalGraphHeight P S σ) z ∧
                ‖fderiv ℝ (numericalGraphHeight P S σ) z‖≤4*(B+1) ∧
                HasDerivAt (fun s : ℝ=>
                  (P (σ z,S (σ z)+s)).2-
                    numericalGraphHeight P S σ (P (σ z,S (σ z)+s)).1)
                  (numericalFixedTargetMultiplier P S σ z) 0 ∧
                |numericalFixedTargetMultiplier P S σ z|≤1-min old.κ (7*U.δ/8)*h/2) ∧
          (0≤1-min old.κ (7*U.δ/8)*h/2 ∧ 1-min old.κ (7*U.δ/8)*h/2<1) ∧
          NumericalInterpolationSecant P (Sf w) (B+1) (r^2*D*h) (1-min old.κ (7*U.δ/8)*h/2) ∧
          NumericalFirstJetConeInvariance P (Sf w) (r^2) h Av Aj B D ∧
          (∀ p∈normalStrip (Sf w),
            (P p).1.2=p.1.2 ∧
            ‖P p-time p‖≤E*h^2 ∧
            |(P p).2-Sf w (P p).1|≤1-γ*h/4 ∧
            ((buf w).χ₀ p.1=0 → P p=time p) ∧
            (p.1∈(buf w).core → P p=RK p) ∧
            ((buf w).χ₀ p.1≠0 →
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*p.1.2)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1))) ∧
          (∀ (S Y : Plane→ℝ) (E : ℝ),
            (∀ z, (z,S z)∈normalStrip (Sf w)) →
            (∀ z, (z,Y z)∈normalStrip (Sf w)) →
            (∀ z u, |S z-S u|≤(B+1)*‖z-u‖) →
            (∀ z u, |Y z-Y u|≤(B+1)*‖z-u‖) →
            (∀ z, |S z-Y z|≤E) →
            ∃ σ τ : Plane→Plane,
              Function.LeftInverse σ (numericalGraphBase P S) ∧ Function.RightInverse σ (numericalGraphBase P S) ∧
              Function.LeftInverse τ (numericalGraphBase P Y) ∧ Function.RightInverse τ (numericalGraphBase P Y) ∧
              (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧ (∀ z u, ‖τ z-τ u‖≤2*‖z-u‖) ∧
              ∀ z, ‖σ z-τ z‖≤2*(r^2*D*h)*E) ∧
          (∀ z : Plane, P (z,Sf w z)=P_ref z ∧
            |(P (z,Sf w z)).2-Sf w (P (z,Sf w z)).1-r^2*h^2*
              (V w (P (z,Sf w z)).1-normalTransport c (refg w) h (V w) (P (z,Sf w z)).1)|≤Cr*h^4*r^2) ∧
          (∃ σ : Plane→Plane,
            Function.LeftInverse σ (numericalGraphBase P (Sf w)) ∧
            Function.RightInverse σ (numericalGraphBase P (Sf w)) ∧
            ∀ z : Plane,
              let v := (P (σ z,Sf w (σ z))).2
              let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
                (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
              let correction := r^2*h^2*(V w z-normalTransport c (refg w) h (V w) z)
              |v-Sf w z-h^3*r^2*R3 z|≤Cr*h^4*r^2 ∧
              |v-Sf w z-correction|≤Cr*h^4*r^2 ∧
              |(liftHeight φ (r^2) z.1 v).2-(liftHeight φ (r^2) z.1 (Sf w z+correction)).2|≤Cr*h^4*r^4) ∧
          (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
            x∈collarFirstEntry U' w r h ∧
            ∀ v, ((x,L),v)∈normalStrip (Sf w) → P ((x,L),v)=RK ((x,L),v)) ∧
          ∃ (S : Plane →ᵇ ℝ) (σ : Plane→Plane),
            C1ClosedConeFixedGraphData P (Sf w) (r^2) h Av Aj B S σ ∧
            (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
              let p : State := ((x,L),S (x,L))
              RK p=P p ∧ (RK p).2=S (RK p).1 ∧ (RK p).1.2=L ∧
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*L)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1) ∧
              chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1=
                liftHeight φ (r^2) (RK p).1.1 (S (RK p).1) ∧
              |(liftHeight φ (r^2) x (S (x,L))).2-f.m w x L|≤Av*h^2*r^4) ∧
            let Sc := correctedReferenceGraph (Sf w) (V w) (r^2) h
            ContDiff ℝ 1 Sc ∧ (∀ z, (z,Sc z)∈normalStrip (Sf w)) ∧
            (∀ z u, |Sc z-Sc u|≤(B+1)*‖z-u‖) ∧
            (∃ τ : Plane→Plane,
              Function.LeftInverse τ (numericalGraphBase P Sc) ∧
              Function.RightInverse τ (numericalGraphBase P Sc) ∧
              ContDiff ℝ 1 τ ∧ (∀ z u, ‖τ z-τ u‖≤2*‖z-u‖) ∧
              (∀ z,
                ‖τ z-refg w z (-h)‖≤correctedSourceBudget (B+1) D Cd Mv*h^3*r^2 ∧
                |numericalGraphHeight P Sc τ z-Sc z|≤Cres*h^4*r^2) ∧
              let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
                (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
              let res := fun z=>numericalGraphHeight P Sc τ z-Sc z
              let df := correctedTargetCubicDefectResidual (Sf w) (V w) R3 P time (r^2) h τ
              let Ctot := (2*((1+3*B)*Cd)*(B+1)+r^2*MR)*h^3+Ct*h^4*r^2
              ((fun s=>relativeNormalOutput Sc P (s,Sc s))=res ∘ numericalGraphBase P Sc) ∧
              ∀ z,
                FiniteJetBound 1 (Ct*h^4*r^2) (correctedTargetTransportResidual (Sf w) (V w) R3 time (r^2) h τ) z ∧
                FiniteJetBound 1 Ctot res z ∧
                FiniteJetBound 1 (r^2*Ctot)
                  (fun u=>(liftHeight φ (r^2) u.1 (numericalGraphHeight P Sc τ u)).2-
                    (liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
                ‖fderiv ℝ res z‖≤‖fderiv ℝ df z‖+Ct*h^4*r^2 ∧
                ‖fderiv ℝ df z‖≤‖fderiv ℝ res z‖+Ct*h^4*r^2 ∧
                ‖fderiv ℝ (fun s=>relativeNormalOutput Sc P (s,Sc s)) z‖≤
                  (1+r^2*D*h*(B+1))*‖fderiv ℝ res (numericalGraphBase P Sc z)‖ ∧
                let a := Cubic.alpha (oriented (F.atParam θ) w)
                let b := Cubic.beta (oriented (F.atParam θ) w)
                let R := fun u=>P (u,Sc u)-time (u,Sc u)-
                  ((buf w).χ₀ u*(r^2*(w.sign*h)^3)) • affineCubicDivided (r^2) a b (Sf w) u
                FiniteJetBound 1 (r^2*Cinc*h^4) R z ∧
                FiniteJetBound 1 (r^4*Cbase*h^4) (fun u=>(R u).1) z ∧
                FiniteJetBound 1 (C17*h^4*r^2) df z ∧
                FiniteJetBound 1 ((C17+Ct)*h^4*r^2) res z ∧
                FiniteJetBound 1 ((C17+Ct)*h^4*r^4)
                  (fun u=>(liftHeight φ (r^2) u.1 (numericalGraphHeight P Sc τ u)).2-
                    (liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
                ‖numericalGraphBase P Sc (σ z)-z‖≤D*Ccorr*h^4*r^4 ∧
                ‖σ z-τ z‖≤2*D*Ccorr*h^4*r^4) ∧
            (∀ z, |S z-Sc z|≤Ccorr*h^3*r^2 ∧
              |(liftHeight φ (r^2) z.1 (S z)).2-(liftHeight φ (r^2) z.1 (Sc z)).2|≤Ccorr*h^3*r^4) ∧
            (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
              |(liftHeight φ (r^2) x (S (x,L))).2-f.m w x L-h^2*r^4*V w (x,L)|≤Ccorr*h^3*r^4) ∧
            let β := 1-r^2*D*h*(B+1)
            let q := 1-min old.κ (7*U.δ/8)*h/2
            let Err := fun z=>S z-Sc z
            let pre := fun s=>relativeNormalOutput Sc P (s,Sc s)
            0≤q ∧ q<β ∧ min old.κ (7*U.δ/8)*h/4≤β-q ∧
            (∀ z, β*‖fderiv ℝ Err z‖≤q*‖fderiv ℝ Err (σ z)‖+
              ‖fderiv ℝ pre (σ z)‖+(B+1)*correctedFibreDerivativeVariation P S Sc (σ z)) ∧
            (∀ p∈normalOpenStrip (Sf w), ∀ q∈normalOpenStrip (Sf w), p.1=q.1 →
              ‖fderiv ℝ P p-fderiv ℝ P q‖≤Cmap*h*‖p-q‖ ∧
              ‖fderiv ℝ (relativeNormalOutput Sc P) p-fderiv ℝ (relativeNormalOutput Sc P) q‖≤Cfibre*h*‖p-q‖) ∧
            (∀ z, (z,S z)∈normalOpenStrip (Sf w) ∧ (z,Sc z)∈normalOpenStrip (Sf w) ∧
              correctedFibreDerivativeVariation P S Sc z≤Cfibre*h*|S z-Sc z| ∧
              correctedFibreDerivativeVariation P S Sc z≤Cfibre*Ccorr*h^4*r^2) ∧
            (∀ z, FiniteJetBound 1 (C18*h^3*r^2) Err z ∧
              FiniteJetBound 1 (C18*h^3*r^4)
                (fun u=>(liftHeight φ (r^2) u.1 (S u)).2-(liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
              FiniteJetBound 1 (C18*h^3*r^4)
                (fun u=>(liftHeight φ (r^2) u.1 (S u)).2-f.m w u.1 u.2-h^2*r^4*V w u) z) ∧
            SameCompletedBridgeData (ρ:=ρ) (F.atParam θ) φ U' w d r h Kbridge P S σ ∧
            (∀ z∈collar U'.δ w×ˢ Icc U'.Llo U'.Lhi, |axisPartial (1,0) S z|≤Klaunch*r^2) ∧
            SameCompletedSectionData (ρ:=ρ) (F.atParam θ) φ U' w d r h Kbridge Ccell Csection P S σ ∧
            ∃ (a : ℝ→ℝ) (N : ℝ→ℕ),
              SameCompletedWingAdmission (ρ:=ρ) (F.atParam θ) φ U' w d r h η Kbridge Ccell Csection P S σ a N ∧
              (∀ p∈normalOpenStrip (Sf w), ∀ q∈normalOpenStrip (Sf w),
                ‖fderiv ℝ P p-fderiv ℝ P q‖≤Cjoint*h*‖p-q‖) ∧
              (∀ z u, ‖fderiv ℝ S z-fderiv ℝ S u‖≤M₂*‖z-u‖) ∧
              (∀ z u, |S u-S z-fderiv ℝ S z (u-z)|≤M₂*‖u-z‖^2) ∧
              (∀ z u, |r^2*S u-r^2*S z-r^2*fderiv ℝ S z (u-z)|≤r^2*M₂*‖u-z‖^2) ∧
              (∀ p∈normalOpenStrip (Sf w), ContDiffAt ℝ 2 P p ∧ ‖iteratedFDeriv ℝ 2 P p‖≤Cjoint*h) ∧
              (∀ z, outward w*z.1-outward w*(numericalGraphBase P S z).1≥h*r^2/8) ∧
              (∀ z, 2*U.δ+2*m<outward w*z.1 → S z=Sf w z) ∧
              ContDiff ℝ 2 (S:Plane→ℝ) ∧
              (∀ z, ‖iteratedFDeriv ℝ 2 (S:Plane→ℝ) z‖≤M₂ ∧
                ‖iteratedFDeriv ℝ 2 (fun b=>r^2*S b) z‖≤r^2*M₂) ∧
              (∀ L∈Icc U'.Llo U'.Lhi,
                BranchRegular (F.atParam θ) J U' w d (r^2) h L ∧
                (∀ i≤N L+1, ∀ t∈Icc (3*U'.δ/4) (a L),
                  let q := phaseImage (F.atParam θ) J φ w d r h S i
                  ContDiffAt ℝ 2 q (t,L) ∧ Nonempty (TargetChart q (t,L))) ∧
                ∀ i≤N L,
                  let q := phaseImage (F.atParam θ) J φ w d r h S
                  ∀ (j : TargetChart (q i) (3*U'.δ/4,L)) (k : TargetChart (q (i+1)) (a L,L)),
                    TargetSeam j k) ∧
              min old.κ (7*U.δ/8)*h/4≤β^2-q ∧
              (∀ z, FiniteJetBound 3 (B+Mv) Sc z) ∧
              ContDiff ℝ 3 Sc ∧
              (∀ z, correctedHessianFibreVariation P S Sc z≤
                (1+(B+1))*‖iteratedFDeriv ℝ 2 P (z,S z)-iteratedFDeriv ℝ 2 P (z,Sc z)‖+
                correctedHessianProjectionBudget (B+Mv) D Cjoint Cjoint*Ccorr*h^4*r^2) ∧
              (∃ τ : Plane→Plane,
                Function.LeftInverse τ (numericalGraphBase P Sc) ∧
                Function.RightInverse τ (numericalGraphBase P Sc) ∧
                ContDiff ℝ 2 τ ∧
                let Fc := numericalGraphBase P Sc
                let res := fun z=>numericalGraphHeight P Sc τ z-Sc z
                ContDiff ℝ 2 res ∧
                (∀ z, FiniteJetBound 1 ((C17+Ct)*h^4*r^2) res z) ∧
                (∀ z, ‖iteratedFDeriv ℝ 2 pre z‖≤
                  (1+r^2*D*h*(B+1))^2*‖iteratedFDeriv ℝ 2 res (Fc z)‖+
                    (C17+Ct)*(Cjoint*(B+1)^2+r^2*D*(B+Mv))*h^5*r^2) ∧
                ∀ y, β^2*‖iteratedFDeriv ℝ 2 Err y‖≤q*‖iteratedFDeriv ℝ 2 Err (σ y)‖+
                  (1+r^2*D*h*(B+1))^2*‖iteratedFDeriv ℝ 2 res (Fc (σ y))‖+
                  (B+1)^2*(1+(B+1))*
                    ‖iteratedFDeriv ℝ 2 P (σ y,S (σ y))-iteratedFDeriv ℝ 2 P (σ y,Sc (σ y))‖+
                  K23*h^4*r^2) ∧
              let center := sameGluedGraph (ρ:=ρ) (F.atParam θ) φ U' w d r h S a N 0
              ContDiffOn ℝ 2 center (Icc U'.Llo U'.Lhi) ∧
              ∀ L∈Icc U'.Llo U'.Lhi,
                ∃ t∈Icc (3*U'.δ/4) (a L),
                  (arcPoint (F.atParam θ) J φ w d r h L S (N L+1) t).1=0 ∧
                  ∃ g : TargetChart (phaseImage (F.atParam θ) J φ w d r h S (N L+1)) (t,L),
                    center=ᶠ[𝓝[Icc U'.Llo U'.Lhi] L] fun l=>g.height (0,l)



set_option maxHeartbeats 15000000 in
/-- The exact second-order recurrence retains only the actual
aligned residual Hessian and the actual ambient fibre Hessian
gap as unclosed forcings. Separately, the selected glued
center function is C² on the original detuning interval. -/
theorem theorem_a_ii_ambient_bridge_hessian_center_with_room {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientBridgeHessianCenterWithRoom (ρ:=ρ) F := by
  classical
  unfold ActualAmbientBridgeHessianCenterWithRoom
  have parent := theorem_a_ii_ambient_bridge_second_secant_with_room hΩ F
  unfold ActualAmbientBridgeSecondSecantWithRoom at parent
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,Cmap,Cmapp,Cfibre,CfibreP,C18,C18p,
    Kbridge,Kbridgep,Klaunch,Klaunchp,Ccell,Ccellp,Csection,Csectionp,η,ηp,Cjoint,CjointP,M₂,M₂p,
    U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,ηδ,select⟩ := parent
  let U' := bridgeAdmissionGeometry U cap
  let L := B+1
  let M := B+Mv
  have L1 : 1≤L := by unfold L; linarith
  have L0 := zero_le_one.trans L1
  have M0 : 0≤M := by unfold M; positivity
  have δp := valid.1
  let lam := min old.κ (7*U.δ/8)/4
  have lamp : 0<lam := div_pos (lt_min old.κ_pos (by positivity)) (by norm_num)
  let K0 := correctedSecondTransportBudget L Cjoint Cfibre M D Ccorr C18
  let Kp := correctedHessianProjectionBudget M D Cjoint Cjoint
  let K23 := K0+L^2*Kp*Ccorr+(C17+Ct)*(Cjoint*L^2+D*M)
  have K0p : 0<K0 := by unfold K0 correctedSecondTransportBudget; positivity
  have Kpp : 0<Kp := by unfold Kp correctedHessianProjectionBudget; positivity
  have K23p : 0<K23 := by unfold K23; positivity
  let R' := min R (min 1 (lam/(2*D*L)))
  have R'p : 0<R' := lt_min Rp (lt_min zero_lt_one (by positivity))
  let H' := min H (min 1 (min (1/(2*D*L)) (U.δ/24)))
  have H'p : 0<H' := lt_min Hp (lt_min zero_lt_one (lt_min (by positivity) (by positivity)))
  have rfaces : R'≤R ∧ R'≤1 ∧ R'≤lam/(2*D*L) := by
    have e : R'≤R' := le_rfl
    simpa only [R',le_min_iff] using e
  have hfaces : H'≤H ∧ H'≤1 ∧ H'≤1/(2*D*L) ∧ H'≤U.δ/24 := by
    have e : H'≤H' := le_rfl
    simpa only [H',le_min_iff] using e
  refine ⟨R',R'p,H',H'p,H₀,hfaces.1.trans H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,Cmap,Cmapp,Cfibre,CfibreP,C18,C18p,
    Kbridge,Kbridgep,Klaunch,Klaunchp,Ccell,Ccellp,Csection,Csectionp,η,ηp,Cjoint,CjointP,M₂,M₂p,K23,K23p,
    U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,ηδ,?_⟩
  intro r hr
  have rp := hr.1
  have r1 := hr.2.trans rfaces.2.1
  have νp : 0<r^2 := by positivity
  have ν1 : r^2≤1 := pow_le_one₀ rp.le r1
  have νr : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have νsmall : r^2*D*L≤lam/2 := by
    have e := (le_div_iff₀ (show 0<2*D*L by positivity)).mp (νr.trans (hr.2.trans rfaces.2.2))
    linarith only [e]
  obtain ⟨Sf,f,refg,g,hflow,henh,refs,selected⟩ := select r ⟨rp,hr.2.trans rfaces.1⟩
  refine ⟨Sf,f,refg,g,hflow,henh,refs,?_⟩
  intro θ
  obtain ⟨V,Vlaw,Vbounded,maps⟩ := selected θ
  refine ⟨V,Vlaw,Vbounded,?_⟩
  intro h hh w
  let T := F.atParam θ
  let RK := originalMap T (canonicalDatum ρ) φ w d (r^2) h
  let time := fun p=>g w p h
  let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
  let Sc := correctedReferenceGraph (Sf w) (V w) (r^2) h
  have hp := hh.1
  have h1 := hh.2.trans hfaces.2.1
  have h2 : h^2≤1 := pow_le_one₀ hp.le h1
  obtain ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,Sentry,scr,scs,scl,cand,fixval,corrEntry,
    q0,qgap,gap,recur,fibreMap,fibre,sharp,bridgeData,sharpLaunch,sectionData,a,N,admission,md,dl,rem,remPhys,pjet,drift,tail,s2,sj2,phase⟩ :=
    maps h ⟨hp,hh.2.trans hfaces.1⟩ w
  obtain ⟨τ,τleft,τright,τreg,τlip,τread,preEq,prevj⟩ := cand
  have ref := (refs w).2.2.1
  have refReg : ContDiff ℝ 1 (Sf w) := ref.joint.1.of_le (by decide)
  have sr : ContDiff ℝ 1 (S:Plane→ℝ) := Sdata.2.2.1.1
  have ss := Sdata.2.1.2.2.1
  have sl := Sdata.2.1.2.2.2
  have σleft := Sdata.2.2.2.1
  have σright := Sdata.2.2.2.2.1
  have σreg := Sdata.2.2.2.2.2.1
  have fixed := Sdata.2.2.2.2.2.2.2.1
  have cap (p : State) (ps : p∈normalStrip (Sf w)) : |p.2|≤old.strip+1 := by
    have x := abs_add_le (p.2-Sf w p.1) (Sf w p.1)
    rw [sub_add_cancel] at x
    have b : |p.2-Sf w p.1|≤1 := ps
    linarith only [x,b,ref.strip p.1]
  have capS (z : Plane) : |S z|≤old.strip+1 := cap (z,S z) (ss z)
  have capC (z : Plane) : |Sc z|≤old.strip+1 := cap (z,Sc z) (scs z)
  have sc3 := corrected_reference_third_jet νp.le ν1 h2 Mvp.le ref.joint (Vbounded w).2.1
  have sc2 : ContDiff ℝ 2 Sc := sc3.2.1.of_le (by decide)
  have cm (z : Plane) : ‖iteratedFDeriv ℝ 2 Sc z‖≤M := (sc3.1 z).bound 2 (by decide)
  have sc1 := corrected_reference_derivative_lip νp.le ν1 h2 Bp.le Mvp.le ref.joint (Vbounded w).2.1
  let β := 1-r^2*D*h*L
  let q := 1-min old.κ (7*U.δ/8)*h/2
  have baseSmall : r^2*D*h*L≤1/2 := by
    have e := (le_div_iff₀ (show 0<2*D*L by positivity)).mp (hh.2.trans hfaces.2.2.1)
    nlinarith only [e,mul_le_mul_of_nonneg_right ν1 (show 0≤D*h*L by positivity)]
  have βp : 0<β := by dsimp [β]; linarith
  have gap₂ : lam*h≤β^2-q := by
    have e := mul_le_mul_of_nonneg_right νsmall hp.le
    dsimp [β,q,lam] at *
    nlinarith only [e,sq_nonneg (r^2*D*h*L)]
  obtain ⟨σ',li,ri,il,mb⟩ := mult S sr ss sl
  have σeq : σ'=σ := funext fun z=>by rw [←σleft (σ' z),ri z]
  have mb' (z : Plane) : |numericalFixedTargetMultiplier P S σ z|≤q := by
    rw [←σeq]; exact (mb z).2.2.2.2
  have lower := numerical_inverse_sharp_bound (show 0≤r^2*D*h by positivity) L1 capS sl σright
    (fun p hv=>(mapjets p hv).2.1)
  have errSlope (z : Plane) : ‖fderiv ℝ (fun u=>S u-Sc u) z‖≤C18*h^3*r^2 := by
    rw [←norm_iteratedFDeriv_one]
    exact (sharp z).1.bound 1 le_rfl
  have hc := actual_corrected_hessian_recurrence νp.le ν1 hp L1 Dp.le CjointP.le CfibreP.le M0 Ccorrp.le C18p.le
    βp q0 refReg s2 sc2 σreg (fun z=>(fibre z).1) (fun z=>(fibre z).2.1) ref.strip sl scl σleft σright fixed lower mb'
    pjet (fun p hv=>(mapjets p hv).2.1) (fun p ps q qs eq=>(fibreMap p ps q qs eq).2) cm
    (fun z=>(fixval z).1) errSlope
  have scLip : LipschitzWith ⟨L,L0⟩ Sc := LipschitzWith.of_dist_le_mul fun z u=>by
    rw [Real.dist_eq,dist_eq_norm]; exact scl z u
  have split := actual_relative_normal_hessian_split νp.le ν1 hp h1 L0 Dp.le CjointP.le CjointP.le M0 sc2
    (fun _=>norm_fderiv_le_of_lipschitz ℝ scLip) sc1 cm sc3.2.2 ref.strip pjet md
    (fun p hv=>(mapjets p hv).2.1)
  have fibre2 (z : Plane) : correctedHessianFibreVariation P S Sc z≤
      (1+L)*‖iteratedFDeriv ℝ 2 P (z,S z)-iteratedFDeriv ℝ 2 P (z,Sc z)‖+
      Kp*Ccorr*h^4*r^2 := by
    have e := split (z,S z) (fibre z).1 (z,Sc z) (fibre z).2.1 rfl
    change correctedHessianFibreVariation P S Sc z≤
      (1+L)*‖iteratedFDeriv ℝ 2 P (z,S z)-iteratedFDeriv ℝ 2 P (z,Sc z)‖+
      Kp*h*max ‖z-z‖ |S z-Sc z| at e
    rw [sub_self,norm_zero,max_eq_right (abs_nonneg _)] at e
    exact e.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left (fixval z).1 (show 0≤Kp*h by positivity)).trans_eq (by ring)))
  let Fc := numericalGraphBase P Sc
  let res := fun z=>numericalGraphHeight P Sc τ z-Sc z
  have resJet (z : Plane) : FiniteJetBound 1 ((C17+Ct)*h^4*r^2) res z := (prevj z).2.2.2.2.2.2.2.2.2.1
  have resSlope (z : Plane) : ‖fderiv ℝ res z‖≤(C17+Ct)*h^4*r^2 := by
    rw [←norm_iteratedFDeriv_one]; exact (resJet z).bound 1 le_rfl
  have pre2 := corrected_residual_second_alignment νp.le hp.le Dp.le CjointP.le M0 L1
    (add_nonneg C17p.le Ctp.le) sc2 τreg scl τleft τright (fun z=>(pjet (z,Sc z) (fibre z).2.1).1)
    (fun z=>(pjet (z,Sc z) (fibre z).2.1).2)
    (fun z=>(mapjets (z,Sc z) ((capC z).trans_lt (by linarith))).2.1) cm resSlope
  have preBound (z : Plane) : ‖iteratedFDeriv ℝ 2 (fun u=>relativeNormalOutput Sc P (u,Sc u)) z‖≤
      (1+r^2*D*h*L)^2*‖iteratedFDeriv ℝ 2 res (Fc z)‖+
        (C17+Ct)*(Cjoint*L^2+D*M)*h^4*r^2 := by
    refine (pre2.2.2 z).trans (add_le_add le_rfl ?_)
    have e := mul_le_mul_of_nonneg_right ν1 (show 0≤D*M by positivity)
    have b := mul_le_mul_of_nonneg_left h1 (show 0≤h^4 by positivity)
    calc (C17+Ct)*(Cjoint*L^2+r^2*D*M)*h^5*r^2
        ≤(C17+Ct)*(Cjoint*L^2+D*M)*h^5*r^2 := by
          gcongr
          exact mul_le_of_le_one_left Dp.le ν1
      _≤_ := by nlinarith only [mul_le_mul_of_nonneg_left b (show 0≤(C17+Ct)*(Cjoint*L^2+D*M)*r^2 by positivity)]
  have hessian (y : Plane) : β^2*‖iteratedFDeriv ℝ 2 (fun u=>S u-Sc u) y‖≤
      q*‖iteratedFDeriv ℝ 2 (fun u=>S u-Sc u) (σ y)‖+
      (1+r^2*D*h*L)^2*‖iteratedFDeriv ℝ 2 res (Fc (σ y))‖+
      L^2*(1+L)*‖iteratedFDeriv ℝ 2 P (σ y,S (σ y))-iteratedFDeriv ℝ 2 P (σ y,Sc (σ y))‖+
      K23*h^4*r^2 := by
    exact (hc y).trans ((add_le_add
      (add_le_add (add_le_add le_rfl (preBound (σ y)))
        (mul_le_mul_of_nonneg_left (fibre2 (σ y)) (sq_nonneg L))) le_rfl).trans_eq (by unfold K23; ring))
  have frozen (z : Plane) : (numericalGraphBase P S z).2=z.2 := (margins (z,S z) (ss z)).1
  have agree (z : Plane) (zs : z∈(buf w).core) : P (z,S z)=RK (z,S z) :=
    (margins (z,S z) (ss z)).2.2.2.2.1 zs
  have strict (l : ℝ) : StrictMono (completedInwardRadius P S w l) :=
    actual_radial_base_strict_mono (w:=w) (L:=l) (show 0≤r^2*D*h by positivity)
      L1 baseSmall capS sl (fun p hv=>(mapjets p hv).2.1)
  have roomh : 3*(h*r^2)≤U.δ/8 := by
    have e := hh.2.trans hfaces.2.2.2
    nlinarith only [e,mul_le_of_le_one_right hp.le ν1]
  have plateau (l : ℝ) (hl : l∈Icc U'.Llo U'.Lhi) : base w l (a l)∈(buf w).core := by
    have ar := (admission.arcs l hl).range
    change a l∈Icc (3*U.δ/4+h*r^2/8) (3*U.δ/4+3*(h*r^2)) at ar
    have lower : U.δ/2≤a l := by linarith only [ar.1,δp,mul_pos hp νp]
    have upper : a l≤U.δ := by linarith only [ar.2,roomh,δp]
    apply (buf w).core_collar
    refine ⟨?_,hl⟩
    cases w <;> simp only [base,outward,collar,mem_Icc,one_mul,neg_one_mul] <;>
      constructor <;> linarith only [lower,upper,δp]
  have center := same_completed_center_contDiffOn (U:=U') (Uc:=U) rp hp (show 0<U'.δ from δp) (buf w) admission σleft σright frozen σreg.continuous
    strict agree fixed plateau (fun l hl i hi t ht=>((phase l hl).2.1 i hi t ht).1)
  have gap₂' : min old.κ (7*U.δ/8)*h/4≤β^2-q := by
    rw [show min old.κ (7*U.δ/8)*h/4=lam*h by unfold lam; ring]
    exact gap₂
  exact ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,Sentry,scr,scs,scl,
    ⟨τ,τleft,τright,τreg,τlip,τread,preEq,prevj⟩,fixval,corrEntry,
    q0,qgap,gap,recur,fibreMap,fibre,sharp,bridgeData,sharpLaunch,sectionData,a,N,admission,md,dl,rem,remPhys,pjet,drift,tail,s2,sj2,phase,
    gap₂',sc3.1,sc3.2.1,fibre2,⟨τ,τleft,τright,pre2.1,pre2.2.1,resJet,pre2.2.2,hessian⟩,center.1,center.2⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

/-! Retained construction: MatchedCommonActualBridgeHessianFibre. -/
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction MeasureTheory
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback
open scoped Topology ContDiff BigOperators NNReal
noncomputable section
set_option maxRecDepth 5000

set_option maxHeartbeats 4000000 in
def ActualAmbientBridgeHessianFibreWithRoom {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ H₀≥H, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0, ∃ Cd>0, ∃ Av>0, ∃ Aj>0,
    ∃ Mv>0, ∃ MR≥0, ∃ MC≥(1:ℝ), ∃ Cres>0, ∃ Ccorr>0,
    ∃ Ct>0, ∃ Cinc≥(0:ℝ), ∃ Cbase≥(0:ℝ), ∃ C17>0, ∃ Cmap>0, ∃ Cfibre>0, ∃ C18>0, ∃ Kbridge>0, ∃ Klaunch>0, ∃ Ccell>0, ∃ Csection>0, ∃ η>0, ∃ Cjoint>0, ∃ M₂>0, ∃ K23>0, ∃ Ch>0, ∃ K24>0,
    ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d>0,
    ∃ old : TransitionCompletion U, ∃ m>0, m≤U.δ/512 ∧
    ∃ buf : (w : Wing)→CompletionBuffer U w m, ∃ sat : Wing→ℝ→ℝ,
    let U' := bridgeAdmissionGeometry U cap
    RetainedOriginalDetuningRoom U ∧ U.valid ∧ U'.valid ∧ critical J U' φ ∧
    U'.stageRegion=ball 0 d ∧ U'.graphRegion=ball 0 (d/2) ∧
    U'.driftLo=1/16 ∧ U'.driftHi=3 ∧
    (∀ x, |x|≤3*U.δ → φ x=x^2) ∧
    (∀ w v, |v|≤old.strip+2 → sat w v=v) ∧ η≤U.δ/8 ∧
    ∀ r∈Ioc 0 R, ∃ (Sf : Wing→Plane→ℝ) (f : Selection)
      (refg : Wing→Plane→ℝ→Plane) (g : Wing→State→ℝ→State),
      flowOK U' φ J r f ∧ enhanced U' φ J r B_enh ℓ_enh f ∧
      (∀ w, FlowCollarData J U φ w d r B (Sf w) ∧
        f.m w=(fun x L=>φ x+r^2*Sf w (x,L)) ∧
        TransitionReferenceWing F J φ U w d r B old (Sf w) ∧
        ReferenceTimePaths w (r^2) old.κ H₀ Kref (buf w).χ₁ (Sf w) (refg w) ∧
        AmbientTimeData w (r^2) old.κ H₀ K γ (buf w).χ₁ (Sf w) (sat w) (g w) (refg w) ∧
        (∀ p∈normalStrip (Sf w), (buf w).χ₀ p.1≠0 →
          ∃ y : ℝ→Plane, y 0=chartInput φ (r^2) p.2 p.1 ∧
            (∀ t∈Icc (-(2*H₀)) (2*H₀), ‖y t‖≤3*d/4 ∧
              HasDerivAt y (vector J (r^2) (r^2*p.1.2) (y t)) t) ∧
            ∀ h∈Icc (-(2*H₀)) (2*H₀), dividedEndpoint φ (r^2) p.1 (y (w.sign*h))=g w p h)) ∧
      ∀ θ : F.Param, ∃ V : Wing→Plane→ℝ,
        (∀ w z, continuousNormalOperator w (r^2) old.κ (buf w).χ₁ (Sf w) (V w) z=
          commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
            (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w) z) ∧
        (∀ w : Wing,
          let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
            (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
          let c := completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)
          boundedJointJet 5 MR R3 ∧ boundedJointJet 4 Mv (V w) ∧
          (∀ Y : Plane→ℝ, Differentiable ℝ Y → (∃ A, ∀ z, |Y z|≤A) →
            (∀ z, continuousNormalOperator w (r^2) old.κ (buf w).χ₁ (Sf w) Y z=R3 z) → Y=V w) ∧
          ∀ h∈Icc 0 H₀, ∀ z,
            V w z-normalTransport c (refg w) h (V w) z=
              (∫ t in 0..h, normalTransport c (refg w) t R3 z) ∧
            |V w z-normalTransport c (refg w) h (V w) z-h*R3 z|≤MR*(Kref+MC)*h^2) ∧
        ∀ h∈Ioc 0 H, ∀ w : Wing,
          let RK := originalMap (F.atParam θ) J φ w d (r^2) h
          let time := fun p=>g w p h
          let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
          let P_ref := referenceCommonStep (F.atParam θ) J φ w d (r^2) h (buf w).χ₀ (Sf w) (refg w)
          let c := completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)
          (∀ p : State, |p.2|<old.strip+2 →
            FiniteJetBound 1 (D*h) (fun q=>P q-q) p ∧
            FiniteJetBound 1 (r^2*D*h) (fun q=>(P q).1-q.1) p ∧
            anchoredDifference (buf w).χ₀ (Sf w) (localDifference RK time) p=
              maskedDifference (buf w).χ₀ (localDifference RK time) p) ∧
          (∀ p∈normalStrip (Sf w),
            FiniteJetBound 1 (Cd*h^3) (fun q=>P q-time q) p ∧
            FiniteJetBound 1 (r^2*Cd*h^3) (fun q=>(P q).1-(time q).1) p ∧
            (p.1∈tsupport (buf w).χ₀ →
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*p.1.2)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1) ∧
              FiniteJetBound 1 (Cd*h^3) (fun q=>RK q-time q) p ∧
              FiniteJetBound 1 (r^2*Cd*h^3) (fun q=>(RK q).1-(time q).1) p)) ∧
          (∀ S : Plane→ℝ, ContDiff ℝ 1 S →
            (∀ z, (z,S z)∈normalStrip (Sf w)) →
            (∀ z u, |S z-S u|≤(B+1)*‖z-u‖) →
            ∃ σ : Plane→Plane,
              Function.LeftInverse σ (numericalGraphBase P S) ∧
              Function.RightInverse σ (numericalGraphBase P S) ∧
              (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧
              ∀ z, DifferentiableAt ℝ σ z ∧
                DifferentiableAt ℝ (numericalGraphHeight P S σ) z ∧
                ‖fderiv ℝ (numericalGraphHeight P S σ) z‖≤4*(B+1) ∧
                HasDerivAt (fun s : ℝ=>
                  (P (σ z,S (σ z)+s)).2-
                    numericalGraphHeight P S σ (P (σ z,S (σ z)+s)).1)
                  (numericalFixedTargetMultiplier P S σ z) 0 ∧
                |numericalFixedTargetMultiplier P S σ z|≤1-min old.κ (7*U.δ/8)*h/2) ∧
          (0≤1-min old.κ (7*U.δ/8)*h/2 ∧ 1-min old.κ (7*U.δ/8)*h/2<1) ∧
          NumericalInterpolationSecant P (Sf w) (B+1) (r^2*D*h) (1-min old.κ (7*U.δ/8)*h/2) ∧
          NumericalFirstJetConeInvariance P (Sf w) (r^2) h Av Aj B D ∧
          (∀ p∈normalStrip (Sf w),
            (P p).1.2=p.1.2 ∧
            ‖P p-time p‖≤E*h^2 ∧
            |(P p).2-Sf w (P p).1|≤1-γ*h/4 ∧
            ((buf w).χ₀ p.1=0 → P p=time p) ∧
            (p.1∈(buf w).core → P p=RK p) ∧
            ((buf w).χ₀ p.1≠0 →
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*p.1.2)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1))) ∧
          (∀ (S Y : Plane→ℝ) (E : ℝ),
            (∀ z, (z,S z)∈normalStrip (Sf w)) →
            (∀ z, (z,Y z)∈normalStrip (Sf w)) →
            (∀ z u, |S z-S u|≤(B+1)*‖z-u‖) →
            (∀ z u, |Y z-Y u|≤(B+1)*‖z-u‖) →
            (∀ z, |S z-Y z|≤E) →
            ∃ σ τ : Plane→Plane,
              Function.LeftInverse σ (numericalGraphBase P S) ∧ Function.RightInverse σ (numericalGraphBase P S) ∧
              Function.LeftInverse τ (numericalGraphBase P Y) ∧ Function.RightInverse τ (numericalGraphBase P Y) ∧
              (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧ (∀ z u, ‖τ z-τ u‖≤2*‖z-u‖) ∧
              ∀ z, ‖σ z-τ z‖≤2*(r^2*D*h)*E) ∧
          (∀ z : Plane, P (z,Sf w z)=P_ref z ∧
            |(P (z,Sf w z)).2-Sf w (P (z,Sf w z)).1-r^2*h^2*
              (V w (P (z,Sf w z)).1-normalTransport c (refg w) h (V w) (P (z,Sf w z)).1)|≤Cr*h^4*r^2) ∧
          (∃ σ : Plane→Plane,
            Function.LeftInverse σ (numericalGraphBase P (Sf w)) ∧
            Function.RightInverse σ (numericalGraphBase P (Sf w)) ∧
            ∀ z : Plane,
              let v := (P (σ z,Sf w (σ z))).2
              let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
                (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
              let correction := r^2*h^2*(V w z-normalTransport c (refg w) h (V w) z)
              |v-Sf w z-h^3*r^2*R3 z|≤Cr*h^4*r^2 ∧
              |v-Sf w z-correction|≤Cr*h^4*r^2 ∧
              |(liftHeight φ (r^2) z.1 v).2-(liftHeight φ (r^2) z.1 (Sf w z+correction)).2|≤Cr*h^4*r^4) ∧
          (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
            x∈collarFirstEntry U' w r h ∧
            ∀ v, ((x,L),v)∈normalStrip (Sf w) → P ((x,L),v)=RK ((x,L),v)) ∧
          ∃ (S : Plane →ᵇ ℝ) (σ : Plane→Plane),
            C1ClosedConeFixedGraphData P (Sf w) (r^2) h Av Aj B S σ ∧
            (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
              let p : State := ((x,L),S (x,L))
              RK p=P p ∧ (RK p).2=S (RK p).1 ∧ (RK p).1.2=L ∧
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*L)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1) ∧
              chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1=
                liftHeight φ (r^2) (RK p).1.1 (S (RK p).1) ∧
              |(liftHeight φ (r^2) x (S (x,L))).2-f.m w x L|≤Av*h^2*r^4) ∧
            let Sc := correctedReferenceGraph (Sf w) (V w) (r^2) h
            ContDiff ℝ 1 Sc ∧ (∀ z, (z,Sc z)∈normalStrip (Sf w)) ∧
            (∀ z u, |Sc z-Sc u|≤(B+1)*‖z-u‖) ∧
            (∃ τ : Plane→Plane,
              Function.LeftInverse τ (numericalGraphBase P Sc) ∧
              Function.RightInverse τ (numericalGraphBase P Sc) ∧
              ContDiff ℝ 1 τ ∧ (∀ z u, ‖τ z-τ u‖≤2*‖z-u‖) ∧
              (∀ z,
                ‖τ z-refg w z (-h)‖≤correctedSourceBudget (B+1) D Cd Mv*h^3*r^2 ∧
                |numericalGraphHeight P Sc τ z-Sc z|≤Cres*h^4*r^2) ∧
              let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
                (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
              let res := fun z=>numericalGraphHeight P Sc τ z-Sc z
              let df := correctedTargetCubicDefectResidual (Sf w) (V w) R3 P time (r^2) h τ
              let Ctot := (2*((1+3*B)*Cd)*(B+1)+r^2*MR)*h^3+Ct*h^4*r^2
              ((fun s=>relativeNormalOutput Sc P (s,Sc s))=res ∘ numericalGraphBase P Sc) ∧
              ∀ z,
                FiniteJetBound 1 (Ct*h^4*r^2) (correctedTargetTransportResidual (Sf w) (V w) R3 time (r^2) h τ) z ∧
                FiniteJetBound 1 Ctot res z ∧
                FiniteJetBound 1 (r^2*Ctot)
                  (fun u=>(liftHeight φ (r^2) u.1 (numericalGraphHeight P Sc τ u)).2-
                    (liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
                ‖fderiv ℝ res z‖≤‖fderiv ℝ df z‖+Ct*h^4*r^2 ∧
                ‖fderiv ℝ df z‖≤‖fderiv ℝ res z‖+Ct*h^4*r^2 ∧
                ‖fderiv ℝ (fun s=>relativeNormalOutput Sc P (s,Sc s)) z‖≤
                  (1+r^2*D*h*(B+1))*‖fderiv ℝ res (numericalGraphBase P Sc z)‖ ∧
                let a := Cubic.alpha (oriented (F.atParam θ) w)
                let b := Cubic.beta (oriented (F.atParam θ) w)
                let R := fun u=>P (u,Sc u)-time (u,Sc u)-
                  ((buf w).χ₀ u*(r^2*(w.sign*h)^3)) • affineCubicDivided (r^2) a b (Sf w) u
                FiniteJetBound 1 (r^2*Cinc*h^4) R z ∧
                FiniteJetBound 1 (r^4*Cbase*h^4) (fun u=>(R u).1) z ∧
                FiniteJetBound 1 (C17*h^4*r^2) df z ∧
                FiniteJetBound 1 ((C17+Ct)*h^4*r^2) res z ∧
                FiniteJetBound 1 ((C17+Ct)*h^4*r^4)
                  (fun u=>(liftHeight φ (r^2) u.1 (numericalGraphHeight P Sc τ u)).2-
                    (liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
                ‖numericalGraphBase P Sc (σ z)-z‖≤D*Ccorr*h^4*r^4 ∧
                ‖σ z-τ z‖≤2*D*Ccorr*h^4*r^4) ∧
            (∀ z, |S z-Sc z|≤Ccorr*h^3*r^2 ∧
              |(liftHeight φ (r^2) z.1 (S z)).2-(liftHeight φ (r^2) z.1 (Sc z)).2|≤Ccorr*h^3*r^4) ∧
            (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
              |(liftHeight φ (r^2) x (S (x,L))).2-f.m w x L-h^2*r^4*V w (x,L)|≤Ccorr*h^3*r^4) ∧
            let β := 1-r^2*D*h*(B+1)
            let q := 1-min old.κ (7*U.δ/8)*h/2
            let Err := fun z=>S z-Sc z
            let pre := fun s=>relativeNormalOutput Sc P (s,Sc s)
            0≤q ∧ q<β ∧ min old.κ (7*U.δ/8)*h/4≤β-q ∧
            (∀ z, β*‖fderiv ℝ Err z‖≤q*‖fderiv ℝ Err (σ z)‖+
              ‖fderiv ℝ pre (σ z)‖+(B+1)*correctedFibreDerivativeVariation P S Sc (σ z)) ∧
            (∀ p∈normalOpenStrip (Sf w), ∀ q∈normalOpenStrip (Sf w), p.1=q.1 →
              ‖fderiv ℝ P p-fderiv ℝ P q‖≤Cmap*h*‖p-q‖ ∧
              ‖fderiv ℝ (relativeNormalOutput Sc P) p-fderiv ℝ (relativeNormalOutput Sc P) q‖≤Cfibre*h*‖p-q‖) ∧
            (∀ z, (z,S z)∈normalOpenStrip (Sf w) ∧ (z,Sc z)∈normalOpenStrip (Sf w) ∧
              correctedFibreDerivativeVariation P S Sc z≤Cfibre*h*|S z-Sc z| ∧
              correctedFibreDerivativeVariation P S Sc z≤Cfibre*Ccorr*h^4*r^2) ∧
            (∀ z, FiniteJetBound 1 (C18*h^3*r^2) Err z ∧
              FiniteJetBound 1 (C18*h^3*r^4)
                (fun u=>(liftHeight φ (r^2) u.1 (S u)).2-(liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
              FiniteJetBound 1 (C18*h^3*r^4)
                (fun u=>(liftHeight φ (r^2) u.1 (S u)).2-f.m w u.1 u.2-h^2*r^4*V w u) z) ∧
            SameCompletedBridgeData (ρ:=ρ) (F.atParam θ) φ U' w d r h Kbridge P S σ ∧
            (∀ z∈collar U'.δ w×ˢ Icc U'.Llo U'.Lhi, |axisPartial (1,0) S z|≤Klaunch*r^2) ∧
            SameCompletedSectionData (ρ:=ρ) (F.atParam θ) φ U' w d r h Kbridge Ccell Csection P S σ ∧
            ∃ (a : ℝ→ℝ) (N : ℝ→ℕ),
              SameCompletedWingAdmission (ρ:=ρ) (F.atParam θ) φ U' w d r h η Kbridge Ccell Csection P S σ a N ∧
              (∀ p∈normalOpenStrip (Sf w), ∀ q∈normalOpenStrip (Sf w),
                ‖fderiv ℝ P p-fderiv ℝ P q‖≤Cjoint*h*‖p-q‖) ∧
              (∀ z u, ‖fderiv ℝ S z-fderiv ℝ S u‖≤M₂*‖z-u‖) ∧
              (∀ z u, |S u-S z-fderiv ℝ S z (u-z)|≤M₂*‖u-z‖^2) ∧
              (∀ z u, |r^2*S u-r^2*S z-r^2*fderiv ℝ S z (u-z)|≤r^2*M₂*‖u-z‖^2) ∧
              (∀ p∈normalOpenStrip (Sf w), ContDiffAt ℝ 2 P p ∧ ‖iteratedFDeriv ℝ 2 P p‖≤Cjoint*h) ∧
              (∀ z, outward w*z.1-outward w*(numericalGraphBase P S z).1≥h*r^2/8) ∧
              (∀ z, 2*U.δ+2*m<outward w*z.1 → S z=Sf w z) ∧
              ContDiff ℝ 2 (S:Plane→ℝ) ∧
              (∀ z, ‖iteratedFDeriv ℝ 2 (S:Plane→ℝ) z‖≤M₂ ∧
                ‖iteratedFDeriv ℝ 2 (fun b=>r^2*S b) z‖≤r^2*M₂) ∧
              (∀ L∈Icc U'.Llo U'.Lhi,
                BranchRegular (F.atParam θ) J U' w d (r^2) h L ∧
                (∀ i≤N L+1, ∀ t∈Icc (3*U'.δ/4) (a L),
                  let q := phaseImage (F.atParam θ) J φ w d r h S i
                  ContDiffAt ℝ 2 q (t,L) ∧ Nonempty (TargetChart q (t,L))) ∧
                ∀ i≤N L,
                  let q := phaseImage (F.atParam θ) J φ w d r h S
                  ∀ (j : TargetChart (q i) (3*U'.δ/4,L)) (k : TargetChart (q (i+1)) (a L,L)),
                    TargetSeam j k) ∧
              min old.κ (7*U.δ/8)*h/4≤β^2-q ∧
              (∀ z, FiniteJetBound 3 (B+Mv) Sc z) ∧
              ContDiff ℝ 3 Sc ∧
              (∀ z, correctedHessianFibreVariation P S Sc z≤
                (1+(B+1))*‖iteratedFDeriv ℝ 2 P (z,S z)-iteratedFDeriv ℝ 2 P (z,Sc z)‖+
                correctedHessianProjectionBudget (B+Mv) D Cjoint Cjoint*Ccorr*h^4*r^2) ∧

              (∀ p∈normalOpenStrip (Sf w), ∀ t∈normalOpenStrip (Sf w), p.1=t.1 →
                ‖iteratedFDeriv ℝ 2 P p-iteratedFDeriv ℝ 2 P t‖≤Ch*h*‖p-t‖) ∧
              (∀ z, ‖iteratedFDeriv ℝ 2 P (z,S z)-iteratedFDeriv ℝ 2 P (z,Sc z)‖≤Ch*Ccorr*h^4*r^2 ∧
                correctedHessianFibreVariation P S Sc z≤
                  ((1+(B+1))*Ch+correctedHessianProjectionBudget (B+Mv) D Cjoint Cjoint)*Ccorr*h^4*r^2) ∧
              (∃ τ : Plane→Plane,
                Function.LeftInverse τ (numericalGraphBase P Sc) ∧
                Function.RightInverse τ (numericalGraphBase P Sc) ∧
                ContDiff ℝ 2 τ ∧
                let Fc := numericalGraphBase P Sc
                let res := fun z=>numericalGraphHeight P Sc τ z-Sc z
                ContDiff ℝ 2 res ∧
                (∀ z, FiniteJetBound 1 ((C17+Ct)*h^4*r^2) res z) ∧
                (∀ z, ‖iteratedFDeriv ℝ 2 pre z‖≤
                  (1+r^2*D*h*(B+1))^2*‖iteratedFDeriv ℝ 2 res (Fc z)‖+
                    (C17+Ct)*(Cjoint*(B+1)^2+r^2*D*(B+Mv))*h^5*r^2) ∧
                (∀ y, β^2*‖iteratedFDeriv ℝ 2 Err y‖≤q*‖iteratedFDeriv ℝ 2 Err (σ y)‖+
                  (1+r^2*D*h*(B+1))^2*‖iteratedFDeriv ℝ 2 res (Fc (σ y))‖+
                  (B+1)^2*(1+(B+1))*
                    ‖iteratedFDeriv ℝ 2 P (σ y,S (σ y))-iteratedFDeriv ℝ 2 P (σ y,Sc (σ y))‖+
                  K23*h^4*r^2) ∧
                ∀ y, β^2*‖iteratedFDeriv ℝ 2 Err y‖≤q*‖iteratedFDeriv ℝ 2 Err (σ y)‖+
                  (1+r^2*D*h*(B+1))^2*‖iteratedFDeriv ℝ 2 res (Fc (σ y))‖+
                  K24*h^4*r^2) ∧
              let center := sameGluedGraph (ρ:=ρ) (F.atParam θ) φ U' w d r h S a N 0
              ContDiffOn ℝ 2 center (Icc U'.Llo U'.Lhi) ∧
              ∀ L∈Icc U'.Llo U'.Lhi,
                ∃ t∈Icc (3*U'.δ/4) (a L),
                  (arcPoint (F.atParam θ) J φ w d r h L S (N L+1) t).1=0 ∧
                  ∃ g : TargetChart (phaseImage (F.atParam θ) J φ w d r h S (N L+1)) (t,L),
                    center=ᶠ[𝓝[Icc U'.Llo U'.Lhi] L] fun l=>g.height (0,l)



set_option maxHeartbeats 15000000 in
/-- R24: uniform O(h) full Hessian variation along the retained
ambient fibre, and hence O(h⁴ ν) of the actual graph Hessian
fibre forcing. This is the R23 same-selection recurrence with
only the corrected residual Hessian still unbounded. -/
theorem theorem_a_ii_ambient_bridge_hessian_fibre_with_room {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientBridgeHessianFibreWithRoom (ρ:=ρ) F := by
  classical
  unfold ActualAmbientBridgeHessianFibreWithRoom
  have parent := theorem_a_ii_ambient_bridge_hessian_center_with_room hΩ F
  unfold ActualAmbientBridgeHessianCenterWithRoom at parent
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,Cmap,Cmapp,Cfibre,CfibreP,C18,C18p,
    Kbridge,Kbridgep,Klaunch,Klaunchp,Ccell,Ccellp,Csection,Csectionp,η,ηp,Cjoint,CjointP,M₂,M₂p,K23,K23p,
    U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,ηδ,select⟩ := parent
  let U' := bridgeAdmissionGeometry U cap
  let L := B+1
  have L1 : 1≤L := by unfold L; linarith
  have L0 := zero_le_one.trans L1
  have δp := valid.1
  have A0 := zero_le_one.trans old.strip_one
  have coeff (w : Wing) := uniform_completed_normal_coefficients valid old (buf w) Bp.le
  choose ηw ηwp Mb Mb1 Mc Mc1 cb using coeff
  let η₀ := min (ηw .attracting) (ηw .repelling)
  have η₀p : 0<η₀ := lt_min (ηwp _) (ηwp _)
  have ηle (w : Wing) : η₀≤ηw w := by cases w <;> first | exact min_le_left .. | exact min_le_right ..
  have aux (w : Wing) := uniform_ambient_rate_third_jet (buf w) Bp.le (Mb1 w) (Mc1 w) A0
  choose Ka Ka1 auxj using aux
  let Kaux := max (Ka .attracting) (Ka .repelling)
  have Kaux1 : 1≤Kaux := (Ka1 _).trans (le_max_left ..)
  have Kaux0 := zero_le_one.trans Kaux1
  have Kale (w : Wing) : Ka w≤Kaux := by cases w <;> first | exact le_max_left .. | exact le_max_right ..
  have cut (w : Wing) : ∃ Q≥1, boundedJointJet 2 Q (buf w).χ₀ := by
    have c : IsCompact (defectClosedBase U m) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨Q,Q1,j⟩ := masked_joint_jet (f:=fun _=>1) (n:=2) c (defect_closed_support (buf w))
      (by simpa using (buf w).smooth₀)
    exact ⟨Q,Q1,by simpa using j⟩
  choose Qw Qw1 cutJ using cut
  let Q := max (Qw .attracting) (Qw .repelling)
  have Q1 : 1≤Q := (Qw1 _).trans (le_max_left ..)
  have Q0 := zero_le_one.trans Q1
  have Qle (w : Wing) : Qw w≤Q := by cases w <;> first | exact le_max_left .. | exact le_max_right ..
  let W := |U.Llo|+|U.Lhi|+2
  have W0 : 0≤W := by positivity
  let Pbase := 1+9*U.δ/4+W+(old.strip+2)
  let P₀ := Pbase+1
  have P₀1 : 1≤P₀ := by dsimp [P₀,Pbase]; linarith only [δp,W0,A0]
  have Lbound (l : ℝ) (hl : l∈Ioo (U.Llo-2) (U.Lhi+2)) : |l|≤W :=
    abs_le.mpr ⟨by dsimp [W]; linarith only [hl.1,neg_abs_le U.Llo,abs_nonneg U.Lhi],
      by dsimp [W]; linarith only [hl.2,le_abs_self U.Lhi,abs_nonneg U.Llo]⟩
  have sampleBound (p : State) (mem : p∈ambientSample U old.strip) : ‖p‖<P₀ := by
    have b : ‖p‖≤Pbase := by
      obtain ⟨x,l,v⟩ := mem
      rw [norm_prod_le_iff,norm_prod_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
      exact ⟨⟨x.le.trans (by dsimp [Pbase]; linarith only [W0,A0]),
        (Lbound _ l).trans (by dsimp [Pbase]; linarith only [δp,A0])⟩,
        v.le.trans (by dsimp [Pbase]; linarith only [δp,W0])⟩
    exact b.trans_lt (by dsimp [P₀]; linarith)

  obtain ⟨Hrk,Hrkp,Crk,Crkp,Csrk,Csrkp,rkJets⟩ := uniform_family_scaled_divided_increment_third_jet F P₀1
  let Ctime := 240*Kaux+2*K
  have Ctimep : 0<Ctime := by unfold Ctime; positivity
  let Ch := Ctime+4*Q*(Crk+Ctime)
  have Chp : 0<Ch := by unfold Ch; positivity
  let K24 := K23+L^2*(1+L)*Ch*Ccorr
  have K24p : 0<K24 := by unfold K24; positivity
  let R' := min R (min 1 η₀)
  have R'p : 0<R' := lt_min Rp (lt_min zero_lt_one η₀p)
  let H' := min H (min Hrk (min (1/(12*Kaux)) (1/(2*K))))
  have H'p : 0<H' := lt_min Hp (lt_min Hrkp (lt_min (by positivity) (by positivity)))
  have rfaces : R'≤R ∧ R'≤1 ∧ R'≤η₀ := by
    have e : R'≤R' := le_rfl
    simpa only [R',le_min_iff] using e
  have hfaces : H'≤H ∧ H'≤Hrk ∧ H'≤1/(12*Kaux) ∧ H'≤1/(2*K) := by
    have e : H'≤H' := le_rfl
    simpa only [H',le_min_iff] using e
  refine ⟨R',R'p,H',H'p,H₀,hfaces.1.trans H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,Cmap,Cmapp,Cfibre,CfibreP,C18,C18p,
    Kbridge,Kbridgep,Klaunch,Klaunchp,Ccell,Ccellp,Csection,Csectionp,η,ηp,Cjoint,CjointP,M₂,M₂p,K23,K23p,Ch,Chp,K24,K24p,
    U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,ηδ,?_⟩
  intro r hr
  have rp := hr.1
  have r1 := hr.2.trans rfaces.2.1
  have νp : 0<r^2 := by positivity
  have ν1 : r^2≤1 := pow_le_one₀ rp.le r1
  have νr : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have hn (w : Wing) : r^2∈Icc 0 (ηw w) := ⟨νp.le,νr.trans (hr.2.trans (rfaces.2.2.trans (ηle w)))⟩
  obtain ⟨Sf,f,refg,g,hflow,henh,refs,selected⟩ := select r ⟨rp,hr.2.trans rfaces.1⟩
  have ref (w : Wing) := (refs w).2.2.1
  have flow (w : Wing) := (refs w).2.2.2.2.1
  have tangent (w : Wing) (z : Plane) (nz : (buf w).χ₁ z≠0) :=
    canonical_reference_buffer_tangent valid rp curve (ref w) ((old.cut w).plateau z ((buf w).support₁ z nz).1)
  have cs (w : Wing) := (cb w).2.2 (r^2) (hn w) (Sf w) (ref w).joint
  have auxJet (w : Wing) (p : State) (ps : |p.2|≤old.strip+2) :
      FiniteJetBound 3 Kaux (ambientCompletedRate w (r^2) old.κ (buf w).χ₁ (Sf w) id) p :=
    (auxj w (ν:=r^2) (κ:=old.κ) (Sf:=Sf w) ⟨νp.le,ν1⟩ (ref w).joint (cs w).1 (cs w).2.1 p ps).mono le_rfl (Kale w)
  refine ⟨Sf,f,refg,g,hflow,henh,refs,?_⟩
  intro θ
  obtain ⟨V,Vlaw,Vbounded,maps⟩ := selected θ
  refine ⟨V,Vlaw,Vbounded,?_⟩
  intro h hh w
  let T := F.atParam θ
  let RK := originalMap T (canonicalDatum ρ) φ w d (r^2) h
  let time := fun p=>g w p h
  let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
  let Sc := correctedReferenceGraph (Sf w) (V w) (r^2) h
  have hp := hh.1
  have hH : h∈Ioc 0 H := ⟨hp,hh.2.trans hfaces.1⟩
  have hH₀ : h∈Icc 0 H₀ := ⟨hp.le,hH.2.trans H₀H⟩
  have small : 12*h*Kaux≤1 := by
    have e := (le_div_iff₀ (show 0<12*Kaux by positivity)).mp (hh.2.trans hfaces.2.2.1)
    nlinarith only [e]
  have move : h*K≤1/2 := by
    have e := (le_div_iff₀ (show 0<2*K by positivity)).mp (hh.2.trans hfaces.2.2.2)
    linarith only [e]
  obtain ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,Sentry,scr,scs,scl,cand,fixval,corrEntry,
    q0,qgap,gap,recur,fibreMap,fibre,sharp,bridgeData,sharpLaunch,sectionData,a,N,admission,md,dl,rem,remPhys,pjet,drift,tail,s2,sj2,phase,
    gap₂,sc3,scReg3,fibre2,⟨τ,τleft,τright,τreg,resReg,resJet,pre2,recur2⟩,centerReg,centerGerm⟩ := maps h hH w
  have refReg : ContDiff ℝ 1 (Sf w) := (ref w).joint.1.of_le (by decide)
  have rj (p : State) (pb : ‖p‖<P₀) : FiniteJetBound 3 (Crk*h)
      (fun q=>scaledDividedMap (oriented T w) (r^2) (w.sign*h) q-q) p :=
    (rkJets θ w (r^2) h ⟨νp.le,ν1⟩ ⟨hp,hh.2.trans hfaces.2.1⟩ p pb).1
  have td := ambient_actual_time_hessian_variation hp hH₀.2 (zero_le_one.trans K1) Kaux1 small move
    (ref w).joint (buf w).smooth₁ (ref w).strip (tangent w) (auxJet w) (flow w)
  have td' (p : State) (ps : p∈normalOpenStrip (Sf w)) (q : State) (qs : q∈normalOpenStrip (Sf w)) :
      ‖fderiv ℝ time p-fderiv ℝ time q‖≤Ctime*h*‖p-q‖ ∧
      ‖iteratedFDeriv ℝ 2 time p-iteratedFDeriv ℝ 2 time q‖≤Ctime*h*‖p-q‖ := by
    have t := td.2 p ps q qs
    have c1 : 8*Kaux≤Ctime := by unfold Ctime; linarith only [Kaux1,K1]
    have c2 : 240*Kaux≤Ctime := by unfold Ctime; linarith only [K1]
    refine ⟨t.1.trans ?_,t.2.trans ?_⟩
    · calc _=(8*Kaux)*h*‖p-q‖ := by ring
        _≤_ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c1 hp.le) (norm_nonneg _)
    · calc _=(240*Kaux)*h*‖p-q‖ := by ring
        _≤_ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c2 hp.le) (norm_nonneg _)
  have timeK : 2*K≤Ctime := by unfold Ctime; linarith only [Kaux1]
  have mh := actual_completed_map_hessian_fibre_lip (T:=oriented T w) (RK:=RK) (buf w) valid ms hp.le Crkp.le Ctimep.le
    (zero_le_one.trans K1) Q0 timeK refReg (ref w).strip sampleBound
    (jet_mono' (cutJ w) le_rfl (Qle w)) td.1
    (fun p=>(ambient_time_increment_jets (flow w) νp.le (zero_le_one.trans K1) hH₀ (Hp.trans_le H₀H) p).1)
    td' rj (fun p hv=>(mapjets p hv).2.2) (fun p ps nz=>((margins p ps).2.2.2.2.2 nz).1)
  have hb (z : Plane) : ‖iteratedFDeriv ℝ 2 P (z,S z)-iteratedFDeriv ℝ 2 P (z,Sc z)‖≤Ch*Ccorr*h^4*r^2 := by
    have e := mh (z,S z) (fibre z).1 (z,Sc z) (fibre z).2.1 rfl
    change ‖iteratedFDeriv ℝ 2 P (z,S z)-iteratedFDeriv ℝ 2 P (z,Sc z)‖≤Ch*h*max ‖z-z‖ |S z-Sc z| at e
    rw [sub_self,norm_zero,max_eq_right (abs_nonneg _)] at e
    exact e.trans ((mul_le_mul_of_nonneg_left (fixval z).1 (show 0≤Ch*h by positivity)).trans_eq (by ring))
  have hf (z : Plane) : correctedHessianFibreVariation P S Sc z≤
      ((1+L)*Ch+correctedHessianProjectionBudget (B+Mv) D Cjoint Cjoint)*Ccorr*h^4*r^2 := by
    exact (fibre2 z).trans ((add_le_add (mul_le_mul_of_nonneg_left (hb z) (by positivity : 0≤1+L)) le_rfl).trans_eq (by ring))
  let β := 1-r^2*D*h*L
  let q := 1-min old.κ (7*U.δ/8)*h/2
  let Fc := numericalGraphBase P Sc
  let res := fun z=>numericalGraphHeight P Sc τ z-Sc z
  let Err := fun z=>S z-Sc z
  have sharpRecur (y : Plane) : β^2*‖iteratedFDeriv ℝ 2 Err y‖≤q*‖iteratedFDeriv ℝ 2 Err (σ y)‖+
      (1+r^2*D*h*L)^2*‖iteratedFDeriv ℝ 2 res (Fc (σ y))‖+K24*h^4*r^2 := by
    exact (recur2 y).trans ((add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hb (σ y)) (by positivity : 0≤L^2*(1+L)))) le_rfl).trans_eq (by unfold K24; ring))
  exact ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,Sentry,scr,scs,scl,cand,fixval,corrEntry,
    q0,qgap,gap,recur,fibreMap,fibre,sharp,bridgeData,sharpLaunch,sectionData,a,N,admission,md,dl,rem,remPhys,pjet,drift,tail,s2,sj2,phase,
    gap₂,sc3,scReg3,fibre2,mh,fun z=>⟨hb z,hf z⟩,⟨τ,τleft,τright,τreg,resReg,resJet,pre2,recur2,sharpRecur⟩,centerReg,centerGerm⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

/-! Retained construction: MatchedCommonActualBridgeCorrectedHessian. -/
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction MeasureTheory
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback
open scoped Topology ContDiff BigOperators NNReal
noncomputable section
set_option maxRecDepth 5000

set_option maxHeartbeats 4000000 in
def ActualAmbientBridgeCorrectedHessianWithRoom {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ H₀≥H, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0, ∃ Cd>0, ∃ Av>0, ∃ Aj>0,
    ∃ Mv>0, ∃ MR≥0, ∃ MC≥(1:ℝ), ∃ Cres>0, ∃ Ccorr>0,
    ∃ Ct>0, ∃ Cinc≥(0:ℝ), ∃ Cbase≥(0:ℝ), ∃ C17>0, ∃ Cmap>0, ∃ Cfibre>0, ∃ C18>0, ∃ Kbridge>0, ∃ Klaunch>0, ∃ Ccell>0, ∃ Csection>0, ∃ η>0, ∃ Cjoint>0, ∃ M₂>0, ∃ K23>0, ∃ Ch>0, ∃ K24>0,
    ∃ Jr25≥0, ∃ Cr25≥0, ∃ Jt25≥0, ∃ Cf25≥0, ∃ Ic25≥0, ∃ Ib25≥0, ∃ Cs25≥0, ∃ Cz25≥0,
    ∃ Cp25≥0, ∃ Ct25≥0, ∃ Ch25>0,
    ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d>0,
    ∃ old : TransitionCompletion U, ∃ m>0, m≤U.δ/512 ∧
    ∃ buf : (w : Wing)→CompletionBuffer U w m, ∃ sat : Wing→ℝ→ℝ,
    let U' := bridgeAdmissionGeometry U cap
    RetainedOriginalDetuningRoom U ∧ U.valid ∧ U'.valid ∧ critical J U' φ ∧
    U'.stageRegion=ball 0 d ∧ U'.graphRegion=ball 0 (d/2) ∧
    U'.driftLo=1/16 ∧ U'.driftHi=3 ∧
    (∀ x, |x|≤3*U.δ → φ x=x^2) ∧
    (∀ w v, |v|≤old.strip+2 → sat w v=v) ∧ η≤U.δ/8 ∧
    ∀ r∈Ioc 0 R, ∃ (Sf : Wing→Plane→ℝ) (f : Selection)
      (refg : Wing→Plane→ℝ→Plane) (g : Wing→State→ℝ→State),
      flowOK U' φ J r f ∧ enhanced U' φ J r B_enh ℓ_enh f ∧
      (∀ w, FlowCollarData J U φ w d r B (Sf w) ∧
        f.m w=(fun x L=>φ x+r^2*Sf w (x,L)) ∧
        TransitionReferenceWing F J φ U w d r B old (Sf w) ∧
        ReferenceTimePaths w (r^2) old.κ H₀ Kref (buf w).χ₁ (Sf w) (refg w) ∧
        AmbientTimeData w (r^2) old.κ H₀ K γ (buf w).χ₁ (Sf w) (sat w) (g w) (refg w) ∧
        (∀ p∈normalStrip (Sf w), (buf w).χ₀ p.1≠0 →
          ∃ y : ℝ→Plane, y 0=chartInput φ (r^2) p.2 p.1 ∧
            (∀ t∈Icc (-(2*H₀)) (2*H₀), ‖y t‖≤3*d/4 ∧
              HasDerivAt y (vector J (r^2) (r^2*p.1.2) (y t)) t) ∧
            ∀ h∈Icc (-(2*H₀)) (2*H₀), dividedEndpoint φ (r^2) p.1 (y (w.sign*h))=g w p h)) ∧
      ∀ θ : F.Param, ∃ V : Wing→Plane→ℝ,
        (∀ w z, continuousNormalOperator w (r^2) old.κ (buf w).χ₁ (Sf w) (V w) z=
          commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
            (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w) z) ∧
        (∀ w : Wing,
          let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
            (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
          let c := completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)
          boundedJointJet 5 MR R3 ∧ boundedJointJet 4 Mv (V w) ∧
          (∀ Y : Plane→ℝ, Differentiable ℝ Y → (∃ A, ∀ z, |Y z|≤A) →
            (∀ z, continuousNormalOperator w (r^2) old.κ (buf w).χ₁ (Sf w) Y z=R3 z) → Y=V w) ∧
          ∀ h∈Icc 0 H₀, ∀ z,
            V w z-normalTransport c (refg w) h (V w) z=
              (∫ t in 0..h, normalTransport c (refg w) t R3 z) ∧
            |V w z-normalTransport c (refg w) h (V w) z-h*R3 z|≤MR*(Kref+MC)*h^2) ∧
        ∀ h∈Ioc 0 H, ∀ w : Wing,
          let RK := originalMap (F.atParam θ) J φ w d (r^2) h
          let time := fun p=>g w p h
          let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
          let P_ref := referenceCommonStep (F.atParam θ) J φ w d (r^2) h (buf w).χ₀ (Sf w) (refg w)
          let c := completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)
          (∀ p : State, |p.2|<old.strip+2 →
            FiniteJetBound 1 (D*h) (fun q=>P q-q) p ∧
            FiniteJetBound 1 (r^2*D*h) (fun q=>(P q).1-q.1) p ∧
            anchoredDifference (buf w).χ₀ (Sf w) (localDifference RK time) p=
              maskedDifference (buf w).χ₀ (localDifference RK time) p) ∧
          (∀ p∈normalStrip (Sf w),
            FiniteJetBound 1 (Cd*h^3) (fun q=>P q-time q) p ∧
            FiniteJetBound 1 (r^2*Cd*h^3) (fun q=>(P q).1-(time q).1) p ∧
            (p.1∈tsupport (buf w).χ₀ →
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*p.1.2)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1) ∧
              FiniteJetBound 1 (Cd*h^3) (fun q=>RK q-time q) p ∧
              FiniteJetBound 1 (r^2*Cd*h^3) (fun q=>(RK q).1-(time q).1) p)) ∧
          (∀ S : Plane→ℝ, ContDiff ℝ 1 S →
            (∀ z, (z,S z)∈normalStrip (Sf w)) →
            (∀ z u, |S z-S u|≤(B+1)*‖z-u‖) →
            ∃ σ : Plane→Plane,
              Function.LeftInverse σ (numericalGraphBase P S) ∧
              Function.RightInverse σ (numericalGraphBase P S) ∧
              (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧
              ∀ z, DifferentiableAt ℝ σ z ∧
                DifferentiableAt ℝ (numericalGraphHeight P S σ) z ∧
                ‖fderiv ℝ (numericalGraphHeight P S σ) z‖≤4*(B+1) ∧
                HasDerivAt (fun s : ℝ=>
                  (P (σ z,S (σ z)+s)).2-
                    numericalGraphHeight P S σ (P (σ z,S (σ z)+s)).1)
                  (numericalFixedTargetMultiplier P S σ z) 0 ∧
                |numericalFixedTargetMultiplier P S σ z|≤1-min old.κ (7*U.δ/8)*h/2) ∧
          (0≤1-min old.κ (7*U.δ/8)*h/2 ∧ 1-min old.κ (7*U.δ/8)*h/2<1) ∧
          NumericalInterpolationSecant P (Sf w) (B+1) (r^2*D*h) (1-min old.κ (7*U.δ/8)*h/2) ∧
          NumericalFirstJetConeInvariance P (Sf w) (r^2) h Av Aj B D ∧
          (∀ p∈normalStrip (Sf w),
            (P p).1.2=p.1.2 ∧
            ‖P p-time p‖≤E*h^2 ∧
            |(P p).2-Sf w (P p).1|≤1-γ*h/4 ∧
            ((buf w).χ₀ p.1=0 → P p=time p) ∧
            (p.1∈(buf w).core → P p=RK p) ∧
            ((buf w).χ₀ p.1≠0 →
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*p.1.2)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1))) ∧
          (∀ (S Y : Plane→ℝ) (E : ℝ),
            (∀ z, (z,S z)∈normalStrip (Sf w)) →
            (∀ z, (z,Y z)∈normalStrip (Sf w)) →
            (∀ z u, |S z-S u|≤(B+1)*‖z-u‖) →
            (∀ z u, |Y z-Y u|≤(B+1)*‖z-u‖) →
            (∀ z, |S z-Y z|≤E) →
            ∃ σ τ : Plane→Plane,
              Function.LeftInverse σ (numericalGraphBase P S) ∧ Function.RightInverse σ (numericalGraphBase P S) ∧
              Function.LeftInverse τ (numericalGraphBase P Y) ∧ Function.RightInverse τ (numericalGraphBase P Y) ∧
              (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧ (∀ z u, ‖τ z-τ u‖≤2*‖z-u‖) ∧
              ∀ z, ‖σ z-τ z‖≤2*(r^2*D*h)*E) ∧
          (∀ z : Plane, P (z,Sf w z)=P_ref z ∧
            |(P (z,Sf w z)).2-Sf w (P (z,Sf w z)).1-r^2*h^2*
              (V w (P (z,Sf w z)).1-normalTransport c (refg w) h (V w) (P (z,Sf w z)).1)|≤Cr*h^4*r^2) ∧
          (∃ σ : Plane→Plane,
            Function.LeftInverse σ (numericalGraphBase P (Sf w)) ∧
            Function.RightInverse σ (numericalGraphBase P (Sf w)) ∧
            ∀ z : Plane,
              let v := (P (σ z,Sf w (σ z))).2
              let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
                (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
              let correction := r^2*h^2*(V w z-normalTransport c (refg w) h (V w) z)
              |v-Sf w z-h^3*r^2*R3 z|≤Cr*h^4*r^2 ∧
              |v-Sf w z-correction|≤Cr*h^4*r^2 ∧
              |(liftHeight φ (r^2) z.1 v).2-(liftHeight φ (r^2) z.1 (Sf w z+correction)).2|≤Cr*h^4*r^4) ∧
          (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
            x∈collarFirstEntry U' w r h ∧
            ∀ v, ((x,L),v)∈normalStrip (Sf w) → P ((x,L),v)=RK ((x,L),v)) ∧
          ∃ (S : Plane →ᵇ ℝ) (σ : Plane→Plane),
            C1ClosedConeFixedGraphData P (Sf w) (r^2) h Av Aj B S σ ∧
            (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
              let p : State := ((x,L),S (x,L))
              RK p=P p ∧ (RK p).2=S (RK p).1 ∧ (RK p).1.2=L ∧
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*L)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1) ∧
              chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1=
                liftHeight φ (r^2) (RK p).1.1 (S (RK p).1) ∧
              |(liftHeight φ (r^2) x (S (x,L))).2-f.m w x L|≤Av*h^2*r^4) ∧
            let Sc := correctedReferenceGraph (Sf w) (V w) (r^2) h
            ContDiff ℝ 1 Sc ∧ (∀ z, (z,Sc z)∈normalStrip (Sf w)) ∧
            (∀ z u, |Sc z-Sc u|≤(B+1)*‖z-u‖) ∧
            (∃ τ : Plane→Plane,
              Function.LeftInverse τ (numericalGraphBase P Sc) ∧
              Function.RightInverse τ (numericalGraphBase P Sc) ∧
              ContDiff ℝ 1 τ ∧ (∀ z u, ‖τ z-τ u‖≤2*‖z-u‖) ∧
              (∀ z,
                ‖τ z-refg w z (-h)‖≤correctedSourceBudget (B+1) D Cd Mv*h^3*r^2 ∧
                |numericalGraphHeight P Sc τ z-Sc z|≤Cres*h^4*r^2) ∧
              let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
                (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
              let res := fun z=>numericalGraphHeight P Sc τ z-Sc z
              let df := correctedTargetCubicDefectResidual (Sf w) (V w) R3 P time (r^2) h τ
              let Ctot := (2*((1+3*B)*Cd)*(B+1)+r^2*MR)*h^3+Ct*h^4*r^2
              ((fun s=>relativeNormalOutput Sc P (s,Sc s))=res ∘ numericalGraphBase P Sc) ∧
              ∀ z,
                FiniteJetBound 1 (Ct*h^4*r^2) (correctedTargetTransportResidual (Sf w) (V w) R3 time (r^2) h τ) z ∧
                FiniteJetBound 1 Ctot res z ∧
                FiniteJetBound 1 (r^2*Ctot)
                  (fun u=>(liftHeight φ (r^2) u.1 (numericalGraphHeight P Sc τ u)).2-
                    (liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
                ‖fderiv ℝ res z‖≤‖fderiv ℝ df z‖+Ct*h^4*r^2 ∧
                ‖fderiv ℝ df z‖≤‖fderiv ℝ res z‖+Ct*h^4*r^2 ∧
                ‖fderiv ℝ (fun s=>relativeNormalOutput Sc P (s,Sc s)) z‖≤
                  (1+r^2*D*h*(B+1))*‖fderiv ℝ res (numericalGraphBase P Sc z)‖ ∧
                let a := Cubic.alpha (oriented (F.atParam θ) w)
                let b := Cubic.beta (oriented (F.atParam θ) w)
                let R := fun u=>P (u,Sc u)-time (u,Sc u)-
                  ((buf w).χ₀ u*(r^2*(w.sign*h)^3)) • affineCubicDivided (r^2) a b (Sf w) u
                FiniteJetBound 1 (r^2*Cinc*h^4) R z ∧
                FiniteJetBound 1 (r^4*Cbase*h^4) (fun u=>(R u).1) z ∧
                FiniteJetBound 1 (C17*h^4*r^2) df z ∧
                FiniteJetBound 1 ((C17+Ct)*h^4*r^2) res z ∧
                FiniteJetBound 1 ((C17+Ct)*h^4*r^4)
                  (fun u=>(liftHeight φ (r^2) u.1 (numericalGraphHeight P Sc τ u)).2-
                    (liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
                ‖numericalGraphBase P Sc (σ z)-z‖≤D*Ccorr*h^4*r^4 ∧
                ‖σ z-τ z‖≤2*D*Ccorr*h^4*r^4) ∧
            (∀ z, |S z-Sc z|≤Ccorr*h^3*r^2 ∧
              |(liftHeight φ (r^2) z.1 (S z)).2-(liftHeight φ (r^2) z.1 (Sc z)).2|≤Ccorr*h^3*r^4) ∧
            (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
              |(liftHeight φ (r^2) x (S (x,L))).2-f.m w x L-h^2*r^4*V w (x,L)|≤Ccorr*h^3*r^4) ∧
            let β := 1-r^2*D*h*(B+1)
            let q := 1-min old.κ (7*U.δ/8)*h/2
            let Err := fun z=>S z-Sc z
            let pre := fun s=>relativeNormalOutput Sc P (s,Sc s)
            0≤q ∧ q<β ∧ min old.κ (7*U.δ/8)*h/4≤β-q ∧
            (∀ z, β*‖fderiv ℝ Err z‖≤q*‖fderiv ℝ Err (σ z)‖+
              ‖fderiv ℝ pre (σ z)‖+(B+1)*correctedFibreDerivativeVariation P S Sc (σ z)) ∧
            (∀ p∈normalOpenStrip (Sf w), ∀ q∈normalOpenStrip (Sf w), p.1=q.1 →
              ‖fderiv ℝ P p-fderiv ℝ P q‖≤Cmap*h*‖p-q‖ ∧
              ‖fderiv ℝ (relativeNormalOutput Sc P) p-fderiv ℝ (relativeNormalOutput Sc P) q‖≤Cfibre*h*‖p-q‖) ∧
            (∀ z, (z,S z)∈normalOpenStrip (Sf w) ∧ (z,Sc z)∈normalOpenStrip (Sf w) ∧
              correctedFibreDerivativeVariation P S Sc z≤Cfibre*h*|S z-Sc z| ∧
              correctedFibreDerivativeVariation P S Sc z≤Cfibre*Ccorr*h^4*r^2) ∧
            (∀ z, FiniteJetBound 1 (C18*h^3*r^2) Err z ∧
              FiniteJetBound 1 (C18*h^3*r^4)
                (fun u=>(liftHeight φ (r^2) u.1 (S u)).2-(liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
              FiniteJetBound 1 (C18*h^3*r^4)
                (fun u=>(liftHeight φ (r^2) u.1 (S u)).2-f.m w u.1 u.2-h^2*r^4*V w u) z) ∧
            SameCompletedBridgeData (ρ:=ρ) (F.atParam θ) φ U' w d r h Kbridge P S σ ∧
            (∀ z∈collar U'.δ w×ˢ Icc U'.Llo U'.Lhi, |axisPartial (1,0) S z|≤Klaunch*r^2) ∧
            SameCompletedSectionData (ρ:=ρ) (F.atParam θ) φ U' w d r h Kbridge Ccell Csection P S σ ∧
            ∃ (a : ℝ→ℝ) (N : ℝ→ℕ),
              SameCompletedWingAdmission (ρ:=ρ) (F.atParam θ) φ U' w d r h η Kbridge Ccell Csection P S σ a N ∧
              (∀ p∈normalOpenStrip (Sf w), ∀ q∈normalOpenStrip (Sf w),
                ‖fderiv ℝ P p-fderiv ℝ P q‖≤Cjoint*h*‖p-q‖) ∧
              (∀ z u, ‖fderiv ℝ S z-fderiv ℝ S u‖≤M₂*‖z-u‖) ∧
              (∀ z u, |S u-S z-fderiv ℝ S z (u-z)|≤M₂*‖u-z‖^2) ∧
              (∀ z u, |r^2*S u-r^2*S z-r^2*fderiv ℝ S z (u-z)|≤r^2*M₂*‖u-z‖^2) ∧
              (∀ p∈normalOpenStrip (Sf w), ContDiffAt ℝ 2 P p ∧ ‖iteratedFDeriv ℝ 2 P p‖≤Cjoint*h) ∧
              (∀ z, outward w*z.1-outward w*(numericalGraphBase P S z).1≥h*r^2/8) ∧
              (∀ z, 2*U.δ+2*m<outward w*z.1 → S z=Sf w z) ∧
              ContDiff ℝ 2 (S:Plane→ℝ) ∧
              (∀ z, ‖iteratedFDeriv ℝ 2 (S:Plane→ℝ) z‖≤M₂ ∧
                ‖iteratedFDeriv ℝ 2 (fun b=>r^2*S b) z‖≤r^2*M₂) ∧
              (∀ L∈Icc U'.Llo U'.Lhi,
                BranchRegular (F.atParam θ) J U' w d (r^2) h L ∧
                (∀ i≤N L+1, ∀ t∈Icc (3*U'.δ/4) (a L),
                  let q := phaseImage (F.atParam θ) J φ w d r h S i
                  ContDiffAt ℝ 2 q (t,L) ∧ Nonempty (TargetChart q (t,L))) ∧
                ∀ i≤N L,
                  let q := phaseImage (F.atParam θ) J φ w d r h S
                  ∀ (j : TargetChart (q i) (3*U'.δ/4,L)) (k : TargetChart (q (i+1)) (a L,L)),
                    TargetSeam j k) ∧
              min old.κ (7*U.δ/8)*h/4≤β^2-q ∧
              (∀ z, FiniteJetBound 3 (B+Mv) Sc z) ∧
              ContDiff ℝ 3 Sc ∧
              (∀ z, correctedHessianFibreVariation P S Sc z≤
                (1+(B+1))*‖iteratedFDeriv ℝ 2 P (z,S z)-iteratedFDeriv ℝ 2 P (z,Sc z)‖+
                correctedHessianProjectionBudget (B+Mv) D Cjoint Cjoint*Ccorr*h^4*r^2) ∧

              (∀ p∈normalOpenStrip (Sf w), ∀ t∈normalOpenStrip (Sf w), p.1=t.1 →
                ‖iteratedFDeriv ℝ 2 P p-iteratedFDeriv ℝ 2 P t‖≤Ch*h*‖p-t‖) ∧
              (∀ z, ‖iteratedFDeriv ℝ 2 P (z,S z)-iteratedFDeriv ℝ 2 P (z,Sc z)‖≤Ch*Ccorr*h^4*r^2 ∧
                correctedHessianFibreVariation P S Sc z≤
                  ((1+(B+1))*Ch+correctedHessianProjectionBudget (B+Mv) D Cjoint Cjoint)*Ccorr*h^4*r^2) ∧
              (∃ τ : Plane→Plane,
                Function.LeftInverse τ (numericalGraphBase P Sc) ∧
                Function.RightInverse τ (numericalGraphBase P Sc) ∧
                ContDiff ℝ 2 τ ∧
                let Fc := numericalGraphBase P Sc
                let res := fun z=>numericalGraphHeight P Sc τ z-Sc z
                ContDiff ℝ 2 res ∧
                (∀ z, FiniteJetBound 1 ((C17+Ct)*h^4*r^2) res z) ∧
                (∀ z, ‖iteratedFDeriv ℝ 2 pre z‖≤
                  (1+r^2*D*h*(B+1))^2*‖iteratedFDeriv ℝ 2 res (Fc z)‖+
                    (C17+Ct)*(Cjoint*(B+1)^2+r^2*D*(B+Mv))*h^5*r^2) ∧
                (∀ y, β^2*‖iteratedFDeriv ℝ 2 Err y‖≤q*‖iteratedFDeriv ℝ 2 Err (σ y)‖+
                  (1+r^2*D*h*(B+1))^2*‖iteratedFDeriv ℝ 2 res (Fc (σ y))‖+
                  (B+1)^2*(1+(B+1))*
                    ‖iteratedFDeriv ℝ 2 P (σ y,S (σ y))-iteratedFDeriv ℝ 2 P (σ y,Sc (σ y))‖+
                  K23*h^4*r^2) ∧
                (∀ y, β^2*‖iteratedFDeriv ℝ 2 Err y‖≤q*‖iteratedFDeriv ℝ 2 Err (σ y)‖+
                  (1+r^2*D*h*(B+1))^2*‖iteratedFDeriv ℝ 2 res (Fc (σ y))‖+
                  K24*h^4*r^2) ∧
                (∀ z∈tsupport (buf w).χ₀,
                  let T := oriented (F.atParam θ) w
                  let ξ := w.sign*h
                  FiniteJetBound 2 (Jr25*h) (fun u=>scaledStageOutput T (r^2) ξ (u,Sc u)) z ∧
                  FiniteJetBound 2 (r^2*Cr25*h^4)
                    (fun u=>scaledStageOutput T (r^2) ξ (u,Sc u)-
                      affineThirdPolynomial (r^2) ξ (2*Cubic.alpha T+1/3) (Cubic.beta T+1/6) Sc u) z ∧
                  FiniteJetBound 2 (Jt25*h) (fun u=>affineTimeReadback (r^2) (u,Sc u) (time (u,Sc u))) z ∧
                  FiniteJetBound 2 (r^2*Cf25*h^4)
                    (fun u=>affineTimeReadback (r^2) (u,Sc u) (time (u,Sc u))-
                      affineThirdPolynomial (r^2) ξ (1/3) (1/6) Sc u) z) ∧
                (∀ t∈Icc 0 h, ∀ z, FiniteJetBound 2 (r^2*Cz25*t)
                  (fun u=>(g w (u,Sc u) t).1-u) z) ∧
                (∀ z,
                  let T := oriented (F.atParam θ) w
                  let R := fun u=>P (u,Sc u)-time (u,Sc u)-
                    ((buf w).χ₀ u*(r^2*(w.sign*h)^3)) • affineCubicDivided (r^2) (Cubic.alpha T) (Cubic.beta T) (Sf w) u
                  FiniteJetBound 2 (r^2*Ic25*h^4) R z ∧
                  FiniteJetBound 2 (r^4*Ib25*h^4) (fun u=>(R u).1) z ∧
                  FiniteJetBound 2 (r^2*Cs25*h^3) (fun u=>P (u,Sc u)-time (u,Sc u)) z ∧
                  FiniteJetBound 2 (r^4*Cs25*h^3) (fun u=>(P (u,Sc u)).1-(time (u,Sc u)).1) z) ∧
                let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented (F.atParam θ) w))
                  (Cubic.beta (oriented (F.atParam θ) w)) (buf w).χ₀ (Sf w)
                ∀ z,
                  FiniteJetBound 2 (Cp25*h^4*r^2)
                    (correctedTargetCubicDefectResidual (Sf w) (V w) R3 P time (r^2) h τ) z ∧
                  FiniteJetBound 2 (Ct25*h^4*r^2)
                    (correctedTargetTransportResidual (Sf w) (V w) R3 time (r^2) h τ) z ∧
                  FiniteJetBound 2 ((Cp25+Ct25)*h^4*r^2) res z ∧
                  FiniteJetBound 2 (Ch25*h^3*r^2) Err z ∧
                  FiniteJetBound 2 (Ch25*h^3*r^4)
                    (fun u=>(liftHeight φ (r^2) u.1 (S u)).2-(liftHeight φ (r^2) u.1 (Sc u)).2) z) ∧
              let center := sameGluedGraph (ρ:=ρ) (F.atParam θ) φ U' w d r h S a N 0
              ContDiffOn ℝ 2 center (Icc U'.Llo U'.Lhi) ∧
              ∀ L∈Icc U'.Llo U'.Lhi,
                ∃ t∈Icc (3*U'.δ/4) (a L),
                  (arcPoint (F.atParam θ) J φ w d r h L S (N L+1) t).1=0 ∧
                  ∃ g : TargetChart (phaseImage (F.atParam θ) J φ w d r h S (N L+1)) (t,L),
                    center=ᶠ[𝓝[Icc U'.Llo U'.Lhi] L] fun l=>g.height (0,l)



set_option maxHeartbeats 18000000 in
/-- R25: sharp second joint base jet of the actual corrected
fixed graph on each completed wing. The entire aligned one-step
residual is proved at fourth order, and R24's squared contraction
deficit is absorbed using the prior uncorrected C² bounds. -/
theorem theorem_a_ii_ambient_bridge_corrected_hessian_with_room {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientBridgeCorrectedHessianWithRoom (ρ:=ρ) F := by
  classical
  unfold ActualAmbientBridgeCorrectedHessianWithRoom
  have parent := theorem_a_ii_ambient_bridge_hessian_fibre_with_room hΩ F
  unfold ActualAmbientBridgeHessianFibreWithRoom at parent
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,Cmap,Cmapp,Cfibre,CfibreP,C18,C18p,
    Kbridge,Kbridgep,Klaunch,Klaunchp,Ccell,Ccellp,Csection,Csectionp,η,ηp,Cjoint,CjointP,M₂,M₂p,K23,K23p,Ch,Chp,K24,K24p,
    U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,ηδ,select⟩ := parent
  let L := B+1+Mv
  have L1 : 1≤L := by unfold L; linarith
  have L0 := zero_le_one.trans L1
  have δp := valid.1
  have A0 := zero_le_one.trans old.strip_one
  let lam := min old.κ (7*U.δ/8)/4
  have lamp : 0<lam := div_pos (lt_min old.κ_pos (by positivity)) (by norm_num)
  have coeff (w : Wing) := uniform_completed_normal_coefficients valid old (buf w) Bp.le
  choose ηw ηwp Mb Mb1 Mc Mc1 cb using coeff
  let η₀ := min (ηw .attracting) (ηw .repelling)
  have η₀p : 0<η₀ := lt_min (ηwp _) (ηwp _)
  have ηle (w : Wing) : η₀≤ηw w := by cases w <;> first | exact min_le_left .. | exact min_le_right ..
  have aux (w : Wing) := uniform_ambient_rate_third_jet (buf w) Bp.le (Mb1 w) (Mc1 w) A0
  choose Ka Ka1 auxj using aux
  let Kaux := max (Ka .attracting) (Ka .repelling)
  have Kaux1 : 1≤Kaux := (Ka1 _).trans (le_max_left ..)
  have Kaux0 := zero_le_one.trans Kaux1
  have Kale (w : Wing) : Ka w≤Kaux := by cases w <;> first | exact le_max_left .. | exact le_max_right ..

  let Mnorm := max (Mc .attracting) (Mc .repelling)
  have Mnorm1 : 1≤Mnorm := (Mc1 _).trans (le_max_left ..)
  have Mnorm0 := zero_le_one.trans Mnorm1
  have Mnormle (w : Wing) : Mc w≤Mnorm := by cases w <;> first | exact le_max_left .. | exact le_max_right ..
  have aux2 (w : Wing) := uniform_ambient_rate (buf w) Bp.le (Mb1 w) (Mc1 w) A0
  choose satAux satAuxSame Kb Kb1 auxj2 using aux2
  let Kbase := max (Kb .attracting) (Kb .repelling)
  have Kbase1 : 1≤Kbase := (Kb1 _).trans (le_max_left ..)
  have Kbase0 := zero_le_one.trans Kbase1
  have Kbasele (w : Wing) : Kb w≤Kbase := by cases w <;> first | exact le_max_left .. | exact le_max_right ..
  have cut1 (w : Wing) : ∃ Q≥1, boundedJointJet 2 Q (buf w).χ₁ := by
    have c : IsCompact (chartRectangle U) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨Q,Q1,j⟩ := masked_joint_jet (f:=fun _=>1) (n:=2) c (fun z nz=>(buf w).support₁ z nz |>.2)
      (by simpa using (buf w).smooth₁)
    exact ⟨Q,Q1,by simpa using j⟩
  choose Qcw Qcw1 cut1j using cut1
  let Qc := max (Qcw .attracting) (Qcw .repelling)
  have Qc1 : 1≤Qc := (Qcw1 _).trans (le_max_left ..)
  have Qc0 := zero_le_one.trans Qc1
  have Qcle (w : Wing) : Qcw w≤Qc := by cases w <;> first | exact le_max_left .. | exact le_max_right ..
  have cut (w : Wing) : ∃ Q≥1, boundedJointJet 2 Q (buf w).χ₀ := by
    have c : IsCompact (defectClosedBase U m) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨Q,Q1,j⟩ := masked_joint_jet (f:=fun _=>1) (n:=2) c (defect_closed_support (buf w))
      (by simpa using (buf w).smooth₀)
    exact ⟨Q,Q1,by simpa using j⟩
  choose Qw Qw1 cutJ using cut
  let Q := max (Qw .attracting) (Qw .repelling)
  have Q1 : 1≤Q := (Qw1 _).trans (le_max_left ..)
  have Q0 := zero_le_one.trans Q1
  have Qle (w : Wing) : Qw w≤Q := by cases w <;> first | exact le_max_left .. | exact le_max_right ..
  let W := |U.Llo|+|U.Lhi|+2
  have W0 : 0≤W := by positivity
  let Pbase := 1+9*U.δ/4+W+(old.strip+2)
  let P₀ := Pbase+1
  have P₀1 : 1≤P₀ := by dsimp [P₀,Pbase]; linarith only [δp,W0,A0]
  have Lbound (l : ℝ) (hl : l∈Ioo (U.Llo-2) (U.Lhi+2)) : |l|≤W :=
    abs_le.mpr ⟨by dsimp [W]; linarith only [hl.1,neg_abs_le U.Llo,abs_nonneg U.Lhi],
      by dsimp [W]; linarith only [hl.2,le_abs_self U.Lhi,abs_nonneg U.Llo]⟩
  have sampleBound (p : State) (mem : p∈ambientSample U old.strip) : ‖p‖<P₀ := by
    have b : ‖p‖≤Pbase := by
      obtain ⟨x,l,v⟩ := mem
      rw [norm_prod_le_iff,norm_prod_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
      exact ⟨⟨x.le.trans (by dsimp [Pbase]; linarith only [W0,A0]),
        (Lbound _ l).trans (by dsimp [Pbase]; linarith only [δp,A0])⟩,
        v.le.trans (by dsimp [Pbase]; linarith only [δp,W0])⟩
    exact b.trans_lt (by dsimp [P₀]; linarith)


  obtain ⟨Ks,Ks1,rates⟩ := uniform_scaled_rate_second_jets P₀ P₀1
  obtain ⟨Bt,Bt1,tables⟩ := family_cubic_bounds F
  let A := Bt^3+1
  have α0 : 0≤A := by unfold A; positivity
  let Af := affineSecondTangencyBudget P₀ B Mv
  let Jf := 2*P₀*(L^2+L)
  let Jr25 := 2*Bt*Ks*(L^2+L)
  let Jt25 := 2*Ks*(L^2+L)
  let Cr25 := weightedStageThirdSecondBudget P₀ Bt Af Jr25 Jf
  let Cf25 := weightedAffineTimeThirdSecondBudget P₀ Af Jt25 Jf
  let Ic25 := 4*Q*correctedSecondCubicDividedBudget P₀ Bt Ks B Mv L A
  let Ib25 := 4*Q*correctedSecondCubicAffineBudget P₀ Bt Ks B Mv L A
  let Cs25 := correctedSecondStepBudget P₀ Bt Ks B Mv L A Q
  let Ktime := 2*K+8*Kaux
  let Cz25 := actualSecondBaseBudget L Ktime Kbase
  let Cp25 := alignedSecondCubicBudget B MR Ic25 Ib25 Cz25 Cs25
  let Cnorm := secondNormalTimeBudget Mv MR Mnorm Qc Cz25
  let Ct25 := alignedSecondTransportBudget Mv MR Cnorm Cz25 Cs25
  let Hbound := (((1+D*(B+1))^2*(Cp25+Ct25)+K24)/lam)
  let Ch25 := C18+Hbound
  let Jfirst := weightedAffineTimeJetBudget P₀ (correctedTimeDisplacementBudget B Mv Mnorm L K)
  have Af0 : 0≤Af := by unfold Af affineSecondTangencyBudget; positivity
  have Jr0 : 0≤Jr25 := by unfold Jr25; positivity
  have Jt0 : 0≤Jt25 := by unfold Jt25; positivity
  have Cr0 : 0≤Cr25 := by unfold Cr25 weightedStageThirdSecondBudget weightedStageSecondSecondBudget weightedStageFirstSecondBudget; positivity
  have Cf0 : 0≤Cf25 := by unfold Cf25 weightedAffineTimeThirdSecondBudget weightedAffineTimeSecondSecondBudget weightedAffineTimeFirstSecondBudget; positivity
  have Ic0 : 0≤Ic25 := by
    unfold Ic25 correctedSecondCubicDividedBudget correctedSecondCubicAffineBudget dividedCubicIncrementSecondBudget
      affineXYSecondJetBudget affineCorrectionCubicSecondBudget affineSecondTangencyBudget
      weightedStageThirdSecondBudget weightedStageSecondSecondBudget weightedStageFirstSecondBudget
      weightedAffineTimeThirdSecondBudget weightedAffineTimeSecondSecondBudget weightedAffineTimeFirstSecondBudget
    positivity
  have Ib0 : 0≤Ib25 := by
    unfold Ib25 correctedSecondCubicAffineBudget affineCorrectionCubicSecondBudget affineSecondTangencyBudget
      weightedStageThirdSecondBudget weightedStageSecondSecondBudget weightedStageFirstSecondBudget
      weightedAffineTimeThirdSecondBudget weightedAffineTimeSecondSecondBudget weightedAffineTimeFirstSecondBudget
    positivity
  have Cs0 : 0≤Cs25 := by
    unfold Cs25 correctedSecondStepBudget correctedSecondCubicDividedBudget correctedSecondCubicAffineBudget dividedCubicIncrementSecondBudget
      affineXYSecondJetBudget affineCorrectionCubicSecondBudget affineSecondTangencyBudget
      weightedStageThirdSecondBudget weightedStageSecondSecondBudget weightedStageFirstSecondBudget
      weightedAffineTimeThirdSecondBudget weightedAffineTimeSecondSecondBudget weightedAffineTimeFirstSecondBudget
    positivity
  have Ktime0 : 0≤Ktime := by unfold Ktime; positivity
  have Cz0 : 0≤Cz25 := by unfold Cz25 actualSecondBaseBudget; positivity
  have Cp0 : 0≤Cp25 := by unfold Cp25 alignedSecondCubicBudget secondScalarShiftBudget; positivity
  have Cnorm0 : 0≤Cnorm := by unfold Cnorm secondNormalTimeBudget secondNormalCompositionBudget secondScalarShiftBudget; positivity
  have Ct0 : 0≤Ct25 := by unfold Ct25 alignedSecondTransportBudget secondScalarShiftBudget; positivity
  have Hbound0 : 0≤Hbound := by unfold Hbound; positivity
  have Ch25p : 0<Ch25 := by unfold Ch25; positivity
  have Jfirstp : 0<Jfirst := by
    unfold Jfirst weightedAffineTimeJetBudget correctedTimeDisplacementBudget correctedNormalJetBudget
    positivity
  have normalp : 0<8*Mnorm*secondNormalCompositionBudget Cz25 := by unfold secondNormalCompositionBudget; positivity
  let R' := min R (min 1 η₀)
  have R'p : 0<R' := lt_min Rp (lt_min zero_lt_one η₀p)
  let H' := min H (min 1 (min (min m (1/32:ℝ)/(4*K)) (min (1/(4*Bt*Ks))
    (min (1/(2*Bt*(8*P₀+1))) (min (1/Jfirst) (min (1/(12*Kaux))
      (min (1/(2*K)) (min (1/(2*(Cz25+Cs25+1))) (1/(8*Mnorm*secondNormalCompositionBudget Cz25))))))))))
  have H'p : 0<H' := lt_min Hp (lt_min zero_lt_one
    (lt_min (div_pos (lt_min mp (by norm_num)) (by positivity))
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
        (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))))))
  have rfaces : R'≤R ∧ R'≤1 ∧ R'≤η₀ := by
    have e : R'≤R' := le_rfl
    simpa only [R',le_min_iff] using e
  have hfaces : H'≤H ∧ H'≤1 ∧ H'≤min m (1/32:ℝ)/(4*K) ∧
      H'≤1/(4*Bt*Ks) ∧ H'≤1/(2*Bt*(8*P₀+1)) ∧ H'≤1/Jfirst ∧
      H'≤1/(12*Kaux) ∧ H'≤1/(2*K) ∧ H'≤1/(2*(Cz25+Cs25+1)) ∧
      H'≤1/(8*Mnorm*secondNormalCompositionBudget Cz25) := by
    have e : H'≤H' := le_rfl
    simpa only [H',le_min_iff] using e
  refine ⟨R',R'p,H',H'p,H₀,hfaces.1.trans H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,Cmap,Cmapp,Cfibre,CfibreP,C18,C18p,
    Kbridge,Kbridgep,Klaunch,Klaunchp,Ccell,Ccellp,Csection,Csectionp,η,ηp,Cjoint,CjointP,M₂,M₂p,K23,K23p,Ch,Chp,K24,K24p,
    Jr25,Jr0,Cr25,Cr0,Jt25,Jt0,Cf25,Cf0,Ic25,Ic0,Ib25,Ib0,Cs25,Cs0,Cz25,Cz0,Cp25,Cp0,Ct25,Ct0,Ch25,Ch25p,
    U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,ηδ,?_⟩
  intro r hr
  have rp := hr.1
  have r1 := hr.2.trans rfaces.2.1
  have νp : 0<r^2 := by positivity
  have ν1 : r^2≤1 := pow_le_one₀ rp.le r1
  have νr : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have hn (w : Wing) : r^2∈Icc 0 (ηw w) := ⟨νp.le,νr.trans (hr.2.trans (rfaces.2.2.trans (ηle w)))⟩
  obtain ⟨Sf,f,refg,g,hflow,henh,refs,selected⟩ := select r ⟨rp,hr.2.trans rfaces.1⟩
  have ref (w : Wing) := (refs w).2.2.1
  have flow (w : Wing) := (refs w).2.2.2.2.1
  have tangent (w : Wing) (z : Plane) (nz : (buf w).χ₁ z≠0) :=
    canonical_reference_buffer_tangent valid rp curve (ref w) ((old.cut w).plateau z ((buf w).support₁ z nz).1)
  have cs (w : Wing) := (cb w).2.2 (r^2) (hn w) (Sf w) (ref w).joint
  have auxJet (w : Wing) (p : State) (ps : |p.2|≤old.strip+2) :
      FiniteJetBound 3 Kaux (ambientCompletedRate w (r^2) old.κ (buf w).χ₁ (Sf w) id) p :=
    (auxj w (ν:=r^2) (κ:=old.κ) (Sf:=Sf w) ⟨νp.le,ν1⟩ (ref w).joint (cs w).1 (cs w).2.1 p ps).mono le_rfl (Kale w)

  have cj (w : Wing) : boundedJointJet 5 Mnorm (completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)) :=
    jet_mono' (cs w).2.1 le_rfl (Mnormle w)
  have baseRate (w : Wing) (p : State) (ps : |p.2|<old.strip+2) :
      FiniteJetBound 2 (r^2*Kbase) (fun u=>(dividedAmbientRate w (r^2) old.κ (buf w).χ₁ (Sf w) u).1) p := by
    have j := (auxj2 w (ν:=r^2) (κ:=old.κ) (Sf:=Sf w) ⟨νp.le,ν1⟩ (ref w).joint (cs w).1 (cs w).2.1).2 p
    have near : ∀ᶠ u : State in 𝓝 p, |u.2|<old.strip+2 :=
      (continuous_abs.comp continuous_snd).continuousAt.eventually_lt continuousAt_const ps
    exact (j.mono le_rfl (mul_le_mul_of_nonneg_left (Kbasele w) νp.le)).congr_eventuallyEq
      (near.mono fun u hu=>congrArg Prod.fst (ambient_rate_agreement (tangent w) (satAuxSame w _ hu.le)))
  refine ⟨Sf,f,refg,g,hflow,henh,refs,?_⟩
  intro θ
  obtain ⟨V,Vlaw,Vbounded,maps⟩ := selected θ
  refine ⟨V,Vlaw,Vbounded,?_⟩
  intro h hh w
  let T := F.atParam θ
  let RK := originalMap T (canonicalDatum ρ) φ w d (r^2) h
  let time := fun p=>g w p h
  let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
  let Sc := correctedReferenceGraph (Sf w) (V w) (r^2) h
  have hp := hh.1
  have hH : h∈Ioc 0 H := ⟨hp,hh.2.trans hfaces.1⟩
  have hH₀ : h∈Icc 0 H₀ := ⟨hp.le,hH.2.trans H₀H⟩

  have h1 : h≤1 := hh.2.trans hfaces.2.1
  obtain ⟨hhH,hh1,hhmove,hhsmall,hhA,hhfirst,hhtime,hhMove,hhshift,hhnorm⟩ := hfaces
  have move : 4*h*K≤min m (1/32:ℝ) := by
    have e := (le_div_iff₀ (show 0<4*K by positivity)).mp (hh.2.trans hhmove)
    nlinarith only [e]
  have small : h*Bt*Ks≤1/4 := by
    have e := (le_div_iff₀ (show 0<4*Bt*Ks by positivity)).mp (hh.2.trans hhsmall)
    nlinarith only [e]
  have smallA : h*Bt*(8*P₀+1)≤1/2 := by
    have e := (le_div_iff₀ (show 0<2*Bt*(8*P₀+1) by positivity)).mp (hh.2.trans hhA)
    nlinarith only [e]
  have smallFirst : Jfirst*h≤1 := by
    have e := (le_div_iff₀ Jfirstp).mp (hh.2.trans hhfirst)
    nlinarith only [e]
  have shortTime : 12*h*Kaux≤1 := by
    have e := (le_div_iff₀ (show 0<12*Kaux by positivity)).mp (hh.2.trans hhtime)
    nlinarith only [e]
  have travel : h*K≤1/2 := by
    have e := (le_div_iff₀ (show 0<2*K by positivity)).mp (hh.2.trans hhMove)
    linarith only [e]
  have shiftSmall : h*(Cz25+Cs25)≤1/2 := by
    have e := (le_div_iff₀ (show 0<2*(Cz25+Cs25+1) by positivity)).mp (hh.2.trans hhshift)
    nlinarith only [e,hp.le]
  have normSmall : h*(8*Mnorm*secondNormalCompositionBudget Cz25)≤1 :=
    (le_div_iff₀ normalp).mp (hh.2.trans hhnorm)
  obtain ⟨ord₀,row₀,wt₀,ord₁,row₁,wt₁,ea,eb,ca,cb'⟩ := tables θ
  have ord : orderTwo (oriented T w) := by cases w <;> first | exact ord₀ | exact ord₁
  have row : A06.RowBound (oriented T w).1 Bt := by cases w <;> first | exact row₀ | exact row₁
  have wt : ∑ i, |(oriented T w).2.1 i|≤Bt := by cases w <;> exact wt₀
  have ca' : |Cubic.alpha (oriented T w)|≤A := by
    cases w
    · exact ca
    · change |Cubic.alpha (inverseTable (F.atParam θ))|≤A
      rw [ea]; exact ca
  have cb'' : |Cubic.beta (oriented T w)|≤A := by
    cases w
    · exact cb'
    · change |Cubic.beta (inverseTable (F.atParam θ))|≤A
      rw [eb]; exact cb'

  obtain ⟨sreg,sbd,slip⟩ := rates (r^2) ⟨νp.le,ν1⟩
  obtain ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,Sentry,scr,scs,scl,cand,fixval,corrEntry,
    q0,qgap,gap,recur,fibreMap,fibre,sharp,bridgeData,sharpLaunch,sectionData,a,N,admission,md,dl,rem,remPhys,pjet,drift,tail,s2,sj2,phase,
    gap₂,sc3,scReg3,fibre2,mh,hb,⟨τ,τleft,τright,τreg,resReg,resJet,pre2,recur2,sharpRecur⟩,centerReg,centerGerm⟩ := maps h hH w
  obtain ⟨τ₁,left,right,ir₁,il₁,τread,preEq,prevj⟩ := cand
  have eqτ : τ=τ₁ := funext fun z=>by rw [←left (τ z),τright z]
  have il (z u : Plane) : ‖τ z-τ u‖≤2*‖z-u‖ := by rw [eqτ]; exact il₁ z u
  let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented T w)) (Cubic.beta (oriented T w)) (buf w).χ₀ (Sf w)
  have rjet : boundedJointJet 5 MR R3 := (Vbounded w).1
  have vjet : boundedJointJet 4 Mv (V w) := (Vbounded w).2.1
  have sj (z : Plane) : FiniteJetBound 2 L Sc z := (sc3 z).mono (by decide) (by unfold L; linarith)
  have sl' (z u : Plane) : |Sc z-Sc u|≤L*‖z-u‖ := (scl z u).trans
    (mul_le_mul_of_nonneg_right (by unfold L; linarith : B+1≤L) (norm_nonneg _))
  have so (z : Plane) : (z,Sc z)∈normalOpenStrip (Sf w) := (fibre z).2.1
  have timej := ambient_actual_time_increment_second_jet (Hp.trans_le H₀H) hH₀ νp.le (zero_le_one.trans K1)
    Kaux1 shortTime travel (ref w).joint (buf w).smooth₁ (ref w).strip (tangent w) (auxJet w) (flow w)
  have hj := actual_corrected_weighted_cubic_increment_second (T:=oriented T w) (RK:=RK) (buf w) valid mp ms νp ν1
    (Hp.trans_le H₀H) hH₀ h1 K1 P₀1 Bt1 Ks1 Bp.le Mvp.le Mnorm0 L1 (by unfold L; linarith)
    α0 Q0 move small smallA smallFirst ord row wt ca' cb'' sbd slip sreg (ref w).joint vjet (cj w)
    (fun z=>le_trans (show 0≤min old.κ (7*U.δ/8)/2 from (half_pos (lt_min old.κ_pos (by positivity))).le) ((cs w).2.2 z))
    (tangent w) (flow w) (ref w).strip (fun p ps=>(sampleBound p ps).le)
    sj so Ktime0 timej sl' (jet_mono' (cutJ w) le_rfl (Qle w)) (fun p hp=>(mapjets p hp).2.2)
    (fun p ps nz=>((margins p ps).2.2.2.2.2 nz).1)
  have zj := corrected_actual_time_base_second_jet νp.le (Hp.trans_le H₀H) hH₀ h1 (zero_le_one.trans K1) travel
    L1 Ktime0 Kbase0 (ref w).strip sj so timej (baseRate w) (flow w)
  have ht : h∈Icc (-(2*H₀)) (2*H₀) := ⟨by linarith only [hp,Hp,H₀H],by linarith only [hH₀.2,Hp,H₀H]⟩
  have freeze (z : Plane) : (P (z,Sc z)).1.2=(time (z,Sc z)).1.2 := by
    rw [(margins (z,Sc z) (scs z)).1,show (time (z,Sc z)).1.2=z.2 from (flow w).frozen _ h ht]
  have df := aligned_weighted_cubic_projection_second νp.le ν1 hp.le h1 Bp.le MR0 Ic0 Ib0 Cz0 Cs0 shiftSmall
    (ref w).joint rjet τreg il τright freeze (zj h ⟨hp.le,le_rfl⟩)
    (fun z=>(hj.2 z).2.2.2) (fun z=>⟨(hj.2 z).1,(hj.2 z).2.1⟩)
  have norm := actual_corrected_normal_time_second_residual νp.le ν1 (Hp.trans_le H₀H) hH₀ h1
    Bp.le Mvp.le MR0 Mnorm0 Qc0 L1 Ktime0 Cz0 normSmall (ref w).joint vjet rjet
    (jet_mono' (cut1j w) le_rfl (Qcle w)) (cj w) (tangent w) (Vlaw w) (flow w) sj so timej zj
  have tr := aligned_corrected_transport_second νp.le ν1 hp.le h1 Mvp.le MR0 Cnorm0 Cz0 Cs0 shiftSmall vjet rjet τreg il τright
    (zj h ⟨hp.le,le_rfl⟩) (fun z=>(hj.2 z).2.2.2) norm
  let res := fun z=>numericalGraphHeight P Sc τ z-Sc z
  let Err := fun z=>S z-Sc z
  have tj (z : Plane) : FiniteJetBound 2 (Ct25*h^4*r^2)
      (correctedTargetTransportResidual (Sf w) (V w) R3 time (r^2) h τ) z :=
    (tr z).mono le_rfl (le_of_eq (by ring))
  have rj (z : Plane) : FiniteJetBound 2 ((Cp25+Ct25)*h^4*r^2) res z :=
    (((df z).add (tj z)).mono le_rfl (le_of_eq (by ring))).congr_eventuallyEq
      (Eventually.of_forall fun u=>(congrFun (corrected_target_residual_decomposition (R3:=R3) τright) u).symm)
  have sc2 : ContDiff ℝ 2 Sc := scReg3.of_le (by decide)
  have bd (z : Plane) : ‖iteratedFDeriv ℝ 2 Err z‖≤M₂+(B+Mv) := by
    change ‖iteratedFDeriv ℝ 2 (fun u=>S u-Sc u) z‖≤_
    rw [fun_iteratedFDeriv_sub_apply s2.contDiffAt sc2.contDiffAt]
    exact (norm_sub_le ..).trans (add_le_add (sj2 z).1 ((sc3 z).bound 2 (by decide)))
  have gp : lam*h≤(1-r^2*D*h*(B+1))^2-(1-min old.κ (7*U.δ/8)*h/2) := by
    have e : lam*h=min old.κ (7*U.δ/8)*h/4 := by unfold lam; ring
    rw [e]; exact gap₂
  have hhess := corrected_fixed_hessian_absorb νp.le ν1 hp h1 Dp.le (by positivity : 0≤B+1)
    (add_nonneg Cp0 Ct0) K24p.le lamp q0 gp bd rj sharpRecur
  have ef (z : Plane) : FiniteJetBound 2 (Ch25*h^3*r^2) Err z := by
    have e := (sharp z).1
    have a : C18*h^3*r^2≤Ch25*h^3*r^2 := by
      unfold Ch25
      nlinarith only [mul_nonneg Hbound0 (show 0≤h^3*r^2 by positivity)]
    have b : Hbound*h^3*r^2≤Ch25*h^3*r^2 := by
      unfold Ch25
      nlinarith only [mul_nonneg C18p.le (show 0≤h^3*r^2 by positivity)]
    refine secondJet_of (s2.contDiffAt.sub sc2.contDiffAt) (e.value.trans a) ?_ ((hhess z).trans b)
    rw [←norm_iteratedFDeriv_one]; exact (e.bound 1 le_rfl).trans a
  have phys (z : Plane) : FiniteJetBound 2 (Ch25*h^3*r^4)
      (fun u=>(liftHeight φ (r^2) u.1 (S u)).2-(liftHeight φ (r^2) u.1 (Sc u)).2) z := by
    have a := (ef z).smul (r^2)
    rw [abs_of_nonneg νp.le] at a
    refine (a.mono le_rfl (le_of_eq (by ring))).congr_eventuallyEq (Eventually.of_forall fun u=>?_)
    change r^2*(S u-Sc u)=φ u.1+r^2*S u-(φ u.1+r^2*Sc u)
    ring
  exact ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,Sentry,scr,scs,scl,
    ⟨τ₁,left,right,ir₁,il₁,τread,preEq,prevj⟩,fixval,corrEntry,
    q0,qgap,gap,recur,fibreMap,fibre,sharp,bridgeData,sharpLaunch,sectionData,a,N,admission,md,dl,rem,remPhys,pjet,drift,tail,s2,sj2,phase,
    gap₂,sc3,scReg3,fibre2,mh,hb,
    ⟨τ,τleft,τright,τreg,resReg,resJet,pre2,recur2,sharpRecur,hj.1,zj,
      fun z=>⟨(hj.2 z).1,(hj.2 z).2.1.mono le_rfl (le_of_eq (by ring)),(hj.2 z).2.2.1,
        (hj.2 z).2.2.2.mono le_rfl (le_of_eq (by ring))⟩,
      fun z=>⟨df z,tj z,rj z,ef z,phys z⟩⟩,centerReg,centerGerm⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
