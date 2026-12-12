module
public import RKPilot.GeneralTableau.MatchedCommonWeightedSecondNormal
import all RKPilot.GeneralTableau.MatchedCommonAmbientField
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport

/-! R25: the weighted second actual cubic residual and its
accumulation on the identical completed fixed graphs from R24.
The selected center/bridge geometry is retained on each wing;
no equality of the two center functions is asserted. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction MeasureTheory
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback
open scoped Topology ContDiff BigOperators NNReal
noncomputable section
set_option maxRecDepth 5000

set_option maxHeartbeats 4000000 in
def ActualAmbientBridgeCorrectedHessian {ρ : Radii} (F : Family) : Prop :=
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
    U.valid ∧ U'.valid ∧ critical J U' φ ∧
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
theorem theorem_a_ii_ambient_bridge_corrected_hessian {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientBridgeCorrectedHessian (ρ:=ρ) F := by
  classical
  unfold ActualAmbientBridgeCorrectedHessian
  have parent := theorem_a_ii_ambient_bridge_hessian_fibre hΩ F
  unfold ActualAmbientBridgeHessianFibre at parent
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,Cmap,Cmapp,Cfibre,CfibreP,C18,C18p,
    Kbridge,Kbridgep,Klaunch,Klaunchp,Ccell,Ccellp,Csection,Csectionp,η,ηp,Cjoint,CjointP,M₂,M₂p,K23,K23p,Ch,Chp,K24,K24p,
    U,φ,d,dp,old,m,mp,ms,buf,sat,valid,valid',crit,region,graph,lo,hi,curve,satsame,ηδ,select⟩ := parent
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
    U,φ,d,dp,old,m,mp,ms,buf,sat,valid,valid',crit,region,graph,lo,hi,curve,satsame,ηδ,?_⟩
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
