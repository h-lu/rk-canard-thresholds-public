module
public import RKPilot.GeneralTableau.MatchedCommonCorrectedHessianAlignment
public import RKPilot.GeneralTableau.MatchedCommonSelectedCenterGerm
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport

/-! R23. On the exact R22 witnesses isolate the two remaining
second-order corrected defect terms. The actual glued center
readout is C² on the original closed detuning interval, even
as the chosen stopping index changes. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction MeasureTheory
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback
open scoped Topology ContDiff BigOperators NNReal
noncomputable section
set_option maxRecDepth 5000

set_option maxHeartbeats 4000000 in
def ActualAmbientBridgeHessianCenter {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ H₀≥H, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0, ∃ Cd>0, ∃ Av>0, ∃ Aj>0,
    ∃ Mv>0, ∃ MR≥0, ∃ MC≥(1:ℝ), ∃ Cres>0, ∃ Ccorr>0,
    ∃ Ct>0, ∃ Cinc≥(0:ℝ), ∃ Cbase≥(0:ℝ), ∃ C17>0, ∃ Cmap>0, ∃ Cfibre>0, ∃ C18>0, ∃ Kbridge>0, ∃ Klaunch>0, ∃ Ccell>0, ∃ Csection>0, ∃ η>0, ∃ Cjoint>0, ∃ M₂>0, ∃ K23>0,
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
theorem theorem_a_ii_ambient_bridge_hessian_center {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientBridgeHessianCenter (ρ:=ρ) F := by
  classical
  unfold ActualAmbientBridgeHessianCenter
  have parent := theorem_a_ii_ambient_bridge_second_secant hΩ F
  unfold ActualAmbientBridgeSecondSecant at parent
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,Cmap,Cmapp,Cfibre,CfibreP,C18,C18p,
    Kbridge,Kbridgep,Klaunch,Klaunchp,Ccell,Ccellp,Csection,Csectionp,η,ηp,Cjoint,CjointP,M₂,M₂p,
    U,φ,d,dp,old,m,mp,ms,buf,sat,valid,valid',crit,region,graph,lo,hi,curve,satsame,ηδ,select⟩ := parent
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
    U,φ,d,dp,old,m,mp,ms,buf,sat,valid,valid',crit,region,graph,lo,hi,curve,satsame,ηδ,?_⟩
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
