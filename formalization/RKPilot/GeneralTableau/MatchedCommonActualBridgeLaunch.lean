module
public import RKPilot.GeneralTableau.MatchedCommonBridgeLaunch
import all RKPilot.GeneralTableau.OverlapOrbit
import all RKPilot.GeneralTableau.ActualInnerTube
import all RKPilot.GeneralTableau.MatchedCommonCompletionField
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport

/-! R19: use the actual R18 numerical graph to reach the
original fundamental arc, then use the uncompleted physical
RK branches through the last cell bracketing the zero section.
No previous independently selected high-jet bridge is reused
as an identification of the new graph. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction MeasureTheory
open OverlapOrbit ActualInnerTube CoupledTransport.SelectedWing
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

/-- Literal phase and value readback through the retained inner
tube, starting at an actual first-entry predecessor of every
point on the original closed launch arc. This is not yet an
inverse chart over the section or a high-jet pasted selection. -/
def SameCompletedBridgeData {ρ : Radii} {n : ℕ} (T : Table n) (φ : ℝ→ℝ) (U : Uniform)
    (w : Wing) (d r h K : ℝ) (P : State→State) (S : Plane→ℝ) (σ : Plane→Plane) : Prop :=
  ∀ L∈Icc U.Llo U.Lhi,
    ∃ a∈Icc (3*U.δ/4+h*r^2/8) (3*U.δ/4+3*(h*r^2)),
      completedInwardRadius P S w L a=3*U.δ/4 ∧
      let p := fun u=>collarGraphPoint φ (r^2) S (base w L u)
      advance T (canonicalDatum ρ) d (r^2) h L w (p a)=p (3*U.δ/4) ∧
      ∀ t∈Icc (3*U.δ/4) a,
        ∃ N : ℕ, let u := fun i=>(completedOutwardRadius σ w L)^[i] t
        (base w L (u N)).1∈collarFirstEntry U w r h ∧
        2*U.δ<u (N+1) ∧
        (∀ i≤N, u i∈Icc (U.δ/2) (2*U.δ)) ∧
        orbit T (canonicalDatum ρ) d r h L w (p (u N)) N=p t ∧
        (∀ i<N, ∀ y,
          branch (oriented T w) (vector (canonicalDatum ρ) (r^2) (r^2*L)) U.stageRegion w.sign h (p (u (i+1))) y ↔
            y=p (u i)) ∧
        ∃ M>0, Retained T (canonicalDatum ρ) φ U w d r h L K (p t) M ∧
          OverlapOrbit.radius w (orbit T (canonicalDatum ρ) d r h L w (p t) M)≤U.δ/8 ∧
          ∀ i, orbit T (canonicalDatum ρ) d r h L w (p (u N)) (N+i)=
            orbit T (canonicalDatum ρ) d r h L w (p t) i

def ActualAmbientBridgeLaunch {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ H₀≥H, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0, ∃ Cd>0, ∃ Av>0, ∃ Aj>0,
    ∃ Mv>0, ∃ MR≥0, ∃ MC≥(1:ℝ), ∃ Cres>0, ∃ Ccorr>0,
    ∃ Ct>0, ∃ Cinc≥(0:ℝ), ∃ Cbase≥(0:ℝ), ∃ C17>0, ∃ Cmap>0, ∃ Cfibre>0, ∃ C18>0, ∃ Kbridge>0,
    ∃ U : Uniform, ∃ φ : ℝ→ℝ, ∃ d>0,
    ∃ old : TransitionCompletion U, ∃ m>0, m≤U.δ/512 ∧
    ∃ buf : (w : Wing)→CompletionBuffer U w m, ∃ sat : Wing→ℝ→ℝ,
    let U' := bridgeAdmissionGeometry U cap
    U.valid ∧ U'.valid ∧ critical J U' φ ∧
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
theorem theorem_a_ii_ambient_actual_bridge_launch {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientBridgeLaunch (ρ:=ρ) F := by
  classical
  unfold ActualAmbientBridgeLaunch
  have parent := theorem_a_ii_ambient_corrected_fixed_graph_slope hΩ F
  unfold ActualAmbientCorrectedFixedGraphSlope at parent
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,Cmap,Cmapp,Cfibre,CfibreP,C18,C18p,
    U,φ,d,dp,old,m,mp,ms,buf,sat,valid,valid',crit,region,graph,lo,hi,curve,satsame,select⟩ := parent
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
    U,φ,d,dp,old,m,mp,ms,buf,sat,valid,valid',crit,region,graph,lo,hi,curve,satsame,?_⟩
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
