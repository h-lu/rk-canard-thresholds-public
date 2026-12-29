module
public import RKPilot.GeneralTableau.MatchedCommonCorrectedSlopeAbsorption
import all RKPilot.GeneralTableau.MatchedCommonCompletionField
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport

/-! R18: close the corrected fixed-graph first-jet estimate
on both actual completed wings. The fibre derivative estimate
retains the h factor before the original contraction deficit
is used. All R17 witnesses and clauses are preserved. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction MeasureTheory
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def ActualAmbientCorrectedFixedGraphSlope {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ H₀≥H, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0, ∃ Cd>0, ∃ Av>0, ∃ Aj>0,
    ∃ Mv>0, ∃ MR≥0, ∃ MC≥(1:ℝ), ∃ Cres>0, ∃ Ccorr>0,
    ∃ Ct>0, ∃ Cinc≥(0:ℝ), ∃ Cbase≥(0:ℝ), ∃ C17>0, ∃ Cmap>0, ∃ Cfibre>0, ∃ C18>0,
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
            ∀ z, FiniteJetBound 1 (C18*h^3*r^2) Err z ∧
              FiniteJetBound 1 (C18*h^3*r^4)
                (fun u=>(liftHeight φ (r^2) u.1 (S u)).2-(liftHeight φ (r^2) u.1 (Sc u)).2) z ∧
              FiniteJetBound 1 (C18*h^3*r^4)
                (fun u=>(liftHeight φ (r^2) u.1 (S u)).2-f.m w u.1 u.2-h^2*r^4*V w u) z

set_option maxHeartbeats 10000000 in
/-- Sharp corrected fixed-graph first jet with the original
R14 graph and both original inverse sources. The sole new rate
saturation is an auxiliary bound for the variational equation
along the already selected actual time paths; the completion
itself is never selected again. -/
theorem theorem_a_ii_ambient_corrected_fixed_graph_slope {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientCorrectedFixedGraphSlope (ρ:=ρ) F := by
  classical
  unfold ActualAmbientCorrectedFixedGraphSlope
  have parent := theorem_a_ii_ambient_differentiated_cubic_defect hΩ F
  unfold ActualAmbientDifferentiatedCubicDefect at parent
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,U,φ,d,dp,old,m,mp,ms,buf,sat,valid,valid',crit,region,graph,lo,hi,curve,satsame,select⟩ := parent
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
  have cut (w : Wing) : ∃ Q≥1, boundedJointJet 1 Q (buf w).χ₀ := by
    have c : IsCompact (defectClosedBase U m) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨Q,Q1,j⟩ := masked_joint_jet (f:=fun _=>1) (n:=1) c (defect_closed_support (buf w))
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
  let Cmap := completedFibreMapBudget Crk Ctime K Q
  have Cmapp : 0<Cmap := by unfold Cmap completedFibreMapBudget; positivity
  let Cfibre := correctedNormalFibreBudget Cmap L (B+Mv) D
  have CfibreP : 0<Cfibre := by unfold Cfibre correctedNormalFibreBudget; positivity
  let C18 := Ccorr+correctedFixedSlopeBudget D L (C17+Ct) Cfibre Ccorr lam
  have C18p : 0<C18 := by unfold C18 correctedFixedSlopeBudget; positivity
  let R' := min R (min 1 η₀)
  have R'p : 0<R' := lt_min Rp (lt_min zero_lt_one η₀p)
  let H' := min H (min 1 (min (1/K) (min (1/(2*Kaux))
    (min (1/(4*Bt*Ks)) (1/(2*(Av+Mv+1)))))))
  have H'p : 0<H' := lt_min Hp (lt_min zero_lt_one (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  have faces : H'≤H ∧ H'≤1 ∧ H'≤1/K ∧ H'≤1/(2*Kaux) ∧
      H'≤1/(4*Bt*Ks) ∧ H'≤1/(2*(Av+Mv+1)) := by
    have e : H'≤H' := le_rfl
    simpa only [H',le_min_iff] using e
  refine ⟨R',R'p,H',H'p,H₀,faces.1.trans H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,Cmap,Cmapp,Cfibre,CfibreP,C18,C18p,
    U,φ,d,dp,old,m,mp,ms,buf,sat,valid,valid',crit,region,graph,lo,hi,curve,satsame,?_⟩
  intro r hr
  have rp := hr.1
  have r1 : r≤1 := hr.2.trans ((min_le_right ..).trans (min_le_left ..))
  have νp : 0<r^2 := by positivity
  have ν1 : r^2≤1 := pow_le_one₀ rp.le r1
  have νr : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have rR : r∈Ioc 0 R := ⟨rp,hr.2.trans (min_le_left ..)⟩
  have hn (w : Wing) : r^2∈Icc 0 (η w) :=
    ⟨νp.le,νr.trans (hr.2.trans ((min_le_right ..).trans ((min_le_right ..).trans (ηle w))))⟩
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
  intro h hh w
  let T := F.atParam θ
  let RK := originalMap T (canonicalDatum ρ) φ w d (r^2) h
  let time := fun p=>g w p h
  let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
  let Sc := correctedReferenceGraph (Sf w) (V w) (r^2) h
  have hp := hh.1
  have hH : h∈Ioc 0 H := ⟨hp,hh.2.trans faces.1⟩
  have hH₀ : h∈Icc 0 H₀ := ⟨hp.le,hH.2.trans H₀H⟩
  have h1 : h≤1 := hh.2.trans faces.2.1
  have h2 : h^2≤1 := pow_le_one₀ hp.le h1
  have move : h*K≤1 := by
    have e := (le_div_iff₀ (zero_lt_one.trans_le K1)).mp (hh.2.trans faces.2.2.1)
    exact e
  have timeSmall : 2*h*Kaux≤1 := by
    have e := (le_div_iff₀ (show 0<2*Kaux by positivity)).mp (hh.2.trans faces.2.2.2.1)
    nlinarith only [e]
  have small : h*Bt*Ks≤1/4 := by
    have e := (le_div_iff₀ (show 0<4*Bt*Ks by positivity)).mp (hh.2.trans faces.2.2.2.2.1)
    nlinarith only [e]
  have openSmall : h*(Av+Mv+1)≤1/2 := by
    have e := (le_div_iff₀ (show 0<2*(Av+Mv+1) by positivity)).mp (hh.2.trans faces.2.2.2.2.2)
    nlinarith only [e]
  have sg : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  have τabs : |w.sign*h|=h := by rw [abs_mul,sg,one_mul,abs_of_pos hp]
  obtain ⟨_,row₀,wt₀,_,row₁,wt₁,_,_,_,_⟩ := tables θ
  have row : A06.RowBound (oriented T w).1 Bt := by cases w <;> first | exact row₀ | exact row₁
  have wt : ∑ i, |(oriented T w).2.1 i|≤Bt := by cases w <;> exact wt₀
  obtain ⟨sbd,slip,sreg,sfd,sfdlip⟩ := stageRates (r^2) ⟨νp.le,ν1⟩
  obtain ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,Sentry,scr,scs,scl,cand,fixval,corrEntry,recur⟩ := maps h hH w
  obtain ⟨τ,left,right,τreg,τlip,τread,preEq,prevj⟩ := cand
  have vjet : boundedJointJet 4 Mv (V w) := (Vbounded w).2.1
  have refReg : ContDiff ℝ 1 (Sf w) := (ref w).joint.1.of_le (by decide)
  have sr : ContDiff ℝ 1 (S:Plane→ℝ) := Sdata.2.2.1.1
  have ss := Sdata.2.1.2.2.1
  have sl := Sdata.2.1.2.2.2
  have σright := Sdata.2.2.2.2.1
  have cap (p : State) (ps : p∈normalStrip (Sf w)) : |p.2|≤old.strip+1 := by
    have a := abs_add_le (p.2-Sf w p.1) (Sf w p.1)
    rw [sub_add_cancel] at a
    have b : |p.2-Sf w p.1|≤1 := ps
    linarith only [a,b,(ref w).strip p.1]
  have so (z : Plane) : (z,S z)∈normalOpenStrip (Sf w) := by
    have a := Sdata.2.1.1 z
    have s : r^2*h≤1 := (mul_le_mul ν1 h1 hp.le zero_le_one).trans_eq (one_mul 1)
    have b := mul_le_mul_of_nonneg_right s (show 0≤Av*h by positivity)
    have c := mul_nonneg hp.le Mvp.le
    change |S z-Sf w z|<1
    nlinarith only [a,b,openSmall,c,hp.le]
  have sco (z : Plane) : (z,Sc z)∈normalOpenStrip (Sf w) := by
    have a : |V w z|≤Mv := by simpa [norm_iteratedFDeriv_zero] using vjet.2 z 0 (by decide)
    have b := mul_le_mul_of_nonneg_left a (show 0≤r^2*h^2 by positivity)
    have s : r^2*h≤1 := (mul_le_mul ν1 h1 hp.le zero_le_one).trans_eq (one_mul 1)
    have c := mul_le_mul_of_nonneg_right s (show 0≤Mv*h by positivity)
    have d := mul_nonneg hp.le Avp.le
    change |Sc z-Sf w z|<1
    rw [show Sc z-Sf w z=r^2*h^2*V w z by unfold Sc correctedReferenceGraph; ring,
      abs_mul,abs_of_nonneg (show 0≤r^2*h^2 by positivity)]
    nlinarith only [b,c,openSmall,d,hp.le]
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
  have md := actual_completed_fibre_map_derivative_lip (T:=oriented T w) (RK:=RK) (buf w) valid ms hp.le Crkp.le Ctimep.le
    (zero_le_one.trans K1) Q0 refReg (ref w).strip sampleBound
    (jet_mono' (cutJ w) le_rfl (Qle w)) ((flow w).short.regular h ht)
    (fun p=>(ambient_time_increment_jets (flow w) νp.le (zero_le_one.trans K1) hH₀ (Hp.trans_le H₀H) p).1) td' rj
    (fun p hv=>(mapjets p hv).2.2) (fun p ps nz=>((margins p ps).2.2.2.2.2 nz).1)
  have scl' : LipschitzWith ⟨L,L0⟩ Sc := LipschitzWith.of_dist_le_mul fun z u=>by
    rw [Real.dist_eq,dist_eq_norm]; exact scl z u
  have scd := actual_corrected_normal_fibre_derivative_lip (P:=P) νp.le ν1 hp.le h1 Dp.le Cmapp.le L0
    (add_nonneg Bp.le Mvp.le) scr (fun _=>norm_fderiv_le_of_lipschitz ℝ scl')
    (corrected_reference_derivative_lip νp.le ν1 h2 Bp.le Mvp.le (ref w).joint vjet) (ref w).strip
    (fun p hv=>⟨(mapjets p hv).1,(mapjets p hv).2.1⟩) md
  have fibre (z : Plane) : correctedFibreDerivativeVariation P S Sc z≤Cfibre*h*|S z-Sc z| := by
    have j := scd (z,S z) (so z) (z,Sc z) (sco z) rfl
    change _≤Cfibre*h*max ‖z-z‖ |S z-Sc z| at j
    rw [sub_self,norm_zero,max_eq_right (abs_nonneg _)] at j
    exact j
  have shift := actual_corrected_source_target_shift νp.le hp.le Dp.le Ccorrp.le (fun z=>cap (z,S z) (ss z))
    (fun z=>cap (z,Sc z) (scs z)) (fun z=>(fixval z).1) σright left τlip
    (fun p hv=>(mapjets p hv).2.1)
  let β := 1-r^2*D*h*(B+1)
  let q := 1-min old.κ (7*U.δ/8)*h/2
  have gap : lam*h≤β-q := by
    have a := recur.2.2.1
    dsimp [lam,β,q]
    linarith only [a]
  have slope := corrected_fixed_slope_absorb νp.le ν1 hp h1 Dp.le L0 (add_nonneg C17p.le Ctp.le) CfibreP.le Ccorrp.le lamp
    recur.1 gap sl scl (fun z=>(fixval z).1) fibre (fun z=>(prevj z).2.2.2.2.2.2.2.2.2.1)
    (fun z=>(prevj z).2.2.2.2.2.1) recur.2.2.2
  have jet18 (z : Plane) : FiniteJetBound 1 (C18*h^3*r^2) (fun u=>S u-Sc u) z := by
    refine firstJet_of (sr.sub scr).contDiffAt ?_ ?_
    · rw [Real.norm_eq_abs]
      exact (fixval z).1.trans (by
        have a : 0≤correctedFixedSlopeBudget D L (C17+Ct) Cfibre Ccorr lam := by unfold correctedFixedSlopeBudget; positivity
        unfold C18
        nlinarith only [mul_nonneg a (show 0≤h^3*r^2 by positivity)])
    · exact (slope z).trans (by unfold C18; nlinarith only [mul_nonneg Ccorrp.le (show 0≤h^3*r^2 by positivity)])
  refine ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,Sentry,scr,scs,scl,
    ⟨τ,left,right,τreg,τlip,τread,preEq,?_⟩,fixval,corrEntry,recur.1,recur.2.1,recur.2.2.1,recur.2.2.2,
    fun p ps q qs same=>⟨md p ps q qs same,scd p ps q qs same⟩,?_,?_⟩
  · intro z
    obtain ⟨a,b,c,d,e,f,g,j,k,l,n⟩ := prevj z
    exact ⟨a,b,c,d,e,f,g,j,k,l,n,
      (shift z).1.trans_eq (by ring),(shift z).2.trans_eq (by ring)⟩
  · intro z
    exact ⟨so z,sco z,fibre z,(fibre z).trans ((mul_le_mul_of_nonneg_left (fixval z).1
      (show 0≤Cfibre*h by positivity)).trans_eq (by ring))⟩
  · intro z
    have phys := (physical_corrected_fixed_graph_first_jet φ νp.le (jet18 z)).mono le_rfl
      (le_of_eq (by ring : r^2*(C18*h^3*r^2)=C18*h^3*r^4))
    refine ⟨jet18 z,phys,phys.congr_eventuallyEq (Eventually.of_forall fun u=>?_)⟩
    rw [(refs w).2.1]
    dsimp [liftHeight,Sc,correctedReferenceGraph]
    ring

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
