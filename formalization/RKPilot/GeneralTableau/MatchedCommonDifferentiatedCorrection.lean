module
public import RKPilot.GeneralTableau.MatchedCommonCorrectedSlopeRecurrence
import all RKPilot.GeneralTableau.MatchedCommonCompletionField
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport

/-! R16: sharp differentiated actual normal transport for the R15
corrected candidate. The full first jet is bounded without a
spurious additional radius factor, and the exact missing cubic
derivative and same-input fibre variation are exposed. The
fixed-graph comparison retains a positive order-h deficit. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction MeasureTheory
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def ActualAmbientDifferentiatedCorrection {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ H₀≥H, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0, ∃ Cd>0, ∃ Av>0, ∃ Aj>0,
    ∃ Mv>0, ∃ MR≥0, ∃ MC≥(1:ℝ), ∃ Cres>0, ∃ Ccorr>0,
    ∃ Ct>0,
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
                  (1+r^2*D*h*(B+1))*‖fderiv ℝ res (numericalGraphBase P Sc z)‖) ∧
            (∀ z, |S z-Sc z|≤Ccorr*h^3*r^2 ∧
              |(liftHeight φ (r^2) z.1 (S z)).2-(liftHeight φ (r^2) z.1 (Sc z)).2|≤Ccorr*h^3*r^4) ∧
            (∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
              |(liftHeight φ (r^2) x (S (x,L))).2-f.m w x L-h^2*r^4*V w (x,L)|≤Ccorr*h^3*r^4) ∧
            let β := 1-r^2*D*h*(B+1)
            let q := 1-min old.κ (7*U.δ/8)*h/2
            let Err := fun z=>S z-Sc z
            let pre := fun s=>relativeNormalOutput Sc P (s,Sc s)
            0≤q ∧ q<β ∧ min old.κ (7*U.δ/8)*h/4≤β-q ∧
            ∀ z, β*‖fderiv ℝ Err z‖≤q*‖fderiv ℝ Err (σ z)‖+
              ‖fderiv ℝ pre (σ z)‖+(B+1)*correctedFibreDerivativeVariation P S Sc (σ z)

set_option maxHeartbeats 8000000 in
/-- Retain the same R15 corrected candidate, its actual inverse, and
the same R14 fixed graph. The transport first jet closes with
h⁴ν; the exact remaining derivative of the cubic defect and
the actual differentiated fixed-graph recurrence are certified
separately, without claiming the sharp full derivative estimate. -/
theorem theorem_a_ii_ambient_differentiated_correction {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientDifferentiatedCorrection (ρ:=ρ) F := by
  classical
  unfold ActualAmbientDifferentiatedCorrection
  have parent := theorem_a_ii_ambient_corrected_fixed_graph hΩ F
  unfold ActualAmbientCorrectedGraph at parent
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,U,φ,d,dp,old,m,mp,ms,buf,sat,valid,valid',crit,region,graph,lo,hi,curve,satsame,select⟩ := parent
  let lam := min old.κ (7*U.δ/8)/2
  have δp := valid.1
  have lamp : 0<lam := half_pos (lt_min old.κ_pos (by positivity))
  let M := old.κ+5*U.δ
  have Mp : 0<M := add_pos old.κ_pos (by positivity)
  let L := B+1
  have L1 : 1≤L := by dsimp [L]; linarith
  have L0 := zero_le_one.trans L1
  have Lp := zero_lt_one.trans_le L1
  have coeff (w : Wing) := uniform_completed_normal_coefficients valid old (buf w) Bp.le
  choose η ηp Mbase Mbase1 Mc Mc1 cb using coeff
  let η₀ := min (η .attracting) (η .repelling)
  have η₀p : 0<η₀ := lt_min (ηp _) (ηp _)
  have ηle (w : Wing) : η₀≤η w := by cases w <;> first | exact min_le_left .. | exact min_le_right ..
  let Mnorm := max (Mc .attracting) (Mc .repelling)
  have Mnorm1 : 1≤Mnorm := (Mc1 _).trans (le_max_left ..)
  have Mnorm0 := zero_le_one.trans Mnorm1
  have Mnormle (w : Wing) : Mc w≤Mnorm := by cases w <;> first | exact le_max_left .. | exact le_max_right ..
  have cut (w : Wing) : ∃ Q≥1, boundedJointJet 1 Q (buf w).χ₁ := by
    obtain ⟨Q,Q1,q⟩ := masked_joint_jet (n:=1)
      (isCompact_Icc.prod isCompact_Icc : IsCompact (chartRectangle U))
      (fun z nz=>(buf w).support₁ z nz |>.2) (f:=fun _=>1)
      (by simpa using (buf w).smooth₁)
    exact ⟨Q,Q1,by simpa only [mul_one] using q⟩
  choose Q Q1 cutBound using cut
  let QC := max (Q .attracting) (Q .repelling)
  have QC1 : 1≤QC := (Q1 _).trans (le_max_left ..)
  have QC0 := zero_le_one.trans QC1
  have QCle (w : Wing) : Q w≤QC := by cases w <;> first | exact le_max_left .. | exact le_max_right ..
  let Ct := correctedTargetTransportBudget Mv MR Mnorm QC L K D Cd
  have Ctp : 0<Ct := by
    unfold Ct correctedTargetTransportBudget correctedNormalTimeBudget correctedNormalRateBudget
      correctedNormalCrossBudget correctedNormalJetBudget
    positivity
  let R' := min R (min 1 (min η₀ (lam/(4*D*L))))
  have R'p : 0<R' := lt_min Rp (lt_min zero_lt_one (lt_min η₀p (by positivity)))
  let H' := min H (min 1 (min (1/lam) (min (1/M) (lam/(2*(3*K^2+Cd))))))
  have H'p : 0<H' := lt_min Hp (lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have facesH : H'≤H ∧ H'≤1 ∧ H'≤1/lam ∧ H'≤1/M ∧ H'≤lam/(2*(3*K^2+Cd)) := by
    have z : H'≤H' := le_rfl
    simpa only [H',le_min_iff] using z
  refine ⟨R',R'p,H',H'p,H₀,facesH.1.trans H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,U,φ,d,dp,old,m,mp,ms,buf,sat,valid,valid',crit,region,graph,lo,hi,curve,satsame,?_⟩
  intro r hr
  have rp := hr.1
  have r1 : r≤1 := hr.2.trans ((min_le_right ..).trans (min_le_left ..))
  have ν1 : r^2≤1 := pow_le_one₀ rp.le r1
  have νr : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have rR : r∈Ioc 0 R := ⟨rp,hr.2.trans (min_le_left ..)⟩
  have hn (w : Wing) : r^2∈Icc 0 (η w) :=
    ⟨sq_nonneg r,νr.trans (hr.2.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_left ..).trans (ηle w)))))⟩
  have radiusSmall : r^2*D*L≤lam/4 := by
    have f : r≤lam/(4*D*L) := hr.2.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
    have a := (le_div_iff₀ (show 0<4*D*L by positivity)).mp f
    have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right νr Dp.le) L0
    nlinarith only [a,b]
  obtain ⟨Sf,f,refg,g,hflow,henh,refs,selected⟩ := select r rR
  have ref (w : Wing) := (refs w).2.2.1
  have flow (w : Wing) := (refs w).2.2.2.2.1
  have tangent (w : Wing) (z : Plane) (nz : (buf w).χ₁ z≠0) :=
    canonical_reference_buffer_tangent valid rp curve (ref w) ((old.cut w).plateau z ((buf w).support₁ z nz).1)
  have cs (w : Wing) := (cb w).2.2 (r^2) (hn w) (Sf w) (ref w).joint
  have cj (w : Wing) : boundedJointJet 5 Mnorm (completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)) :=
    jet_mono' (cs w).2.1 le_rfl (Mnormle w)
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
  let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented T w)) (Cubic.beta (oriented T w)) (buf w).χ₀ (Sf w)
  have hp := hh.1
  have hH : h∈Ioc 0 H := ⟨hp,hh.2.trans facesH.1⟩
  have hH₀ : h∈Icc 0 H₀ := ⟨hp.le,hH.2.trans H₀H⟩
  have h1 : h≤1 := hh.2.trans facesH.2.1
  have timeLam : h*lam≤1 := (le_div_iff₀ lamp).mp (hh.2.trans facesH.2.2.1)
  have timeSmall : h*M≤1 := (le_div_iff₀ Mp).mp (hh.2.trans facesH.2.2.2.1)
  have gapTime : h*(3*K^2+Cd)≤lam/2 := by
    have a := (le_div_iff₀ (show 0<2*(3*K^2+Cd) by positivity)).mp (hh.2.trans facesH.2.2.2.2)
    nlinarith only [a]
  obtain ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,Sentry,scr,scs,scl,cand,fixval,corrEntry⟩ := maps h hH w
  obtain ⟨τ,left,right,τreg,τlip,τread⟩ := cand
  have refReg : ContDiff ℝ 1 (Sf w) := (ref w).joint.1.of_le (by decide)
  have rjet : boundedJointJet 5 MR R3 := (Vbounded w).1
  have vjet : boundedJointJet 4 Mv (V w) := (Vbounded w).2.1
  have tj := differentiated_corrected_target_transport (sq_nonneg r) ν1 (Hp.trans_le H₀H) hH₀ h1
    (zero_le_one.trans K1) Mvp.le MR0 Mnorm0 QC0 L1 lamp.le Dp.le Cdp.le refReg (ref w).strip
    vjet rjet (jet_mono' (cutBound w) le_rfl (QCle w)) (cj w) (cs w).2.2 (tangent w) (Vlaw w) (flow w)
    scr scs scl right τreg τlip (fun p hv=>(mapjets p hv).2.1) (fun p ps=>(defect p ps).2.1)
  have dj := ambient_relative_normal_defect_jets Bp.le ν1 (Hp.trans_le H₀H) hH₀ Cdp.le (ref w).joint (ref w).strip
    (flow w).short (fun p hv=>(mapjets p hv).1) (fun p ps=>⟨(defect p ps).1,(defect p ps).2.1⟩)
  have dj' := corrected_target_cubic_defect_first_jet L1 (sq_nonneg r) hp.le scr scs scl τreg τlip dj rjet
  have boundary := corrected_target_residual_derivative_boundary right tj dj'
  let k := r^2*D*h
  let β := 1-k*L
  let q := 1-lam*h
  have k0 : 0≤k := by positivity
  have qEq : q=1-min old.κ (7*U.δ/8)*h/2 := by dsimp [q,lam]; ring
  have q0 : 0≤q := qEq ▸ rate.1
  have qgap : lam*h/2≤β-q := by
    have b := mul_le_mul_of_nonneg_right radiusSmall hp.le
    dsimp [β,q,k]
    nlinarith only [b,mul_nonneg lamp.le hp.le]
  have qlt : q<β := by linarith only [qgap,mul_pos lamp hp]
  have βp : 0<β := q0.trans_lt qlt
  have ss := Sdata.2.1.2.2.1
  have sl := Sdata.2.1.2.2.2
  have sr := Sdata.2.2.1.1
  have σright := Sdata.2.2.2.2.1
  have σreg := Sdata.2.2.2.2.2.1
  have back := Sdata.2.2.2.2.2.2.2.2.1
  have hv (p : State) (ps : p∈normalStrip (Sf w)) : |p.2|≤old.strip+1 := by
    have a := abs_add_le (p.2-Sf w p.1) (Sf w p.1)
    rw [sub_add_cancel] at a
    have b : |p.2-Sf w p.1|≤1 := ps
    linarith only [a,b,(ref w).strip p.1]
  have regP (p : State) (ps : p∈normalStrip (Sf w)) : DifferentiableAt ℝ P p := by
    have r := ((mapjets p ((hv p ps).trans_lt (by linarith))).1.regular.add (contDiffAt_id (x:=p)))
    exact (r.congr_of_eventuallyEq (Eventually.of_forall fun u=>show P u=P u-u+u by abel)).differentiableAt (by decide)
  have lower := numerical_inverse_sharp_bound k0 L1 (fun z=>hv (z,S z) (ss z)) sl σright (fun p h=> (mapjets p h).2.1)
  have il : LipschitzWith ⟨1/β,by positivity⟩ σ := LipschitzWith.of_dist_le_mul fun z u=>by
    rw [dist_eq_norm,dist_eq_norm]
    change ‖σ z-σ u‖≤(1/β)*‖z-u‖
    rw [div_mul_eq_mul_div,one_mul]
    exact (le_div_iff₀ βp).mpr (by rw [mul_comm]; exact lower z u)
  have inv (z : Plane) : β*‖fderiv ℝ σ z‖≤1 := by
    calc _≤β*(1/β) := mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ il) βp.le
      _=_ := by field_simp
  have col (p : State) (ps : p∈normalStrip (Sf w)) : |(verticalColumn P p).2|≤1-3*lam*h/2 := by
    have h' : |p.2|<old.strip+2 := (hv p ps).trans_lt (by linarith)
    have j := numerical_vertical_column_consistency (Hp.trans_le H₀H) hH₀
      (flow w).short (defect p ps).1 (mapjets p h').2.1
    rw [ambient_vertical_column (ref w).joint (buf w).smooth₁ (satsame w) (tangent w) h'] at j
    let a := completedVerticalCoefficient w old.κ (buf w).χ₁ p.1
    have ab := completed_vertical_coefficient_bounds valid old (buf w) p.1
    have low : -M≤a := ab.1
    have high : a≤-2*lam := by dsimp [a,lam]; linarith only [ab.2]
    have affine : 0≤1+h*a := by nlinarith only [mul_le_mul_of_nonneg_left low hp.le,timeSmall]
    have er : 3*K^2*h^2+Cd*h^3≤lam*h/2 := by
      nlinarith only [mul_le_mul_of_nonneg_right h1 (show 0≤Cd*h^2 by positivity),mul_le_mul_of_nonneg_right gapTime hp.le]
    have b := abs_add_le ((verticalColumn P p).2-(1+h*a)) (1+h*a)
    rw [sub_add_cancel,abs_of_nonneg affine] at b
    have bd : |(verticalColumn P p).2-(1+h*a)|≤3*K^2*h^2+Cd*h^3 := j.1
    nlinarith only [b,bd,er,mul_le_mul_of_nonneg_left high hp.le]
  have sclLip : LipschitzWith ⟨L,L0⟩ Sc := LipschitzWith.of_dist_le_mul fun z u=>by
    rw [Real.dist_eq,dist_eq_norm]; exact scl z u
  have vcol (z : Plane) : |fderiv ℝ (relativeNormalOutput Sc P) (z,S z) verticalUnit|≤q := by
    let p : State := (z,S z)
    have h' : |p.2|<old.strip+2 := (hv p (ss z)).trans_lt (by linarith)
    have b := corrected_normal_vertical_column L0 (regP p (ss z)) scr
      (norm_fderiv_le_of_lipschitz ℝ sclLip) (col p (ss z))
      (numerical_vertical_base_column_bound (regP p (ss z)) (mapjets p h').2.1)
    have a := mul_le_mul_of_nonneg_right radiusSmall hp.le
    dsimp [q]
    refine b.trans ?_
    nlinarith only [a,mul_nonneg lamp.le hp.le]
  have recur := actual_corrected_slope_recurrence L1 βp sr scr scl
    (fun z=>regP (z,S z) (ss z)) (fun z=>regP (z,Sc z) (scs z)) σreg inv back vcol
  have gap' : min old.κ (7*U.δ/8)*h/4≤β-q := by
    have a := qgap
    dsimp [lam] at a
    linarith only [a]
  refine ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,Sentry,scr,scs,scl,
    ⟨τ,left,right,τreg,τlip,τread,corrected_prealigned_residual_readback left,?_⟩,fixval,corrEntry,?_⟩
  · intro z
    exact ⟨tj z,boundary.1 z,physical_corrected_residual_first_jet φ (sq_nonneg r) (boundary.1 z),
      (boundary.2 z).1,(boundary.2 z).2,
      corrected_prealigned_derivative_bound L1 scr scl left (mapjets (z,Sc z) ((hv (z,Sc z) (scs z)).trans_lt (by linarith))).2.1
        ((boundary.1 (numericalGraphBase P Sc z)).regular.differentiableAt (by decide))⟩
  · rw [←qEq]
    exact ⟨q0,qlt,gap',recur⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
