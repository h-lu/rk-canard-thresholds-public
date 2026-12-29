module
public import RKPilot.GeneralTableau.MatchedCommonDetuningRoomReference
public import RKPilot.GeneralTableau.MatchedCommonFirstJetCone
import all RKPilot.GeneralTableau.MatchedCommonFirstJetCone
public import RKPilot.GeneralTableau.MatchedCommonRelativeFirstJetCone
import all RKPilot.GeneralTableau.MatchedCommonCompletionField
import all RKPilot.GeneralTableau.MatchedCommonCubicSource
import all RKPilot.GeneralTableau.MatchedCollarCoefficient
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport
public import RKPilot.GeneralTableau.MatchedCommonInvariantGraph
import all RKPilot.GeneralTableau.MatchedCommonInvariantGraph
public import RKPilot.GeneralTableau.MatchedCommonC1FixedPoint
import all RKPilot.GeneralTableau.MatchedCommonAmbientField
public import RKPilot.GeneralTableau.MatchedCommonCorrectedGraph
import all RKPilot.GeneralTableau.MatchedCommonCorrectedGraph
public import RKPilot.GeneralTableau.MatchedCommonCorrectedFixedPoint
public import RKPilot.GeneralTableau.MatchedCommonDifferentiatedCorrection
import all RKPilot.GeneralTableau.MatchedCommonDifferentiatedCorrection
public import RKPilot.GeneralTableau.MatchedCommonCorrectedSlopeRecurrence
public import RKPilot.GeneralTableau.MatchedCommonDifferentiatedCubicDefect
import all RKPilot.GeneralTableau.MatchedCommonDifferentiatedCubicDefect
public import RKPilot.GeneralTableau.MatchedCommonWeightedCubicActual
public import RKPilot.GeneralTableau.MatchedCommonCorrectedFixedGraphSlope
import all RKPilot.GeneralTableau.MatchedCommonCorrectedFixedGraphSlope
public import RKPilot.GeneralTableau.MatchedCommonCorrectedSlopeAbsorption

/-! R40. Generated, exact proof-source replay of the named accepted
construction stages, with the original detuning-window field carried
through their existential tuples. No local analytic lemma is replaced.
See generate-matched-common-detuning-room.py for the complete transform. -/
@[expose] public section

/-! Retained construction: MatchedCommonFirstJetCone. -/
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

def ActualAmbientFirstJetConeWithRoom {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ H₀≥H, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0, ∃ Cd>0, ∃ Av>0, ∃ Aj>0,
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
          ∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
            x∈collarFirstEntry U' w r h ∧
            ∀ v, ((x,L),v)∈normalStrip (Sf w) → P ((x,L),v)=RK ((x,L),v)

set_option maxHeartbeats 5500000 in
/-- Uniform invariant reference-normal first-jet cone for the actual
R12 numerical completion on both wings. The value bound is O(h²ν)
and the first derivative bound O(h²); the original slope budget
B+1 and all physical entry agreements remain unchanged. -/
theorem theorem_a_ii_ambient_first_jet_cone_with_room {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientFirstJetConeWithRoom (ρ:=ρ) F := by
  classical
  unfold ActualAmbientFirstJetConeWithRoom
  have parent := theorem_a_ii_ambient_secant_contraction_with_room hΩ F
  unfold ActualAmbientSecantContractionWithRoom at parent
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,
    U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,select⟩ := parent
  let lam := min old.κ (7*U.δ/8)/2
  have δp := valid.1
  have lamp : 0<lam := half_pos (lt_min old.κ_pos (by positivity))
  have coeff (w : Wing) := uniform_completed_normal_coefficients valid old (buf w) Bp.le
  choose η ηp M M1 Mc Mc1 cb using coeff
  let η₀ := min (η .attracting) (η .repelling)
  have η₀p : 0<η₀ := lt_min (ηp _) (ηp _)
  have ηle (w : Wing) : η₀≤η w := by cases w <;> first | exact min_le_left .. | exact min_le_right ..
  let MC := max (Mc .attracting) (Mc .repelling)
  have MC1 : 1≤MC := (Mc1 _).trans (le_max_left ..)
  have MC0 := zero_le_one.trans MC1
  have MCle (w : Wing) : Mc w≤MC := by cases w <;> first | exact le_max_left .. | exact le_max_right ..
  obtain ⟨Bt,Bt1,tables⟩ := family_cubic_bounds F
  let α := Bt^3+1
  have α0 : 0≤α := by positivity
  have jr (w : Wing) := uniform_common_cubic_source (buf w) Bp.le α0
  choose Mr Mr0 jrBound using jr
  let MR := max (Mr .attracting) (Mr .repelling)
  have MR0 : 0≤MR := (Mr0 _).trans (le_max_left ..)
  have Mrle (w : Wing) : Mr w≤MR := by cases w <;> first | exact le_max_left .. | exact le_max_right ..
  let Cref := MR+Cr
  have Crefp : 0<Cref := add_pos_of_nonneg_of_pos MR0 Crp
  let L := B+1
  have Lp : 0<L := by positivity
  let N := (1+3*B)*Cd
  let Av := 1+Cref/lam
  have Av1 : 1≤Av := by dsimp [Av]; linarith only [div_nonneg Crefp.le lamp.le]
  have Avp : 0<Av := zero_lt_one.trans_le Av1
  let G := 2*MC*L*Av+N*L
  have G0 : 0≤G := by positivity
  let Aj := 1+4*G/lam
  have Aj1 : 1≤Aj := by dsimp [Aj]; linarith only [div_nonneg (show 0≤4*G by positivity) lamp.le]
  have Ajp : 0<Aj := zero_lt_one.trans_le Aj1
  have valueBudget : Cref≤lam*Av := by
    have e : lam*(Cref/lam)=Cref := by field_simp [ne_of_gt lamp]
    dsimp [Av]
    nlinarith only [e,lamp.le]
  have slopeBudget : 2*MC*L*Av+N*L≤lam*Aj/4 := by
    have e : lam*(4*G/lam)=4*G := by field_simp [ne_of_gt lamp]
    change G≤lam*(1+4*G/lam)/4
    nlinarith only [e,lamp.le]
  let R' := min R (min 1 (min η₀ (lam/(8*D*L))))
  have R'p : 0<R' := lt_min Rp (lt_min zero_lt_one (lt_min η₀p (by positivity)))
  let H' := min H (min 1 (min (1/lam) (min (1/Av) (1/Aj))))
  have H'p : 0<H' := lt_min Hp (lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have facesH : H'≤H ∧ H'≤1 ∧ H'≤1/lam ∧ H'≤1/Av ∧ H'≤1/Aj := by
    have z : H'≤H' := le_rfl
    simpa only [H',le_min_iff] using z
  refine ⟨R',R'p,H',H'p,H₀,facesH.1.trans H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,
    Av,Avp,Aj,Ajp,U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,?_⟩
  intro r hr
  have rp := hr.1
  have r1 : r≤1 := hr.2.trans ((min_le_right ..).trans (min_le_left ..))
  have ν1 : r^2≤1 := pow_le_one₀ rp.le r1
  have νr : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have rR : r∈Ioc 0 R := ⟨rp,hr.2.trans (min_le_left ..)⟩
  have hn (w : Wing) : r^2∈Icc 0 (η w) :=
    ⟨sq_nonneg r,νr.trans (hr.2.trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_left ..).trans (ηle w)))))⟩
  have radiusSmall : r^2*D*L≤lam/8 := by
    have face : r≤lam/(8*D*L) := hr.2.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
    have e := (le_div_iff₀ (by positivity : 0<8*D*L)).mp face
    have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right νr Dp.le) Lp.le
    nlinarith only [e,b]
  obtain ⟨Sf,f,refg,g,hflow,henh,refs,selected⟩ := select r rR
  have ref (w : Wing) := (refs w).2.2.1
  have flow (w : Wing) := (refs w).2.2.2.2.1
  have cs (w : Wing) := (cb w).2.2 (r^2) (hn w) (Sf w) (ref w).joint
  have cj (w : Wing) : boundedJointJet 5 MC (completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)) :=
    jet_mono' (cs w).2.1 le_rfl (MCle w)
  refine ⟨Sf,f,refg,g,hflow,henh,refs,?_⟩
  intro θ
  obtain ⟨V,Vlaw,maps⟩ := selected θ
  refine ⟨V,Vlaw,?_⟩
  let T := F.atParam θ
  obtain ⟨ord₀,row₀,wt₀,ord₁,row₁,wt₁,ea,eb,ca,cb'⟩ := tables θ
  have ca' (w : Wing) : |Cubic.alpha (oriented T w)|≤α := by
    cases w
    · exact ca
    · change |Cubic.alpha (inverseTable (F.atParam θ))|≤α
      rw [ea]; exact ca
  have cb'' (w : Wing) : |Cubic.beta (oriented T w)|≤α := by
    cases w
    · exact cb'
    · change |Cubic.beta (inverseTable (F.atParam θ))|≤α
      rw [eb]; exact cb'
  let R3 := fun w => commonCubicSource w (r^2) (Cubic.alpha (oriented T w)) (Cubic.beta (oriented T w)) (buf w).χ₀ (Sf w)
  have source (w : Wing) : boundedJointJet 5 MR (R3 w) :=
    jet_mono' (jrBound w (r^2) ⟨sq_nonneg r,ν1⟩ _ _ (ca' w) (cb'' w) _ (ref w).joint) le_rfl (Mrle w)
  intro h hh w
  let RK := originalMap T (canonicalDatum ρ) φ w d (r^2) h
  let time := fun p=>g w p h
  let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
  have hp := hh.1
  have hH : h∈Ioc 0 H := ⟨hp,hh.2.trans facesH.1⟩
  have hH₀ : h∈Ioc 0 H₀ := ⟨hp,hH.2.trans H₀H⟩
  have h1 : h≤1 := hh.2.trans facesH.2.1
  have hsq : h^2≤h := by nlinarith only [mul_le_mul_of_nonneg_right h1 hp.le]
  have timeSmall : lam*h≤1 := by
    have e := (le_div_iff₀ lamp).mp (hh.2.trans facesH.2.2.1)
    linarith only [e]
  have vSmall : Av*h^2*r^2≤1 := by
    have e := (le_div_iff₀ Avp).mp (hh.2.trans facesH.2.2.2.1)
    have b := mul_le_mul_of_nonneg_left hsq Avp.le
    have a := mul_le_mul_of_nonneg_left ν1 (by positivity : 0≤Av*h^2)
    nlinarith only [e,b,a]
  have jSmall : Aj*h^2≤1 := by
    have e := (le_div_iff₀ Ajp).mp (hh.2.trans facesH.2.2.2.2)
    have b := mul_le_mul_of_nonneg_left hsq Ajp.le
    nlinarith only [e,b]
  obtain ⟨mapjets,defect,mult,rate,sec,margins,align,refvalue,target,entry⟩ := maps h hH w
  have inverse (S : Plane→ℝ) (sr : ContDiff ℝ 1 S)
      (ss : ∀ z, (z,S z)∈normalStrip (Sf w)) (sl : ∀ z u, |S z-S u|≤L*‖z-u‖) :
      ∃ σ : Plane→Plane,
        Function.LeftInverse σ (numericalGraphBase P S) ∧ Function.RightInverse σ (numericalGraphBase P S) ∧
        (∀ z u, ‖σ z-σ u‖≤2*‖z-u‖) ∧ ∀ z, DifferentiableAt ℝ σ z := by
    obtain ⟨σ,sl',sr',lip,law⟩ := mult S sr ss sl
    exact ⟨σ,sl',sr',lip,fun z=>(law z).1⟩
  have refValue : ∃ σf : Plane→Plane, Function.LeftInverse σf (numericalGraphBase P (Sf w)) ∧
      Function.RightInverse σf (numericalGraphBase P (Sf w)) ∧
      ∀ z, |numericalGraphHeight P (Sf w) σf z-Sf w z|≤Cref*h^3*r^2 := by
    obtain ⟨σf,sl,sr,law⟩ := target
    refine ⟨σf,sl,sr,?_⟩
    intro z
    let v := numericalGraphHeight P (Sf w) σf z
    have e : |v-Sf w z-h^3*r^2*R3 w z|≤Cr*h^4*r^2 := (law z).1
    have rb : |R3 w z|≤MR := by
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using (source w).2 z 0 (by decide)
    have b := abs_add_le (v-Sf w z-h^3*r^2*R3 w z) (h^3*r^2*R3 w z)
    rw [sub_add_cancel,abs_mul,abs_of_nonneg (show 0≤h^3*r^2 by positivity)] at b
    have bound := mul_le_mul_of_nonneg_left rb (show 0≤h^3*r^2 by positivity)
    have rem := mul_le_mul_of_nonneg_right h1 (show 0≤Cr*h^3*r^2 by positivity)
    change |v-Sf w z|≤Cref*h^3*r^2
    dsimp [Cref]
    nlinarith only [b,e,bound,rem]
  have sec' : NumericalInterpolationSecant P (Sf w) L (r^2*D*h) (1-lam*h) := by
    rw [show 1-lam*h=1-min old.κ (7*U.δ/8)*h/2 by dsimp [lam]; ring]
    exact sec
  have cone : NumericalFirstJetConeInvariance P (Sf w) (r^2) h Av Aj B D :=
    numerical_relative_first_jet_cone (sq_nonneg r) ν1 (Hp.trans_le H₀H) hH₀ Bp.le Dp.le Cdp.le MC0 lamp
      Avp.le Ajp.le vSmall jSmall timeSmall radiusSmall valueBudget slopeBudget (ref w).joint (ref w).strip
      (flow w) (cj w) (cs w).2.2
      (fun p hv=>⟨(mapjets p hv).1,(mapjets p hv).2.1⟩)
      (fun p ps=>⟨(defect p ps).1,(defect p ps).2.1⟩)
      inverse sec' refValue
  exact ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

/-! Retained construction: MatchedCommonInvariantGraph. -/
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction
open scoped Topology ContDiff BigOperators
noncomputable section

def ActualAmbientC1FixedGraphWithRoom {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ H₀≥H, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0, ∃ Cd>0, ∃ Av>0, ∃ Aj>0,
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
            ∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
              let p : State := ((x,L),S (x,L))
              RK p=P p ∧ (RK p).2=S (RK p).1 ∧ (RK p).1.2=L ∧
              RK p=scaledDividedMap (oriented (F.atParam θ) w) (r^2) (w.sign*h) p ∧
              branch (oriented (F.atParam θ) w) (vector J (r^2) (r^2*L)) U'.stageRegion
                w.sign h (chartInput φ (r^2) p.2 p.1)
                (chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1) ∧
              chartOutput (oriented (F.atParam θ) w) J φ d (r^2) (w.sign*h) p.2 p.1=
                liftHeight φ (r^2) (RK p).1.1 (S (RK p).1) ∧
              |(liftHeight φ (r^2) x (S (x,L))).2-f.m w x L|≤Av*h^2*r^4

set_option maxHeartbeats 5200000 in
/-- On both actual numerical wings, the same completed map of R13
has a C¹ fixed graph in the original relative first-jet cone.
Existence, regularity, and entry readback are all for this graph,
with no change of physical branch or geometry. -/
theorem theorem_a_ii_ambient_c1_fixed_graph_with_room {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientC1FixedGraphWithRoom (ρ:=ρ) F := by
  classical
  unfold ActualAmbientC1FixedGraphWithRoom
  have parent := theorem_a_ii_ambient_first_jet_cone_with_room hΩ F
  unfold ActualAmbientFirstJetConeWithRoom at parent
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,select⟩ := parent
  let lam := min old.κ (7*U.δ/8)
  have δp := valid.1
  have lamp : 0<lam := lt_min old.κ_pos (by positivity)
  let M := old.κ+5*U.δ
  have Mp : 0<M := add_pos old.κ_pos (by positivity)
  let L := B+1
  have L1 : 1≤L := by dsimp [L]; linarith
  let ℓ := 1+L+4*D/lam
  have Lℓ : L≤ℓ := by dsimp [ℓ]; linarith only [div_nonneg (show 0≤4*D by positivity) lamp.le]
  have ℓp : 0<ℓ := zero_lt_one.trans_le (L1.trans Lℓ)
  have slopeBudget : D≤lam*ℓ/4 := by
    have e : lam*(4*D/lam)=4*D := by field_simp
    dsimp [ℓ]
    nlinarith only [e,lamp.le,mul_nonneg lamp.le (zero_le_one.trans L1)]
  let R' := min R (min 1 (lam/(16*D*(1+ℓ))))
  have R'p : 0<R' := lt_min Rp (lt_min zero_lt_one (by positivity))
  let H' := min H (min 1 (min (1/lam) (min (1/M) (lam/(4*(3*K^2+Cd))))))
  have H'p : 0<H' := lt_min Hp (lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have facesH : H'≤H ∧ H'≤1 ∧ H'≤1/lam ∧ H'≤1/M ∧ H'≤lam/(4*(3*K^2+Cd)) := by
    have z : H'≤H' := le_rfl
    simpa only [H',le_min_iff] using z
  refine ⟨R',R'p,H',H'p,H₀,facesH.1.trans H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,
    Av,Avp,Aj,Ajp,U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,?_⟩
  intro r hr
  have rp := hr.1
  have r1 : r≤1 := hr.2.trans ((min_le_right ..).trans (min_le_left ..))
  have νr : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have rR : r∈Ioc 0 R := ⟨rp,hr.2.trans (min_le_left ..)⟩
  have radiusSmall : r^2*D*(1+ℓ)≤lam/16 := by
    have face : r≤lam/(16*D*(1+ℓ)) := hr.2.trans ((min_le_right ..).trans (min_le_right ..))
    have e := (le_div_iff₀ (show 0<16*D*(1+ℓ) by positivity)).mp face
    have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right νr Dp.le) (show 0≤1+ℓ by positivity)
    nlinarith only [e,b]
  obtain ⟨Sf,f,refg,g,hflow,henh,refs,selected⟩ := select r rR
  have ref (w : Wing) := (refs w).2.2.1
  have flow (w : Wing) := (refs w).2.2.2.2.1
  have tangent (w : Wing) (z : Plane) (nz : (buf w).χ₁ z≠0) :=
    canonical_reference_buffer_tangent valid rp curve (ref w) ((old.cut w).plateau z ((buf w).support₁ z nz).1)
  refine ⟨Sf,f,refg,g,hflow,henh,refs,?_⟩
  intro θ
  obtain ⟨V,Vlaw,maps⟩ := selected θ
  refine ⟨V,Vlaw,?_⟩
  intro h hh w
  let RK := originalMap (F.atParam θ) (canonicalDatum ρ) φ w d (r^2) h
  let time := fun p=>g w p h
  let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
  have hp := hh.1
  have hH : h∈Ioc 0 H := ⟨hp,hh.2.trans facesH.1⟩
  have hH₀ : h∈Ioc 0 H₀ := ⟨hp,hH.2.trans H₀H⟩
  have h1 : h≤1 := hh.2.trans facesH.2.1
  have timeLam : h*lam≤1 := (le_div_iff₀ lamp).mp (hh.2.trans facesH.2.2.1)
  have timeSmall : h*M≤1 := (le_div_iff₀ Mp).mp (hh.2.trans facesH.2.2.2.1)
  have gapTime : h*(3*K^2+Cd)≤lam/4 := by
    have e := (le_div_iff₀ (show 0<4*(3*K^2+Cd) by positivity)).mp (hh.2.trans facesH.2.2.2.2)
    nlinarith only [e]
  obtain ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry⟩ := maps h hH w
  let k := r^2*D*h
  let q := 1-lam*h/2
  have k0 : 0≤k := by positivity
  have q0 : 0≤q := rate.1
  have q1 : q<1 := rate.2
  have kBound : k*(1+ℓ)≤lam*h/16 := by
    have e := mul_le_mul_of_nonneg_right radiusSmall hp.le
    dsimp [k]
    nlinarith only [e]
  have klBound : ℓ*k≤lam*h/16 := by
    nlinarith only [kBound,k0]
  have kLBound : k*L≤lam*h/16 := (mul_le_mul_of_nonneg_left Lℓ k0).trans (by simpa only [mul_comm] using klBound)
  have small : k*L≤1/2 := by nlinarith only [kLBound,timeLam]
  have tcone : D*h+q*ℓ≤ℓ*(1-k*(1+ℓ)) := by
    have e := mul_le_mul_of_nonneg_right slopeBudget hp.le
    have b := mul_le_mul_of_nonneg_left kBound ℓp.le
    dsimp [q]
    nlinarith only [e,b,mul_nonneg (mul_nonneg lamp.le hp.le) ℓp.le]
  have tgap : q+k*(1+ℓ)+ℓ*k<1 := by
    dsimp [q]
    nlinarith only [kBound,klBound,mul_pos lamp hp]
  have dgap : q+ℓ*k<1-k*L := by
    dsimp [q]
    nlinarith only [klBound,kLBound,mul_pos lamp hp]
  have vert (p : State) (ps : p∈normalStrip (Sf w)) : |(verticalColumn P p).2|≤q := by
    have hv : |p.2|<old.strip+2 := by
      have b := abs_add_le (p.2-Sf w p.1) (Sf w p.1)
      rw [sub_add_cancel] at b
      have s : |p.2-Sf w p.1|≤1 := ps
      linarith only [b,s,(ref w).strip p.1]
    have col := numerical_vertical_column_consistency (Hp.trans_le H₀H) ⟨hp.le,hH₀.2⟩
      (flow w).short (defect p ps).1 (mapjets p hv).2.1
    rw [ambient_vertical_column (ref w).joint (buf w).smooth₁ (satsame w) (tangent w) hv] at col
    let a := completedVerticalCoefficient w old.κ (buf w).χ₁ p.1
    have vc : -M≤a ∧ a≤-lam := completed_vertical_coefficient_bounds valid old (buf w) p.1
    have affine : 0≤1+h*a := by
      nlinarith only [mul_le_mul_of_nonneg_left vc.1 hp.le,timeSmall]
    have err : 3*K^2*h^2+Cd*h^3≤lam*h/4 := by
      have e := mul_le_mul_of_nonneg_right h1 (show 0≤Cd*h^2 by positivity)
      have g := mul_le_mul_of_nonneg_right gapTime hp.le
      nlinarith only [e,g]
    have e := abs_add_le ((verticalColumn P p).2-(1+h*a)) (1+h*a)
    rw [sub_add_cancel,abs_of_nonneg affine] at e
    have bd : |(verticalColumn P p).2-(1+h*a)|≤3*K^2*h^2+Cd*h^3 := col.1
    dsimp [q]
    nlinarith only [e,bd,err,mul_le_mul_of_nonneg_left vc.2 hp.le,mul_nonneg lamp.le hp.le]
  have reg : ContDiff ℝ 1 (Sf w) := (ref w).joint.1.of_le (by decide)
  have new := numerical_closed_cone_fixed_graph_c1 (sq_nonneg r) hp.le Dp.le Bp.le Ajp.le q0 q1 small
    q0 Lℓ tcone tgap dgap reg (ref w).strip cone sec
    (fun p hv=>⟨(mapjets p hv).1,(mapjets p hv).2.1⟩) vert
  obtain ⟨S,σ,Sdata⟩ := new
  refine ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,?_⟩
  intro L' hL
  let x := outerCollarEnd U.δ w
  let p : State := ((x,L'),S (x,L'))
  have strip := Sdata.2.1.2.2.1 (x,L')
  have agree : P p=RK p := (entry L' hL).2 (S (x,L')) strip
  have fw := Sdata.2.2.2.2.2.2.2.1 (x,L')
  have fwRK : (RK p).2=S (RK p).1 := by rw [←agree]; exact fw
  have frozen : (RK p).1.2=L' := by rw [←agree]; exact (margins p strip).1
  have core := (physical_entry_in_core (r:=r) (h:=h) valid (buf w) (show L'∈Icc U.Llo U.Lhi from hL) hp).2
  have nz : (buf w).χ₀ p.1≠0 := by
    rw [(buf w).core_one _ core]
    norm_num
  have phys := (margins p strip).2.2.2.2.2 nz
  refine ⟨agree.symm,fwRK,frozen,phys.1,phys.2,?_,?_⟩
  · let out := chartOutput (oriented (F.atParam θ) w) (canonicalDatum ρ) φ d (r^2) (w.sign*h) p.2 p.1
    change out=liftHeight φ (r^2) (RK p).1.1 (S (RK p).1)
    rw [←fwRK]
    apply Prod.ext
    · rfl
    · change out.2=φ out.1+r^2*((out.2-φ out.1)/r^2)
      field_simp
      ring
  · have refHeight : f.m w x L'=φ x+r^2*Sf w (x,L') :=
      congrFun (congrFun (refs w).2.1 x) L'
    rw [refHeight]
    change |(φ x+r^2*S (x,L'))-(φ x+r^2*Sf w (x,L'))|≤Av*h^2*r^4
    rw [show φ x+r^2*S (x,L')-(φ x+r^2*Sf w (x,L'))=r^2*(S (x,L')-Sf w (x,L')) by ring,
      abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left (Sdata.2.1.1 (x,L')) (sq_nonneg r)).trans_eq (by ring)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

/-! Retained construction: MatchedCommonCorrectedGraph. -/
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction MeasureTheory
open scoped Topology ContDiff BigOperators
noncomputable section

def ActualAmbientCorrectedGraphWithRoom {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ H₀≥H, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0, ∃ Cd>0, ∃ Av>0, ∃ Aj>0,
    ∃ Mv>0, ∃ MR≥0, ∃ MC≥(1:ℝ), ∃ Cres>0, ∃ Ccorr>0,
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
              ∀ z,
                ‖τ z-refg w z (-h)‖≤correctedSourceBudget (B+1) D Cd Mv*h^3*r^2 ∧
                |numericalGraphHeight P Sc τ z-Sc z|≤Cres*h^4*r^2) ∧
            (∀ z, |S z-Sc z|≤Ccorr*h^3*r^2 ∧
              |(liftHeight φ (r^2) z.1 (S z)).2-(liftHeight φ (r^2) z.1 (Sc z)).2|≤Ccorr*h^3*r^4) ∧
            ∀ L∈Icc U'.Llo U'.Lhi, let x := outerCollarEnd U.δ w
              |(liftHeight φ (r^2) x (S (x,L))).2-f.m w x L-h^2*r^4*V w (x,L)|≤Ccorr*h^3*r^4

set_option maxHeartbeats 7200000 in
/-- The same actual R14 fixed graph has the corrected divided and
physical value estimates, with the R09 characteristic correction
chosen before the step. Both its residual and its comparison with
the fixed graph use the actual completed numerical map. -/
theorem theorem_a_ii_ambient_corrected_fixed_graph_with_room {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientCorrectedGraphWithRoom (ρ:=ρ) F := by
  classical
  unfold ActualAmbientCorrectedGraphWithRoom
  have parent := theorem_a_ii_ambient_c1_fixed_graph_with_room hΩ F
  unfold ActualAmbientC1FixedGraphWithRoom at parent
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,select⟩ := parent
  let lam := min old.κ (7*U.δ/8)/2
  have δp := valid.1
  have lamp : 0<lam := half_pos (lt_min old.κ_pos (by positivity))
  let Mb := lam/20
  have Mb0 : 0≤Mb := by positivity
  have coeff (w : Wing) := uniform_completed_normal_coefficients valid old (buf w) Bp.le
  choose η ηp M M1 Mc Mc1 cb using coeff
  let η₀ := min (η .attracting) (η .repelling)
  have η₀p : 0<η₀ := lt_min (ηp _) (ηp _)
  have ηle (w : Wing) : η₀≤η w := by cases w <;> first | exact min_le_left .. | exact min_le_right ..
  let MC := max (Mc .attracting) (Mc .repelling)
  have MC1 : 1≤MC := (Mc1 _).trans (le_max_left ..)
  have MC0 := zero_le_one.trans MC1
  have MCle (w : Wing) : Mc w≤MC := by cases w <;> first | exact le_max_left .. | exact le_max_right ..
  obtain ⟨Bt,Bt1,tables⟩ := family_cubic_bounds F
  let α := Bt^3+1
  have α0 : 0≤α := by positivity
  have jr (w : Wing) := uniform_common_cubic_source (buf w) Bp.le α0
  choose Mr Mr0 jrBound using jr
  let MR := max (Mr .attracting) (Mr .repelling)
  have MR0 : 0≤MR := (Mr0 _).trans (le_max_left ..)
  have Mrle (w : Wing) : Mr w≤MR := by cases w <;> first | exact le_max_left .. | exact le_max_right ..
  let Mv := 1+resolventSupBudget lam Mb MC MR
  have Mv1 : 1≤Mv := by dsimp [Mv]; linarith only [resolventSupBudget_nonneg lamp Mb0 MC0 MR0]
  have Mvp := zero_lt_one.trans_le Mv1
  let Cq := MR*(Kref+MC)
  have Cq0 : 0≤Cq := by positivity
  let Cr' := Cr+Cq
  have Cr'p := add_pos_of_pos_of_nonneg Crp Cq0
  let Cres := correctedResidualBudget B D Cd Cr Mv MR MC Cq
  have Cresp : 0<Cres := by
    unfold Cres correctedResidualBudget correctedWeightBudget correctedSourceBudget
    positivity
  let Ccorr := Cres/lam
  have Ccorrp := div_pos Cresp lamp
  let R' := min R (min 1 η₀)
  have R'p : 0<R' := lt_min Rp (lt_min zero_lt_one η₀p)
  let H' := min H (min 1 (1/Mv))
  have H'p : 0<H' := lt_min Hp (lt_min zero_lt_one (by positivity))
  have facesH : H'≤H ∧ H'≤1 ∧ H'≤1/Mv := by
    have z : H'≤H' := le_rfl
    simpa only [H',le_min_iff] using z
  refine ⟨R',R'p,H',H'p,H₀,facesH.1.trans H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr',Cr'p,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,?_⟩
  intro r hr
  have rp := hr.1
  have r1 : r≤1 := hr.2.trans ((min_le_right ..).trans (min_le_left ..))
  have ν1 : r^2≤1 := pow_le_one₀ rp.le r1
  have νr : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have rR : r∈Ioc 0 R := ⟨rp,hr.2.trans (min_le_left ..)⟩
  have hn (w : Wing) : r^2∈Icc 0 (η w) :=
    ⟨sq_nonneg r,νr.trans (hr.2.trans ((min_le_right ..).trans ((min_le_right ..).trans (ηle w))))⟩
  obtain ⟨Sf,f,refg,g,hflow,henh,refs,selected⟩ := select r rR
  have ref (w : Wing) := (refs w).2.2.1
  have paths (w : Wing) := (refs w).2.2.2.1
  have flow (w : Wing) := (refs w).2.2.2.2.1
  have tangent (w : Wing) (z : Plane) (nz : (buf w).χ₁ z≠0) :=
    canonical_reference_buffer_tangent valid rp curve (ref w) ((old.cut w).plateau z ((buf w).support₁ z nz).1)
  have cs (w : Wing) := (cb w).2.2 (r^2) (hn w) (Sf w) (ref w).joint
  have bj (w : Wing) : boundedJointJet 5 Mb (completedBaseSpeed w (r^2) (buf w).χ₁ (Sf w)) := by
    refine jet_mono' (cs w).1 le_rfl ?_
    have e := mul_le_mul_of_nonneg_right (hn w).2 (zero_le_one.trans (M1 w))
    have smallCoef : 5*(η w*M w)≤lam/4 := (cb w).2.1
    dsimp [Mb]
    linarith only [e,smallCoef]
  have cj (w : Wing) : boundedJointJet 5 MC (completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)) :=
    jet_mono' (cs w).2.1 le_rfl (MCle w)
  have normal (w : Wing) : NormalResolventData w (r^2) old.κ H₀ Kref lam Mb MC (buf w).χ₁ (Sf w) (refg w) :=
    normal_resolvent_data (Hp.trans_le H₀H) (zero_le_one.trans Kref1) lamp Mb0 MC0 (by dsimp [Mb]; linarith)
      (tangent w) (paths w) (bj w) (cj w) (cs w).2.2
  refine ⟨Sf,f,refg,g,hflow,henh,refs,?_⟩
  intro θ
  obtain ⟨Vold,_,maps⟩ := selected θ
  let T := F.atParam θ
  obtain ⟨ord₀,row₀,wt₀,ord₁,row₁,wt₁,ea,eb,ca,cb'⟩ := tables θ
  have ca' (w : Wing) : |Cubic.alpha (oriented T w)|≤α := by
    cases w
    · exact ca
    · change |Cubic.alpha (inverseTable (F.atParam θ))|≤α
      rw [ea]; exact ca
  have cb'' (w : Wing) : |Cubic.beta (oriented T w)|≤α := by
    cases w
    · exact cb'
    · change |Cubic.beta (inverseTable (F.atParam θ))|≤α
      rw [eb]; exact cb'
  let R3 := fun w=>commonCubicSource w (r^2) (Cubic.alpha (oriented T w)) (Cubic.beta (oriented T w)) (buf w).χ₀ (Sf w)
  let c := fun w=>completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)
  have source (w : Wing) : boundedJointJet 5 MR (R3 w) :=
    jet_mono' (jrBound w (r^2) ⟨sq_nonneg r,ν1⟩ _ _ (ca' w) (cb'' w) _ (ref w).joint) le_rfl (Mrle w)
  -- R14 exposed the continuous equation but projected out the R09
  -- boundedness certificate of its existential V. Recover the unique
  -- bounded solution on precisely these same coefficients; the cubic
  -- on-reference readback is independent of the parent existential.
  have solved (w : Wing) := (normal w).solve MR MR0 (R3 w) (source w)
  choose V vj law unique quad using solved
  have vjet (w : Wing) : boundedJointJet 4 Mv (V w) :=
    jet_mono' (vj w) le_rfl (by dsimp [Mv]; linarith)
  refine ⟨V,law,fun w=>⟨source w,vjet w,unique w,quad w⟩,?_⟩
  intro h hh w
  let RK := originalMap T (canonicalDatum ρ) φ w d (r^2) h
  let time := fun p=>g w p h
  let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
  let Sc := correctedReferenceGraph (Sf w) (V w) (r^2) h
  have hp := hh.1
  have hH : h∈Ioc 0 H := ⟨hp,hh.2.trans facesH.1⟩
  have hH₀ : h∈Icc 0 H₀ := ⟨hp.le,hH.2.trans H₀H⟩
  have h1 : h≤1 := hh.2.trans facesH.2.1
  have small : r^2*h^2*Mv≤1 := by
    have b := (le_div_iff₀ Mvp).mp (hh.2.trans facesH.2.2)
    have hs := mul_le_mul_of_nonneg_right h1 hp.le
    have e := mul_le_mul_of_nonneg_right hs Mvp.le
    have n := mul_le_mul_of_nonneg_right ν1 (show 0≤h^2*Mv by positivity)
    nlinarith only [b,e,n]
  obtain ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,Sentry⟩ := maps h hH w
  obtain ⟨σf,fleft,fright,ftarget⟩ := target
  have cubic (z : Plane) :
      |relativeNormalOutput (Sf w) P (z,Sf w z)-r^2*h^3*R3 w (P (z,Sf w z)).1|≤Cr*h^4*r^2 := by
    let y := (P (z,Sf w z)).1
    have e : |(P (σf y,Sf w (σf y))).2-Sf w y-h^3*r^2*R3 w y|≤Cr*h^4*r^2 := (ftarget y).1
    have inv : σf y=z := fleft z
    rw [inv] at e
    simpa only [relativeNormalOutput,mul_comm (r^2) (h^3)] using e
  have crle : Cr*h^4*r^2≤Cr'*h^4*r^2 := by
    have e := mul_nonneg Cq0 (show 0≤h^4*r^2 by positivity)
    dsimp [Cr']
    nlinarith only [e]
  have quad' (z : Plane) : |V w z-normalTransport (c w) (refg w) h (V w) z-h*R3 w z|≤Cq*h^2 :=
    (quad w h hH₀ z).2
  have proxy (z : Plane) (v : ℝ)
      (cube : |v-Sf w z-h^3*r^2*R3 w z|≤Cr*h^4*r^2) :
      |v-Sf w z-r^2*h^2*(V w z-normalTransport (c w) (refg w) h (V w) z)|≤Cr'*h^4*r^2 := by
    let a := V w z-normalTransport (c w) (refg w) h (V w) z
    have term : |r^2*h^2*(h*R3 w z-a)|≤Cq*h^4*r^2 := by
      rw [abs_mul,abs_of_nonneg (show 0≤r^2*h^2 by positivity),abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left (quad' z) (show 0≤r^2*h^2 by positivity)).trans_eq (by ring)
    change |v-Sf w z-r^2*h^2*a|≤_
    rw [show v-Sf w z-r^2*h^2*a=(v-Sf w z-h^3*r^2*R3 w z)+r^2*h^2*(h*R3 w z-a) by ring]
    exact (abs_add_le ..).trans ((add_le_add cube term).trans_eq (by unfold Cr'; ring))
  have refvalue' (z : Plane) :
      P (z,Sf w z)=referenceCommonStep T (canonicalDatum ρ) φ w d (r^2) h (buf w).χ₀ (Sf w) (refg w) z ∧
      |(P (z,Sf w z)).2-Sf w (P (z,Sf w z)).1-r^2*h^2*
        (V w (P (z,Sf w z)).1-normalTransport (c w) (refg w) h (V w) (P (z,Sf w z)).1)|≤Cr'*h^4*r^2 :=
    ⟨(refvalue z).1,proxy _ _ (by simpa only [relativeNormalOutput,mul_comm (r^2) (h^3)] using cubic z)⟩
  have target' : ∃ τf : Plane→Plane,
      Function.LeftInverse τf (numericalGraphBase P (Sf w)) ∧
      Function.RightInverse τf (numericalGraphBase P (Sf w)) ∧
      ∀ z : Plane,
        let v := (P (τf z,Sf w (τf z))).2
        let correction := r^2*h^2*(V w z-normalTransport (c w) (refg w) h (V w) z)
        |v-Sf w z-h^3*r^2*R3 w z|≤Cr'*h^4*r^2 ∧
        |v-Sf w z-correction|≤Cr'*h^4*r^2 ∧
        |(liftHeight φ (r^2) z.1 v).2-(liftHeight φ (r^2) z.1 (Sf w z+correction)).2|≤Cr'*h^4*r^4 := by
    refine ⟨σf,fleft,fright,fun z=>?_⟩
    have a := (ftarget z).1
    have b := proxy z _ a
    exact ⟨a.trans crle,b,(physical_normal_residual_readback φ (sq_nonneg r) b (x:=z.1)).trans_eq (by ring)⟩
  obtain ⟨scr,scs,scl,scb⟩ := corrected_reference_graph_admissible (sq_nonneg r) small (ref w).joint (vjet w)
  obtain ⟨τ,left,right,lip,der⟩ := mult Sc scr scs scl
  have capSc (z : Plane) : |Sc z|≤old.strip+1 := by
    have b := abs_add_le (Sc z-Sf w z) (Sf w z)
    rw [sub_add_cancel] at b
    have c : |Sc z-Sf w z|≤1 := scs z
    linarith only [b,c,(ref w).strip z]
  have τreg : ContDiff ℝ 1 τ :=
    (numerical_aligned_C1 capSc scr left right lip (fun z=>(der z).1) (fun p hv=>(mapjets p hv).1)).1
  have residual := numerical_corrected_graph_residual (sq_nonneg r) ν1 (Hp.trans_le H₀H) hH₀ h1
    Bp.le Dp.le Cdp.le Mvp.le MR0 Mb0 MC0 lamp small (ref w).joint (ref w).strip (vjet w) (source w)
    (paths w) (flow w) (normal w) right (fun p hv=>⟨(mapjets p hv).1,(mapjets p hv).2.1⟩)
    (fun p ps=>⟨(defect p ps).1,(defect p ps).2.1⟩) cubic quad'
  have sec' : NumericalInterpolationSecant P (Sf w) (B+1) (r^2*D*h) (1-lam*h) := by
    rw [show 1-lam*h=1-min old.κ (7*U.δ/8)*h/2 by dsimp [lam]; ring]
    exact sec
  have fixedbd := numerical_corrected_fixed_graph_error hp lamp Sdata sec' scr scs scl scb left (fun z=>(residual z).2)
  have physical (z : Plane) :
      |(liftHeight φ (r^2) z.1 (S z)).2-(liftHeight φ (r^2) z.1 (Sc z)).2|≤Ccorr*h^3*r^4 := by
    have rbd : |S z-Sf w z-r^2*h^2*V w z|≤Ccorr*h^3*r^2 := by
      have b := fixedbd z
      change |S z-(Sf w z+r^2*h^2*V w z)|≤Ccorr*h^3*r^2 at b
      rwa [show S z-(Sf w z+r^2*h^2*V w z)=S z-Sf w z-r^2*h^2*V w z by ring] at b
    exact (physical_normal_residual_readback φ (sq_nonneg r) rbd (x:=z.1)).trans_eq (by ring)
  refine ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue',target',entry,S,σ,Sdata,Sentry,
    scr,scs,scl,⟨τ,left,right,τreg,lip,residual⟩,fun z=>⟨fixedbd z,physical z⟩,?_⟩
  intro L hL
  let x := outerCollarEnd U.δ w
  have refHeight : f.m w x L=φ x+r^2*Sf w (x,L) :=
    congrFun (congrFun (refs w).2.1 x) L
  change |φ x+r^2*S (x,L)-f.m w x L-h^2*r^4*V w (x,L)|≤Ccorr*h^3*r^4
  rw [refHeight]
  have bd := physical (x,L)
  change |φ x+r^2*S (x,L)-(φ x+r^2*(Sf w (x,L)+r^2*h^2*V w (x,L)))|≤_ at bd
  rwa [show φ x+r^2*S (x,L)-(φ x+r^2*Sf w (x,L))-h^2*r^4*V w (x,L)=
    φ x+r^2*S (x,L)-(φ x+r^2*(Sf w (x,L)+r^2*h^2*V w (x,L))) by ring]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

/-! Retained construction: MatchedCommonDifferentiatedCorrection. -/
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction MeasureTheory
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def ActualAmbientDifferentiatedCorrectionWithRoom {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ H₀≥H, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0, ∃ Cd>0, ∃ Av>0, ∃ Aj>0,
    ∃ Mv>0, ∃ MR≥0, ∃ MC≥(1:ℝ), ∃ Cres>0, ∃ Ccorr>0,
    ∃ Ct>0,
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
theorem theorem_a_ii_ambient_differentiated_correction_with_room {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientDifferentiatedCorrectionWithRoom (ρ:=ρ) F := by
  classical
  unfold ActualAmbientDifferentiatedCorrectionWithRoom
  have parent := theorem_a_ii_ambient_corrected_fixed_graph_with_room hΩ F
  unfold ActualAmbientCorrectedGraphWithRoom at parent
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,select⟩ := parent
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
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,?_⟩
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

/-! Retained construction: MatchedCommonDifferentiatedCubicDefect. -/
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction MeasureTheory
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def ActualAmbientDifferentiatedCubicDefectWithRoom {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ H₀≥H, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0, ∃ Cd>0, ∃ Av>0, ∃ Aj>0,
    ∃ Mv>0, ∃ MR≥0, ∃ MC≥(1:ℝ), ∃ Cres>0, ∃ Ccorr>0,
    ∃ Ct>0, ∃ Cinc≥(0:ℝ), ∃ Cbase≥(0:ℝ), ∃ C17>0,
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
                    (liftHeight φ (r^2) u.1 (Sc u)).2) z) ∧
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
/-- Sharp differentiated value consistency on the same corrected
candidate and the same actual numerical inverse, with a separate
second power of ν in the base remainder. The official family
hypotheses are unchanged. Only independent positive time/radius
faces are reduced. -/
theorem theorem_a_ii_ambient_differentiated_cubic_defect_with_room {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientDifferentiatedCubicDefectWithRoom (ρ:=ρ) F := by
  classical
  unfold ActualAmbientDifferentiatedCubicDefectWithRoom
  have parent := theorem_a_ii_ambient_differentiated_correction_with_room hΩ F
  unfold ActualAmbientDifferentiatedCorrectionWithRoom at parent
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,select⟩ := parent
  let L := B+1
  have L1 : 1≤L := by dsimp [L]; linarith
  have L0 := zero_le_one.trans L1
  have δp := valid.1
  have A0 := zero_le_one.trans old.strip_one
  let lam := min old.κ (7*U.δ/8)/2
  have lamp : 0<lam := half_pos (lt_min old.κ_pos (by positivity))
  have coeff (w : Wing) := uniform_completed_normal_coefficients valid old (buf w) Bp.le
  choose η ηp Mbase Mbase1 Mc Mc1 cb using coeff
  let η₀ := min (η .attracting) (η .repelling)
  have η₀p : 0<η₀ := lt_min (ηp _) (ηp _)
  have ηle (w : Wing) : η₀≤η w := by cases w <;> first | exact min_le_left .. | exact min_le_right ..
  let Mnorm := max (Mc .attracting) (Mc .repelling)
  have Mnorm1 : 1≤Mnorm := (Mc1 _).trans (le_max_left ..)
  have Mnorm0 := zero_le_one.trans Mnorm1
  have Mnormle (w : Wing) : Mc w≤Mnorm := by cases w <;> first | exact le_max_left .. | exact le_max_right ..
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
  let P₀ := 1+9*U.δ/4+W+(old.strip+2)
  have P₀1 : 1≤P₀ := by dsimp [P₀]; linarith only [δp,W0,A0]
  have Lbound (l : ℝ) (hl : l∈Ioo (U.Llo-2) (U.Lhi+2)) : |l|≤W :=
    abs_le.mpr ⟨by dsimp [W]; linarith only [hl.1,neg_abs_le U.Llo,abs_nonneg U.Lhi],
      by dsimp [W]; linarith only [hl.2,le_abs_self U.Lhi,abs_nonneg U.Llo]⟩
  have sampleBound (p : State) (mem : p∈ambientSample U old.strip) : ‖p‖≤P₀ := by
    obtain ⟨x,l,v⟩ := mem
    rw [norm_prod_le_iff,norm_prod_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
    exact ⟨⟨x.le.trans (by dsimp [P₀]; linarith only [W0,A0]),
      (Lbound _ l).trans (by dsimp [P₀]; linarith only [δp,A0])⟩,
      v.le.trans (by dsimp [P₀]; linarith only [δp,W0])⟩
  obtain ⟨Ks,Ks1,stageRates⟩ := uniform_scaled_stage_rates P₀ P₀1
  obtain ⟨Bt,Bt1,tables⟩ := family_cubic_bounds F
  have Ksp := zero_lt_one.trans_le Ks1
  have Btp := zero_lt_one.trans_le Bt1
  let A := Bt^3+1
  have α0 : 0≤A := by positivity
  let Cinc := 2*Q*correctedCubicDividedBudget P₀ Bt Ks B Mv Mnorm L K A
  let Cbase := 2*Q*correctedCubicAffineBudget P₀ Bt Ks B Mv Mnorm L K A
  have Pp := zero_lt_one.trans_le P₀1
  have Cinc0 : 0≤Cinc := by
    unfold Cinc correctedCubicDividedBudget correctedCubicAffineBudget dividedCubicIncrementBudget
      affineXYJetBudget weightedAffineTimeJetBudget correctedTimeDisplacementBudget correctedNormalJetBudget
      weightedStageThirdBudget weightedStageSecondBudget weightedStageFirstBudget affineTangencyBudget
      weightedAffineTimeThirdBudget weightedAffineTimeSecondBudget affineCorrectionCubicBudget
    positivity
  have Cbase0 : 0≤Cbase := by
    unfold Cbase correctedCubicAffineBudget
      weightedAffineTimeJetBudget correctedTimeDisplacementBudget correctedNormalJetBudget
      weightedStageThirdBudget weightedStageSecondBudget weightedStageFirstBudget affineTangencyBudget
      weightedAffineTimeThirdBudget weightedAffineTimeSecondBudget affineCorrectionCubicBudget
    positivity
  let C17 := weightedTargetCubicBudget B D Cd K L MR Cinc Cbase
  have C17p : 0<C17 := by unfold C17 weightedTargetCubicBudget; positivity
  let R' := min R (min 1 η₀)
  have R'p : 0<R' := lt_min Rp (lt_min zero_lt_one η₀p)
  let H' := min H (min 1 (min (min m (1/32:ℝ)/(4*K)) (min (1/(4*Bt*Ks)) (1/(2*Bt*(4*P₀+1))))))
  have H'p : 0<H' := lt_min Hp (lt_min zero_lt_one
    (lt_min (div_pos (lt_min mp (by norm_num)) (by positivity)) (lt_min (by positivity) (by positivity))))
  have faces : H'≤H ∧ H'≤1 ∧ H'≤min m (1/32:ℝ)/(4*K) ∧
      H'≤1/(4*Bt*Ks) ∧ H'≤1/(2*Bt*(4*P₀+1)) := by
    have e : H'≤H' := le_rfl
    simpa only [H',le_min_iff] using e
  refine ⟨R',R'p,H',H'p,H₀,faces.1.trans H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,?_⟩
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
  have hH : h∈Ioc 0 H := ⟨hp,hh.2.trans faces.1⟩
  have hH₀ : h∈Icc 0 H₀ := ⟨hp.le,hH.2.trans H₀H⟩
  have h1 : h≤1 := hh.2.trans faces.2.1
  have move : 4*h*K≤min m (1/32:ℝ) := by
    have e := (le_div_iff₀ (show 0<4*K by positivity)).mp (hh.2.trans faces.2.2.1)
    nlinarith only [e]
  have small : h*Bt*Ks≤1/4 := by
    have e := (le_div_iff₀ (show 0<4*Bt*Ks by positivity)).mp (hh.2.trans faces.2.2.2.1)
    nlinarith only [e]
  have smallA : h*Bt*(4*P₀+1)≤1/2 := by
    have e := (le_div_iff₀ (show 0<2*Bt*(4*P₀+1) by positivity)).mp (hh.2.trans faces.2.2.2.2)
    nlinarith only [e]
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
  obtain ⟨sbd,slip,sreg⟩ := stageRates (r^2) ⟨νp.le,ν1⟩
  obtain ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,Sentry,scr,scs,scl,cand,fixval,corrEntry,recur⟩ := maps h hH w
  obtain ⟨τ,left,right,τreg,τlip,τread,preEq,prevj⟩ := cand
  have rjet : boundedJointJet 5 MR R3 := (Vbounded w).1
  have vjet : boundedJointJet 4 Mv (V w) := (Vbounded w).2.1
  have hv (z : Plane) : |Sc z|<old.strip+2 := by
    have a := abs_add_le (Sc z-Sf w z) (Sf w z)
    rw [sub_add_cancel] at a
    have b : |Sc z-Sf w z|≤1 := scs z
    linarith only [a,b,(ref w).strip z]
  have hj := actual_corrected_weighted_cubic_increment (T:=oriented T w) (RK:=RK) (buf w) valid mp ms νp ν1
    (Hp.trans_le H₀H) hH₀ h1 K1 P₀1 Bt1 Ks1 Bp.le Mvp.le Mnorm0 L1 (by dsimp [L]; linarith)
    α0 Q0 move small smallA ord row wt ca' cb'' sbd slip sreg (ref w).joint vjet (cj w)
    (fun z=>lamp.le.trans ((cs w).2.2 z)) (tangent w) (flow w) (ref w).strip sampleBound
    scr scs scl (jet_mono' (cutJ w) le_rfl (Qle w)) (fun p hp=>(mapjets p hp).2.2)
    (fun p ps nz=>((margins p ps).2.2.2.2.2 nz).1)
  have ht : h∈Icc (-(2*H₀)) (2*H₀) := ⟨by linarith only [hp,Hp,H₀H],by linarith only [hH₀.2,Hp,H₀H]⟩
  have freeze (z : Plane) : (P (z,Sc z)).1.2=(time (z,Sc z)).1.2 := by
    rw [(margins (z,Sc z) (scs z)).1,show (time (z,Sc z)).1.2=z.2 from (flow w).frozen _ h ht]
  have zi (z : Plane) : FiniteJetBound 1 (2*r^2*K*h*L) (fun u=>(time (u,Sc u)).1-u) z :=
    graph_restricted_first_jet L1 scr scl (ambient_time_increment_jets (flow w) νp.le (zero_le_one.trans K1) hH₀ (Hp.trans_le H₀H) (z,Sc z)).2
  have sharp := aligned_weighted_cubic_projection νp.le ν1 hp.le h1 Bp.le Dp.le Cdp.le (zero_le_one.trans K1)
    L1 MR0 Cinc0 Cbase0 (ref w).joint rjet τreg τlip right freeze
    (fun z=>graph_restricted_first_jet L1 scr scl (mapjets (z,Sc z) (hv z)).2.1) zi
    (fun z=>graph_restricted_first_jet L1 scr scl (defect (z,Sc z) (scs z)).2.1) hj
  have boundary := corrected_target_residual_derivative_boundary right (fun z=>(prevj z).1) sharp
  refine ⟨mapjets,defect,mult,rate,sec,cone,margins,align,refvalue,target,entry,S,σ,Sdata,Sentry,scr,scs,scl,
    ⟨τ,left,right,τreg,τlip,τread,preEq,?_⟩,fixval,corrEntry,recur⟩
  intro z
  obtain ⟨tj,resj,physj,b1,b2,prej⟩ := prevj z
  have res' := (boundary.1 z).mono le_rfl (show C17*h^4*r^2+Ct*h^4*r^2≤(C17+Ct)*h^4*r^2 by ring_nf; rfl)
  have phys' := (physical_corrected_residual_first_jet φ νp.le res').mono le_rfl
    (show r^2*((C17+Ct)*h^4*r^2)≤(C17+Ct)*h^4*r^4 by ring_nf; rfl)
  exact ⟨tj,resj,physj,b1,b2,prej,(hj z).1,(hj z).2.mono le_rfl (le_of_eq (by ring)),
    sharp z,res',phys'⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion

/-! Retained construction: MatchedCommonCorrectedFixedGraphSlope. -/
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction MeasureTheory
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def ActualAmbientCorrectedFixedGraphSlopeWithRoom {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ H₀≥H, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0, ∃ Cd>0, ∃ Av>0, ∃ Aj>0,
    ∃ Mv>0, ∃ MR≥0, ∃ MC≥(1:ℝ), ∃ Cres>0, ∃ Ccorr>0,
    ∃ Ct>0, ∃ Cinc≥(0:ℝ), ∃ Cbase≥(0:ℝ), ∃ C17>0, ∃ Cmap>0, ∃ Cfibre>0, ∃ C18>0,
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
theorem theorem_a_ii_ambient_corrected_fixed_graph_slope_with_room {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientCorrectedFixedGraphSlopeWithRoom (ρ:=ρ) F := by
  classical
  unfold ActualAmbientCorrectedFixedGraphSlopeWithRoom
  have parent := theorem_a_ii_ambient_differentiated_cubic_defect_with_room hΩ F
  unfold ActualAmbientDifferentiatedCubicDefectWithRoom at parent
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,Ct,Ctp,Cinc,Cinc0,Cbase,Cbase0,C17,C17p,U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,select⟩ := parent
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
    U,φ,d,dp,old,m,mp,ms,buf,sat,retainedRoom,valid,valid',crit,region,graph,lo,hi,curve,satsame,?_⟩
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
