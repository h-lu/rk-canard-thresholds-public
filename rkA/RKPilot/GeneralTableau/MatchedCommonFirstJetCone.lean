module
public import RKPilot.GeneralTableau.MatchedCommonRelativeFirstJetCone
import all RKPilot.GeneralTableau.MatchedCommonCompletionField
import all RKPilot.GeneralTableau.MatchedCommonCubicSource
import all RKPilot.GeneralTableau.MatchedCollarCoefficient
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport

/-! R13: actual invariant relative C¹ cone on both R12 numerical
wings. The cone is inside the same strip and slope test class.
Only uniform radius and time faces are reduced. No numerical
invariant graph, higher jets, or matching is declared. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

def ActualAmbientFirstJetCone {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ H₀≥H, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0, ∃ Cd>0, ∃ Av>0, ∃ Aj>0,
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
theorem theorem_a_ii_ambient_first_jet_cone {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientFirstJetCone (ρ:=ρ) F := by
  classical
  unfold ActualAmbientFirstJetCone
  have parent := theorem_a_ii_ambient_secant_contraction hΩ F
  unfold ActualAmbientSecantContraction at parent
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,
    U,φ,d,dp,old,m,mp,ms,buf,sat,valid,valid',crit,region,graph,lo,hi,curve,satsame,select⟩ := parent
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
    Av,Avp,Aj,Ajp,U,φ,d,dp,old,m,mp,ms,buf,sat,valid,valid',crit,region,graph,lo,hi,curve,satsame,?_⟩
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
