module
public import RKPilot.GeneralTableau.MatchedCommonCorrectedFixedPoint
import all RKPilot.GeneralTableau.MatchedCommonCompletionField
import all RKPilot.GeneralTableau.MatchedCommonCubicSource
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport
import all RKPilot.GeneralTableau.MatchedCollarCoefficient

/-! R15 closes the actual corrected-value comparison on the completed
R14 map. The bounded h-independent characteristic solution is
recovered for the same coefficients and cubic source. All the
R14 geometry and fixed-graph properties are retained; no matching
or mixed-jet assertion is made. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction MeasureTheory
open scoped Topology ContDiff BigOperators
noncomputable section

def ActualAmbientCorrectedGraph {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ H₀≥H, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0, ∃ Cd>0, ∃ Av>0, ∃ Aj>0,
    ∃ Mv>0, ∃ MR≥0, ∃ MC≥(1:ℝ), ∃ Cres>0, ∃ Ccorr>0,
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
theorem theorem_a_ii_ambient_corrected_fixed_graph {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientCorrectedGraph (ρ:=ρ) F := by
  classical
  unfold ActualAmbientCorrectedGraph
  have parent := theorem_a_ii_ambient_c1_fixed_graph hΩ F
  unfold ActualAmbientC1FixedGraph at parent
  obtain ⟨R,Rp,H,Hp,H₀,H₀H,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,Av,Avp,Aj,Ajp,
    U,φ,d,dp,old,m,mp,ms,buf,sat,valid,valid',crit,region,graph,lo,hi,curve,satsame,select⟩ := parent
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
    Mv,Mvp,MR,MR0,MC,MC1,Cres,Cresp,Ccorr,Ccorrp,U,φ,d,dp,old,m,mp,ms,buf,sat,valid,valid',crit,region,graph,lo,hi,curve,satsame,?_⟩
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
