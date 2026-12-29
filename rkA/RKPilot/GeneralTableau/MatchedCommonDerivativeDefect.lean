module
public import RKPilot.GeneralTableau.MatchedCommonFixedTargetMultiplier
import all RKPilot.GeneralTableau.MatchedCommonCompletionField
import all RKPilot.GeneralTableau.MatchedCommonAmbientField
import all RKPilot.GeneralTableau.MatchedCommonAmbientMap
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport

/-! R11: the actual R10 witness, restricted only in its uniform time
and radius bounds, has cubic C¹ RK-minus-completed-time-map defect
on the common ambient strip. The physical selector is identified
on an open neighborhood of the closed cutoff support. The two
fixed physical first-entry sections and all R10 readbacks remain. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

def ActualAmbientDerivativeDefect {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ H₀≥H, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0, ∃ Cd>0,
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
/-- Uniform cubic value and first state-derivative defect on the actual
canonical common ambient strip, with a separate ν=r² base factor.
The witness is extracted from R10 rather than constructed anew. -/
theorem theorem_a_ii_ambient_derivative_defect {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientDerivativeDefect (ρ:=ρ) F := by
  classical
  unfold ActualAmbientDerivativeDefect
  have parent := theorem_a_ii_ambient_common_completion hΩ F
  unfold ActualAmbientCommonCompletion at parent
  obtain ⟨R,Rp,H,Hp,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,
    U,φ,d,dp,old,m,mp,ms,buf,sat,valid,valid',crit,region,graph,lo,hi,curve,satsame,select⟩ := parent
  let U' := bridgeAdmissionGeometry U cap
  let A := old.strip
  have A0 : 0≤A := zero_le_one.trans old.strip_one
  have δp := valid.1
  have K0 := zero_le_one.trans K1
  have Kp := zero_lt_one.trans_le K1
  have room0 : ‖((2*U.δ,(2*U.δ)^2):Plane)‖<d/2 := by
    have mem : 2*U.δ∈Icc (-2*U'.δ) (2*U'.δ) := ⟨by change -2*U.δ≤2*U.δ; linarith,le_rfl⟩
    have q := (crit.2.2 _ mem).2
    rw [graph,curve _ (by rw [abs_of_pos (by positivity : 0<2*U.δ)]; linarith),mem_ball,dist_zero_right] at q
    exact q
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
  have χJ (w : Wing) (p : State) : FiniteJetBound 1 Q (fun q=> (buf w).χ₀ q.1) p := by
    have j := precompose_unit_jet (jet_point (jet_mono' (cutJ w) le_rfl (Qle w))) Q0
      (ContinuousLinearMap.fst ℝ Plane ℝ) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by
        rw [one_mul]; exact norm_fst_le p)) p
    exact j.mono (by decide) le_rfl
  let W := |U.Llo|+|U.Lhi|+2
  have W0 : 0≤W := by positivity
  let P₀ := 1+9*U.δ/4+W+(A+2)
  have P₀1 : 1≤P₀ := by dsimp [P₀]; linarith only [δp,W0,A0]
  have Lbound (L : ℝ) (h : L∈Ioo (U.Llo-2) (U.Lhi+2)) : |L|≤W :=
    abs_le.mpr ⟨by dsimp [W]; linarith only [h.1,neg_abs_le U.Llo,abs_nonneg U.Lhi],
      by dsimp [W]; linarith only [h.2,le_abs_self U.Lhi,abs_nonneg U.Llo]⟩
  have sampleBound (p : State) (mem : p∈ambientSample U A) : ‖p‖≤P₀ := by
    obtain ⟨x,l,v⟩ := mem
    rw [norm_prod_le_iff,norm_prod_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
    exact ⟨⟨x.le.trans (by dsimp [P₀]; linarith only [W0,A0]),
      (Lbound _ l).trans (by dsimp [P₀]; linarith only [δp,A0])⟩,
      v.le.trans (by dsimp [P₀]; linarith only [δp,W0])⟩
  obtain ⟨Ks,Ks1,stageRates⟩ := uniform_scaled_stage_rates P₀ P₀1
  obtain ⟨Kf,Kf1,kjet⟩ := canonical_uniform_physical_jets (ρ:=ρ) d W W0
  obtain ⟨Bt,Bt1,tables⟩ := family_cubic_bounds F
  have Ksp := zero_lt_one.trans_le Ks1
  have Kfp := zero_lt_one.trans_le Kf1
  have Btp := zero_lt_one.trans_le Bt1
  let C_RK := dividedTaylorBudget P₀ Bt Ks
  let C_F := localFlowTaylorBudget P₀ K
  let C := C_RK+C_F
  let Cd := 2*Q*C
  have CRK0 : 0≤C_RK := by unfold C_RK dividedTaylorBudget scaledSecondRemainderBudget scaledFirstRemainderBudget; positivity
  have CFp : 0<C_F := by unfold C_F localFlowTaylorBudget; positivity
  have Cp : 0<C := add_pos_of_nonneg_of_pos CRK0 CFp
  have Cdp : 0<Cd := by dsimp [Cd]; positivity
  have C_le : C≤Cd := by
    unfold Cd
    nlinarith only [mul_le_mul_of_nonneg_right Q1 Cp.le,Cp.le]
  let lam := min old.κ (7*U.δ/8)
  let M := old.κ+5*U.δ
  let Ls := B+1
  have lamp : 0<lam := lt_min old.κ_pos (by positivity)
  have Mp : 0<M := add_pos_of_pos_of_nonneg old.κ_pos (by positivity)
  have Ls1 : 1≤Ls := by dsimp [Ls]; linarith only [Bp]
  have Lsp : 0<Ls := zero_lt_one.trans_le Ls1
  let Rbase := min R (min 1 (min (d/(16*(A+2))) (d/8)))
  have Rbasep : 0<Rbase := lt_min Rp (lt_min zero_lt_one (lt_min (by positivity) (by positivity)))
  let R' := min Rbase (lam/(16*Ls*D))
  have R'p : 0<R' := lt_min Rbasep (by positivity)
  let Hlimits := min 1 (min (1/(4*K)) (min (min m (1/32:ℝ)/(4*K))
    (min (1/(4*Bt*Ks)) (min (1/(2*Bt*Kf)) (U.δ/(4*Bt*Ks))))))
  let Hextra := min (1/D) (min (1/(2*D*Ls)) (min (1/M) (lam/(4*(3*K^2+Cd)))))
  have Hlimitsp : 0<Hlimits := lt_min zero_lt_one (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  let H' := min (min H Hlimits) Hextra
  have H'p : 0<H' := lt_min (lt_min Hp Hlimitsp) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have facesH : H'≤H := (min_le_left ..).trans (min_le_left ..)
  have extra : H'≤1/D ∧ H'≤1/(2*D*Ls) ∧ H'≤1/M ∧ H'≤lam/(4*(3*K^2+Cd)) := by
    simpa only [Hextra,le_min_iff] using (min_le_right (min H Hlimits) Hextra : H'≤Hextra)
  have faces : H'≤1 ∧ H'≤1/(4*K) ∧ H'≤min m (1/32:ℝ)/(4*K) ∧
      H'≤1/(4*Bt*Ks) ∧ H'≤1/(2*Bt*Kf) ∧ H'≤U.δ/(4*Bt*Ks) := by
    simpa only [Hlimits,le_min_iff] using ((min_le_left (min H Hlimits) Hextra).trans (min_le_right H Hlimits) : H'≤Hlimits)
  have smG : 4*H'*K≤1 := by
    have e := (le_div_iff₀ (by positivity : 0<4*K)).mp faces.2.1
    nlinarith only [e]
  have move : 4*H'*K≤min m (1/32:ℝ) := by
    have e := (le_div_iff₀ (by positivity : 0<4*K)).mp faces.2.2.1
    nlinarith only [e]
  have smS : H'*Bt*Ks≤1/4 := by
    have e := (le_div_iff₀ (by positivity : 0<4*Bt*Ks)).mp faces.2.2.2.1
    nlinarith only [e]
  have smF : H'*Bt*Kf≤1/2 := by
    have e := (le_div_iff₀ (by positivity : 0<2*Bt*Kf)).mp faces.2.2.2.2.1
    nlinarith only [e]
  have oroom : H'*Bt*Ks≤U.δ/4 := by
    have e := (le_div_iff₀ (by positivity : 0<4*Bt*Ks)).mp faces.2.2.2.2.2
    nlinarith only [e]
  refine ⟨R',R'p,H',H'p,H,facesH,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,Cd,Cdp,
    U,φ,d,dp,old,m,mp,ms,buf,sat,valid,valid',crit,region,graph,lo,hi,curve,satsame,?_⟩
  intro r hr
  have rp := hr.1
  have hrb : r≤Rbase := hr.2.trans (min_le_left ..)
  have r1 : r≤1 := hrb.trans ((min_le_right ..).trans (min_le_left ..))
  have ν1 : r^2≤1 := pow_le_one₀ rp.le r1
  have νr : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have νp := sq_pos_of_pos rp
  have rR : r∈Ioc 0 R := ⟨rp,hrb.trans (min_le_left ..)⟩
  have gapRadius : 4*Ls*r^2*D≤lam/4 := by
    have e := (le_div_iff₀ (by positivity : 0<16*Ls*D)).mp (hr.2.trans (min_le_right Rbase (lam/(16*Ls*D))))
    have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left νr (by positivity : 0≤4*Ls)) Dp.le
    nlinarith only [e,b]
  have facesR : r≤d/(16*(A+2)) ∧ r≤d/8 := by
    have e := hrb
    exact ⟨e.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))),
      e.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))⟩
  have vroom : r^2*(A+2)≤d/16 := by
    have e := (le_div_iff₀ (by positivity : 0<16*(A+2))).mp facesR.1
    have b := mul_le_mul_of_nonneg_right νr (show 0≤A+2 by positivity)
    nlinarith only [e,b]
  have νroom : r^2≤d/8 := νr.trans facesR.2
  have room := ambient_physical_room dp δp (sq_nonneg r) room0 vroom
  obtain ⟨Sf,f,refg,g,hflow,henh,refs,selected⟩ := select r rR
  have ref (w : Wing) := (refs w).2.2.1
  have flowspec (w : Wing) := (refs w).2.2.2.2.1
  have tangent (w : Wing) (z : Plane) (nz : (buf w).χ₁ z≠0) :=
    canonical_reference_buffer_tangent valid rp curve (ref w) ((old.cut w).plateau z ((buf w).support₁ z nz).1)
  refine ⟨Sf,f,refg,g,hflow,henh,refs,?_⟩
  intro θ
  obtain ⟨V,Vlaw,maps⟩ := selected θ
  refine ⟨V,Vlaw,?_⟩
  intro h hh w
  let T := F.atParam θ
  let RK := originalMap T (canonicalDatum ρ) φ w d (r^2) h
  let time := fun p=>g w p h
  let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
  have hH : h∈Ioc 0 H := ⟨hh.1,hh.2.trans facesH⟩
  have hp := hh.1
  have sg : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  have τabs : |w.sign*h|=h := by rw [abs_mul,sg,one_mul,abs_of_pos hp]
  obtain ⟨ord₀,row₀,wt₀,ord₁,row₁,wt₁,_,_,_,_⟩ := tables θ
  have row : A06.RowBound (oriented T w).1 Bt := by cases w <;> first | exact row₀ | exact row₁
  have wt : ∑ i, |(oriented T w).2.1 i|≤Bt := by cases w <;> exact wt₀
  have ord : orderTwo (oriented T w) := by cases w <;> first | exact ord₀ | exact ord₁
  have hs : h*Bt*Ks≤1/4 := ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh.2 Btp.le) Ksp.le)).trans smS
  have hf : h*Bt*Kf≤1/2 := ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh.2 Btp.le) Kfp.le)).trans smF
  obtain ⟨sbd,slip,sreg⟩ := stageRates (r^2) ⟨sq_nonneg r,ν1⟩
  have localMap (p : State) (mem : p∈ambientSample U A) :
      RK p=scaledDividedMap (oriented T w) (r^2) (w.sign*h) p ∧
      branch (oriented T w) (vector (canonicalDatum ρ) (r^2) (r^2*p.1.2)) U'.stageRegion w.sign h
        (chartInput φ (r^2) p.2 p.1) (chartOutput (oriented T w) (canonicalDatum ρ) φ d (r^2) (w.sign*h) p.2 p.1) := by
    have pbd := sampleBound p mem
    obtain ⟨x,l,v⟩ := mem
    have φq := curve p.1.1 (by linarith only [x,δp])
    have qr : ‖chartInput φ (r^2) p.2 p.1‖≤3*d/4 := by
      unfold chartInput liftHeight
      rw [φq]
      exact room _ _ x.le v.le
    have jr := kjet (r^2) ⟨sq_nonneg r,ν1⟩ p.1.2 (Lbound _ l)
    have plip (a b : Plane) (ha : ‖a‖≤d) (hb : ‖b‖≤d) :
        ‖vector (canonicalDatum ρ) (r^2) (r^2*p.1.2) a-vector (canonicalDatum ρ) (r^2) (r^2*p.1.2) b‖≤Kf*‖a-b‖ :=
      (convex_closedBall (0:Plane) d).norm_image_sub_le_of_norm_fderiv_le
        (fun q hq=>((jr q (by simpa using hq)).regular.differentiableAt (by decide)))
        (fun q hq=>by rw [←norm_iteratedFDeriv_one]; exact (jr q (by simpa using hq)).2 1 (by decide))
        (by simpa using hb) (by simpa using ha)
    rw [region]
    apply scaled_stage_original_branch νp hp.le dp Ks1 Bt1 Kfp.le qr νroom φq _ hs hf row wt
      (sbd p (by linarith only [pbd]))
      (fun u v hu hv=>by simpa using slip p p (by linarith only [pbd]) (by linarith only [pbd]) u v hu hv) plip
    intro u hu
    apply curve
    have e := abs_add_le (u-p.1.1) p.1.1
    rw [sub_add_cancel] at e
    have b := mul_le_mul_of_nonneg_right ν1 (show 0≤h*Bt*Ks by positivity)
    have t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh.2 Btp.le) Ksp.le
    nlinarith only [e,hu,x,δp,b,t,oroom]
  have h1 : h≤1 := hh.2.trans faces.1
  have stepSmall : D*h≤1 := by
    have e := (le_div_iff₀ Dp).mp (hh.2.trans extra.1)
    linarith only [e]
  have baseSmall : r^2*D*h*Ls≤1/2 := by
    have e := (le_div_iff₀ (by positivity : 0<2*D*Ls)).mp (hh.2.trans extra.2.1)
    have a := mul_le_mul_of_nonneg_right ν1 (by positivity : 0≤D*h*Ls)
    nlinarith only [e,a]
  have timeSmall : h*M≤1 := (le_div_iff₀ Mp).mp (hh.2.trans extra.2.2.1)
  have gapTime : h*(3*K^2+Cd)≤lam/4 := by
    have e := (le_div_iff₀ (by positivity : 0<4*(3*K^2+Cd))).mp (hh.2.trans extra.2.2.2)
    nlinarith only [e]
  have stepMove : 4*h*K≤min m (1/32:ℝ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh.2 (by norm_num : (0:ℝ)≤4)) K0).trans move
  have stepRoom : 4*h*K≤1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh.2 (by norm_num : (0:ℝ)≤4)) K0).trans smG
  have Rjets (p : State) (mem : p∈ambientSample U A) :
      FiniteJetBound 1 (C_RK*h^3) (fun q=>RK q-localSecondPolynomial (r^2) (w.sign*h) q) p ∧
      FiniteJetBound 1 (r^2*C_RK*h^3) (fun q=>(RK q-localSecondPolynomial (r^2) (w.sign*h) q).1) p := by
    have j := scaled_divided_second_taylor (T:=oriented T w) (sq_nonneg r) ν1 P₀1 Bt1 Ks1
      (by rw [τabs]; exact h1) (by rw [τabs]; exact hs) ord row wt sbd slip sreg (sampleBound p mem)
    rw [τabs] at j
    have near : ∀ᶠ q in 𝓝 p, q∈ambientSample U A := (ambient_sample_open U A).mem_nhds mem
    exact ⟨j.1.congr_eventuallyEq (near.mono fun q hq=>by dsimp only; rw [←(localMap q hq).1]),
      j.2.congr_eventuallyEq (near.mono fun q hq=>by dsimp only; rw [←(localMap q hq).1])⟩
  have localDefect (p : State) (hv : |p.2|≤A+1) (hsupp : p.1∈tsupport (buf w).χ₀) :
      FiniteJetBound 1 (C*h^3) (fun q=>RK q-time q) p ∧
      FiniteJetBound 1 (r^2*C*h^3) (fun q=>(RK q).1-(time q).1) p := by
    have mem := defect_base_in_sample valid ms (defect_tsupport_subset (buf w) hsupp) (show |p.2|<A+2 by linarith)
    obtain ⟨rk,rb⟩ := Rjets p mem
    obtain ⟨ft,fb⟩ := ambient_buffer_flow_taylor valid mp ms (buf w) (sq_nonneg r) ν1 K0 Hp P₀1
      ⟨hp.le,hH.2⟩ stepMove stepRoom (flowspec w).short (satsame w) (tangent w) sampleBound hv hsupp
    refine ⟨((rk.sub ft).mono le_rfl (by dsimp [C]; apply le_of_eq; ring)).congr_eventuallyEq
      (Eventually.of_forall fun q=>?_),
      ((rb.sub fb).mono le_rfl (by dsimp [C]; apply le_of_eq; ring)).congr_eventuallyEq
      (Eventually.of_forall fun q=>?_)⟩
    · change RK q-localSecondPolynomial (r^2) (w.sign*h) q-(time q-localSecondPolynomial (r^2) (w.sign*h) q)=RK q-time q
      abel
    · change (RK q).1-(localSecondPolynomial (r^2) (w.sign*h) q).1-
        ((time q).1-(localSecondPolynomial (r^2) (w.sign*h) q).1)=(RK q).1-(time q).1
      abel
  obtain ⟨mapjets,margins,align,refvalue,target,entry⟩ := maps h hH w
  have aj (p : State) (hv : |p.2|<A+2) :
      anchoredDifference (buf w).χ₀ (Sf w) (localDifference RK time) p=
        maskedDifference (buf w).χ₀ (localDifference RK time) p := (mapjets p hv).2.2
  have mask (p : State) (hv : |p.2|≤A+1) :=
    ambient_masked_second_defect (buf w) (sq_nonneg r) hp.le Cp.le Q0 aj localDefect (χJ w) hv
  have hvStrip (p : State) (ps : p∈normalStrip (Sf w)) : |p.2|≤A+1 := by
    have b := abs_add_le (p.2-Sf w p.1) (Sf w p.1)
    rw [sub_add_cancel] at b
    have s : |p.2-Sf w p.1|≤1 := ps
    linarith only [b,s,(ref w).strip p.1]
  refine ⟨mapjets,?_,?_,margins,align,refvalue,target,entry⟩
  · intro p ps
    have hv := hvStrip p ps
    refine ⟨(mask p hv).1,(mask p hv).2,?_⟩
    intro supp
    have mem := defect_base_in_sample valid ms (defect_tsupport_subset (buf w) supp) (show |p.2|<A+2 by linarith)
    have j := localDefect p hv supp
    exact ⟨(localMap p mem).1,(localMap p mem).2,
      j.1.mono le_rfl (mul_le_mul_of_nonneg_right C_le (pow_nonneg hp.le 3)),
      j.2.mono le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left C_le (sq_nonneg r)) (pow_nonneg hp.le 3))⟩
  · intro S sr ss slope
    obtain ⟨σ,_,sl,sr',_,_,si,_,_⟩ := align S S 0 ss ss slope slope (fun _=>by simp)
    have capS (z : Plane) : |S z|≤A+1 := hvStrip (z,S z) (ss z)
    have hd := numerical_aligned_height_derivative (P:=P) (S:=S) (σ:=σ) Ls1
      (show 0≤r^2*D*h by positivity) (show 0≤D*h by positivity)
      baseSmall stepSmall capS sr slope sl sr' si (fun p hv=>⟨(mapjets p hv).1,(mapjets p hv).2.1⟩)
    refine ⟨σ,sl,sr',si,fun z=>?_⟩
    let p := (σ z,S (σ z))
    have hv := hvStrip p (ss (σ z))
    have hv' : |p.2|<A+2 := by linarith only [hv]
    obtain ⟨idif,hdif,hbd⟩ := hd z
    have Pd : DifferentiableAt ℝ P p := by
      have reg := ((mapjets p hv').1.regular.add (contDiffAt_id (x:=p)))
      have e : ContDiffAt ℝ 1 P p := reg.congr_of_eventuallyEq (Eventually.of_forall fun q=>show P q=P q-q+q by abel)
      exact e.differentiableAt (by decide)
    have readback := numerical_multiplier_normal_readback sr' Pd hdif
    have vcol := numerical_vertical_column_consistency Hp ⟨hp.le,hH.2⟩
      (flowspec w).short (mask p hv).1 (mapjets p hv').2.1
    rw [ambient_vertical_column (ref w).joint (buf w).smooth₁ (satsame w) (tangent w) hv'] at vcol
    have vc := completed_vertical_coefficient_bounds valid old (buf w) p.1
    have gap := fixed_target_multiplier_gap hp lamp (sq_nonneg r) Dp.le Cdp.le Ls1 h1 timeSmall gapTime gapRadius
      vc.1 vc.2 vcol.1 vcol.2 hbd
    exact ⟨idif,hdif,hbd,readback,gap⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
