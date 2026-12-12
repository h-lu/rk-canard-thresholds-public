module
public import RKPilot.GeneralTableau.MatchedCommonAmbientConsistency
import all RKPilot.GeneralTableau.MatchedCommonCompletionField
import all RKPilot.GeneralTableau.MatchedCommonAmbientField
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport

/-! R10: actual ambient realization on a common normal strip of the
same R09 completion. All physical stage paths use the admitted box,
and the anchored normal integral is now a genuine off-graph map.
Only first state jets are asserted, not the paper's high-jet secant. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

def ActualAmbientCommonCompletion {ρ : Radii} (F : Family) : Prop :=
  let J := canonicalDatum ρ
  ∃ R>0, ∃ H>0, ∃ B>0, ∃ B_enh>0, ∃ ℓ_enh>0, ∃ cap>0,
    ∃ Kref≥(1:ℝ), ∃ K≥(1:ℝ), ∃ D>0, ∃ E>0, ∃ γ>0, ∃ Cr>0,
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
        ReferenceTimePaths w (r^2) old.κ H Kref (buf w).χ₁ (Sf w) (refg w) ∧
        AmbientTimeData w (r^2) old.κ H K γ (buf w).χ₁ (Sf w) (sat w) (g w) (refg w) ∧
        (∀ p∈normalStrip (Sf w), (buf w).χ₀ p.1≠0 →
          ∃ y : ℝ→Plane, y 0=chartInput φ (r^2) p.2 p.1 ∧
            (∀ t∈Icc (-(2*H)) (2*H), ‖y t‖≤3*d/4 ∧
              HasDerivAt y (vector J (r^2) (r^2*p.1.2) (y t)) t) ∧
            ∀ h∈Icc (-(2*H)) (2*H), dividedEndpoint φ (r^2) p.1 (y (w.sign*h))=g w p h)) ∧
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

set_option maxHeartbeats 5000000 in
theorem theorem_a_ii_ambient_common_completion {ρ Ω : Radii}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (F : Family) :
    ActualAmbientCommonCompletion (ρ:=ρ) F := by
  classical
  unfold ActualAmbientCommonCompletion
  have parent := theorem_a_ii_common_normal_resolvent hΩ F
  unfold ActualCommonNormalResolvent at parent
  obtain ⟨R,Rp,H,Hp,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,C₀,C₀p,Kref,Kref1,U,φ,d,dp,old,m,mp,ms,buf,
    γ,γp,Mb,Mb0,MC,MC1,M,M1,MR,MR0,Cr,Crp,valid,valid',crit,region,graph,lo,hi,curve,select⟩ := parent
  let U' := bridgeAdmissionGeometry U cap
  let A := old.strip
  have A0 : 0≤A := zero_le_one.trans old.strip_one
  have δp := valid.1
  have room0 : ‖((2*U.δ,(2*U.δ)^2):Plane)‖<d/2 := by
    have mem : 2*U.δ∈Icc (-2*U'.δ) (2*U'.δ) := ⟨by change -2*U.δ≤2*U.δ; linarith,le_rfl⟩
    have q := (crit.2.2 _ mem).2
    rw [graph,curve _ (by rw [abs_of_pos (by positivity : 0<2*U.δ)]; linarith),mem_ball,dist_zero_right] at q
    exact q
  have coeff (w : Wing) := uniform_ambient_rate (buf w) Bp.le M1 MC1 A0
  choose sat satsame Kwing Kwing1 rate using coeff
  let K := max (Kwing .attracting) (Kwing .repelling)
  have K1 : 1≤K := (Kwing1 _).trans (le_max_left ..)
  have K0 := zero_le_one.trans K1
  have Kp := zero_lt_one.trans_le K1
  have Kwle (w : Wing) : Kwing w≤K := by cases w <;> first | exact le_max_left .. | exact le_max_right ..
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
  let C := (3+4*P₀)*(2*Bt*Ks)
  have C0 : 0≤C := by positivity
  let D := 2*K+2*Q*(C+2*K)
  have Dp : 0<D := by dsimp [D]; positivity
  let E := (2+2*P₀)*(Bt*Ks)^2+K^2
  have Ep : 0<E := by positivity
  let R' := min R (min 1 (min (d/(16*(A+2))) (d/8)))
  have R'p : 0<R' := lt_min Rp (lt_min zero_lt_one (lt_min (by positivity) (by positivity)))
  let Hbase := min H (min (1/(8*K)) (min (min m (1/32:ℝ)/(2*K))
    (min (1/(4*Bt*Ks)) (min (1/(2*Bt*Kf)) (U.δ/(4*Bt*Ks))))))
  have Hbasep : 0<Hbase := lt_min Hp (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  let Halign := min Hbase (1/(2*D*(B+1)))
  have Halignp : 0<Halign := lt_min Hbasep (by positivity)
  let H' := min Halign (min (1/γ) (γ/(4*(1+B)*E)))
  have H'p : 0<H' := lt_min Halignp (lt_min (by positivity) (by positivity))
  have alignFace : H'≤1/(2*D*(B+1)) := (min_le_left ..).trans (min_le_right ..)
  have gapFace : H'≤1/γ := (min_le_right ..).trans (min_le_left ..)
  have defectFace : H'≤γ/(4*(1+B)*E) := (min_le_right ..).trans (min_le_right ..)
  have faces : H'≤H ∧ H'≤1/(8*K) ∧ H'≤min m (1/32:ℝ)/(2*K) ∧
      H'≤1/(4*Bt*Ks) ∧ H'≤1/(2*Bt*Kf) ∧ H'≤U.δ/(4*Bt*Ks) := by
    have e : H'≤Hbase := (min_le_left ..).trans (min_le_left ..)
    simpa only [Hbase,le_min_iff] using e
  have smG : 8*H'*K≤1 := by
    have e := (le_div_iff₀ (by positivity : 0<8*K)).mp faces.2.1
    nlinarith only [e]
  have move : 2*H'*K≤min m (1/32:ℝ) := by
    have e := (le_div_iff₀ (by positivity : 0<2*K)).mp faces.2.2.1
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
  refine ⟨R',R'p,H',H'p,B,Bp,Benh,Benhp,ℓenh,ℓenhp,cap,capP,Kref,Kref1,K,K1,D,Dp,E,Ep,γ,γp,Cr,Crp,
    U,φ,d,dp,old,m,mp,ms,buf,sat,valid,valid',crit,region,graph,lo,hi,curve,satsame,?_⟩
  intro r hr
  have rp := hr.1
  have r1 : r≤1 := hr.2.trans ((min_le_right ..).trans (min_le_left ..))
  have ν1 : r^2≤1 := pow_le_one₀ rp.le r1
  have νr : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have νp := sq_pos_of_pos rp
  have rR : r∈Ioc 0 R := ⟨rp,hr.2.trans (min_le_left ..)⟩
  have facesR : r≤d/(16*(A+2)) ∧ r≤d/8 := by
    have e := hr.2
    exact ⟨e.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))),
      e.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))⟩
  have vroom : r^2*(A+2)≤d/16 := by
    have e := (le_div_iff₀ (by positivity : 0<16*(A+2))).mp facesR.1
    have b := mul_le_mul_of_nonneg_right νr (show 0≤A+2 by positivity)
    nlinarith only [e,b]
  have νroom : r^2≤d/8 := νr.trans facesR.2
  have room := ambient_physical_room dp δp (sq_nonneg r) room0 vroom
  obtain ⟨Sf,f,refg,hflow,henh,refs,selected⟩ := select r rR
  have ref (w : Wing) := (refs w).2.2.1
  have refPath (w : Wing) := reference_paths_shrink faces.1 (refs w).2.2.2.1
  have normal (w : Wing) := (refs w).2.2.2.2.2.1
  have tangent (w : Wing) (z : Plane) (nz : (buf w).χ₁ z≠0) :=
    canonical_reference_buffer_tangent valid rp curve (ref w) ((old.cut w).plateau z ((buf w).support₁ z nz).1)
  have flows (w : Wing) : ∃ g : State→ℝ→State,
      AmbientTimeData w (r^2) old.κ H' K γ (buf w).χ₁ (Sf w) (sat w) g (refg w) := by
    have j := rate w ⟨sq_nonneg r,ν1⟩ (ref w).joint (refs w).2.2.2.2.1 (normal w).coeffNormal
    exact exists_actual_ambient_paths H'p K1 (sq_nonneg r) γp smG (satsame w) (ref w).strip (ref w).joint
      (tangent w) (normal w).coeffNormal.1.continuous (normal w).damping (refPath w)
      (fun p=>(j.1 p).mono le_rfl (Kwle w))
      (fun p=>(j.2 p).mono le_rfl (mul_le_mul_of_nonneg_left (Kwle w) (sq_nonneg r)))
  choose g flowspec using flows
  refine ⟨Sf,f,refg,g,hflow,henh,?_,?_⟩
  · intro w
    refine ⟨(refs w).1,(refs w).2.1,ref w,refPath w,flowspec w,?_⟩
    intro p ps nz
    exact ambient_local_physical_path (ρ:=ρ) valid ms H'p K0 νp ν1 smG move curve (ref w).strip room (flowspec w) p ps nz
  intro θ
  obtain ⟨V,Vlaw,maps⟩ := selected θ
  refine ⟨V,fun w z=>(Vlaw w).2.2.1 z,?_⟩
  intro h hh w
  let T := F.atParam θ
  let RK := originalMap T (canonicalDatum ρ) φ w d (r^2) h
  let time := fun p=>g w p h
  let P := ambientCommonMap (buf w).χ₀ (Sf w) RK time
  have hH : h∈Ioc 0 H := ⟨hh.1,hh.2.trans faces.1⟩
  have hp := hh.1
  have ht : h∈Icc (-(2*H')) (2*H') := ⟨by linarith only [hp,H'p],by linarith only [hh.2,H'p]⟩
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
  have Rjets (p : State) (mem : p∈ambientSample U A) :
      FiniteJetBound 1 (C*h) (fun q=>RK q-q) p ∧ FiniteJetBound 1 (r^2*C*h) (fun q=>(RK q).1-q.1) p := by
    apply local_rk_increment_from_scaled (fun q mq=>(localMap q mq).1) _ p mem
    intro q mq
    obtain ⟨rg,vb,fd⟩ := scaled_stage_output_regular (T:=oriented T w) P₀1 Ks1 Bt1 (by rw [τabs]; exact hs) row wt sbd slip sreg q (sampleBound q mq)
    have j := scaled_divided_increment_jets (ν:=r^2) (P:=P₀) (K:=Ks) (Bt:=Bt) (sq_nonneg r) ν1 P₀1 Ks1 Bt1
      (sampleBound q mq) (by rw [τabs]; exact hs) rg vb fd
    rw [τabs] at j
    exact j
  have treg := (flowspec w).short.regular h ht
  have freg (p : State) := ambient_time_increment_jets (flowspec w) (sq_nonneg r) K0 ⟨hp.le,hh.2⟩ H'p p
  have mapjets := ambient_common_increment_jets valid ms (buf w) (sq_nonneg r) hp.le K0 C0 Q0
    (ref w).strip treg freg Rjets (χJ w)
  have rkreg (p : State) (mem : p∈ambientSample U A) : ContDiffAt ℝ 1 RK p :=
    (((Rjets p mem).1.regular).add (contDiffAt_id (x:=p))).congr_of_eventuallyEq (Eventually.of_forall fun q=>by simp)
  have mask (p : State) (hv : |p.2|<A+2) := ambient_anchor_readback valid ms (buf w) (ref w).strip rkreg treg p hv
  have hvStrip (p : State) (ps : p∈normalStrip (Sf w)) : |p.2|<A+2 := by
    have b := abs_add_le (p.2-Sf w p.1) (Sf w p.1)
    rw [sub_add_cancel] at b
    have s : |p.2-Sf w p.1|≤1 := ps
    linarith only [b,s,(ref w).strip p.1]
  have mapEq (p : State) (ps : p∈normalStrip (Sf w)) :
      P p=time p+(buf w).χ₀ p.1 • (RK p-time p) := by
    unfold P ambientCommonMap commonMap
    rw [mask p (hvStrip p ps)]
    rfl
  have defect (p : State) (ps : p∈normalStrip (Sf w)) : ‖P p-time p‖≤E*h^2 := by
    rw [mapEq p ps,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    by_cases nz : (buf w).χ₀ p.1=0
    · rw [nz,abs_zero,zero_mul]; positivity
    have mem := defect_base_in_sample valid ms (defect_closed_support (buf w) _ nz) (hvStrip p ps)
    have pbd := sampleBound p mem
    have pbd' : ‖p‖≤P₀+1 := by linarith only [pbd]
    obtain ⟨_,ud,_⟩ := scaled_stage_output_regular (T:=oriented T w) P₀1 Ks1 Bt1 (by rw [τabs]; exact hs) row wt sbd slip sreg p pbd
    have ue := scaled_stage_euler (T:=oriented T w) (ν:=r^2) (τ:=w.sign*h) (p:=p)
      ord Ks1 Bt1 (by rw [τabs]; exact hs) row wt (sbd p pbd')
      (fun u v hu hv=>by simpa using slip p p pbd' pbd' u v hu hv)
    have xb : |p.1.1|≤P₀ := (norm_fst_le p.1).trans ((norm_fst_le p).trans pbd)
    have e := scaled_divided_euler (sq_nonneg r) ν1 (zero_le_one.trans P₀1) xb ud ue
    rw [τabs,←(localMap p mem).1] at e
    let G := ambientCompletedRate w (r^2) old.κ (buf w).χ₁ (Sf w) (sat w)
    have cg : G p=w.sign • (((-(r^2)*p.2,0):Plane),p.1.1-r^2*p.1.2+2*p.1.1*p.2) := by
      unfold G
      rw [ambient_rate_agreement (tangent w) (satsame w _ (hvStrip p ps).le)]
      have one := (buf w).buffer p.1 nz p.1 (by rw [sub_self,norm_zero]; exact le_min mp.le (by norm_num))
      unfold dividedAmbientRate canonicalCompletedField
      rw [one]
      apply Prod.ext
      · apply Prod.ext
        · dsimp; ring
        · simp
      · dsimp; ring
    have rkE : ‖RK p-p-h • G p‖≤(2+2*P₀)*(h*Bt*Ks)^2 := by
      rw [cg,smul_smul,show h*w.sign=w.sign*h by ring]
      exact e
    have fe : ‖time p-p-h • G p‖≤K^2*h^2 := by
      have f := (flowspec w).short.valueEuler p h ht
      rwa [abs_of_pos hp] at f
    have err : ‖RK p-time p‖≤E*h^2 := by
      rw [show RK p-time p=(RK p-p-h • G p)-(time p-p-h • G p) by abel]
      exact (norm_sub_le ..).trans ((add_le_add rkE fe).trans_eq (by dsimp [E]; ring))
    have range := (buf w).range₀ p.1
    rw [abs_of_nonneg range.1]
    exact (mul_le_mul range.2 err (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have gapSmall : γ*h≤1 := by
    have e := (le_div_iff₀ γp).mp (hh.2.trans gapFace)
    linarith only [e]
  have defectSmall : (1+B)*E*h≤γ/4 := by
    have e := (le_div_iff₀ (by positivity : 0<4*(1+B)*E)).mp (hh.2.trans defectFace)
    nlinarith only [e]
  have margin := ambient_numerical_strip_margin γp Bp.le Ep.le hp gapSmall defectSmall
    (bounded_slope (by decide : (1:ℕ)≤6) (ref w).joint).2
    (fun p ps=>(flowspec w).normal p ps h ⟨hp.le,hh.2⟩ |>.2) defect
  have mapsH := maps h hH w
  have alignSmall : r^2*D*h*(B+1)≤1/2 := by
    have a := (le_div_iff₀ (by positivity : 0<2*D*(B+1))).mp (hh.2.trans alignFace)
    have e := mul_le_mul_of_nonneg_right ν1 (show 0≤D*h*(B+1) by positivity)
    nlinarith only [a,e]
  have readback (z : Plane) : P (z,Sf w z)=referenceCommonStep T (canonicalDatum ρ) φ w d (r^2) h (buf w).χ₀ (Sf w) (refg w) z :=
    reference_common_readback ((flowspec w).reference z h ht)
  refine ⟨fun p hv=>⟨(mapjets p hv).1,(mapjets p hv).2,mask p hv⟩,?_,?_,?_,?_,?_⟩
  · intro p ps
    have hv := hvStrip p ps
    have eq : P p=time p+(buf w).χ₀ p.1 • (RK p-time p) := by
      unfold P ambientCommonMap commonMap
      rw [mask p hv]
      rfl
    refine ⟨?_,defect p ps,margin p ps,?_,?_,?_⟩
    · change (P p).1.2=p.1.2
      rw [eq]
      have l := (flowspec w).frozen p h ht
      change (time p).1.2=p.1.2 at l
      change (time p).1.2+(buf w).χ₀ p.1*(p.1.2-(time p).1.2)=p.1.2
      rw [l]; ring
    · intro z; change P p=time p; rw [eq,z,zero_smul,add_zero]
    · intro z; change P p=RK p; rw [eq,(buf w).core_one _ z,one_smul]; abel
    · intro nz; exact localMap p (defect_base_in_sample valid ms (defect_closed_support (buf w) _ nz) hv)
  · intro S Y E sstrip ystrip sl yl dif
    have cap (S : Plane→ℝ) (ss : ∀ z, (z,S z)∈normalStrip (Sf w)) (z : Plane) : |S z|≤A+1 := by
      have e := abs_add_le (S z-Sf w z) (Sf w z)
      rw [sub_add_cancel] at e
      have b : |S z-Sf w z|≤1 := ss z
      linarith only [e,b,(ref w).strip z]
    exact numerical_aligned_source_secant (show 0≤r^2*D*h by positivity) (by linarith only [Bp])
      alignSmall (cap S sstrip) (cap Y ystrip) sl yl dif (fun p hv=>(mapjets p hv).2)
  · intro z
    refine ⟨readback z,?_⟩
    change |(P (z,Sf w z)).2-Sf w (P (z,Sf w z)).1-r^2*h^2*
      (V w (P (z,Sf w z)).1-normalTransport (completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)) (refg w) h (V w) (P (z,Sf w z)).1)|≤Cr*h^4*r^2
    rw [readback z]
    exact (mapsH.1 z).2.2.2.2.1
  · obtain ⟨σ,sl,sr,_,_⟩ := numerical_graph_base_inverse (P:=P) (S:=Sf w)
      (A:=A) (C:=r^2*D*h) (L:=B+1) (by positivity) (by linarith only [Bp]) alignSmall
      (fun z=>((ref w).strip z).trans (by linarith))
      (fun z u=>((bounded_slope (by decide : (1:ℕ)≤6) (ref w).joint).2 z u).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
      (fun p hv=>(mapjets p hv).2)
    refine ⟨σ,sl,sr,?_⟩
    intro z
    let c := completedNormalDamping w (r^2) old.κ (buf w).χ₁ (Sf w)
    let R3 := commonCubicSource w (r^2) (Cubic.alpha (oriented T w)) (Cubic.beta (oriented T w)) (buf w).χ₀ (Sf w)
    let P_ref := referenceCommonStep T (canonicalDatum ρ) φ w d (r^2) h (buf w).χ₀ (Sf w) (refg w)
    have target : (P_ref (σ z)).1=z := by
      change (referenceCommonStep T (canonicalDatum ρ) φ w d (r^2) h (buf w).χ₀ (Sf w) (refg w) (σ z)).1=z
      rw [←readback (σ z)]
      exact sr z
    have a : |(P_ref (σ z)).2-Sf w (P_ref (σ z)).1-h^3*r^2*R3 (P_ref (σ z)).1|≤Cr*h^4*r^2 :=
      (mapsH.1 (σ z)).2.2.2.1
    have b : |(P_ref (σ z)).2-Sf w (P_ref (σ z)).1-r^2*h^2*(V w (P_ref (σ z)).1-
        normalTransport c (refg w) h (V w) (P_ref (σ z)).1)|≤Cr*h^4*r^2 :=
      (mapsH.1 (σ z)).2.2.2.2.1
    rw [target] at a b
    change |(P (σ z,Sf w (σ z))).2-Sf w z-h^3*r^2*R3 z|≤Cr*h^4*r^2 ∧
      |(P (σ z,Sf w (σ z))).2-Sf w z-r^2*h^2*(V w z-normalTransport c (refg w) h (V w) z)|≤Cr*h^4*r^2 ∧ _
    rw [readback (σ z)]
    refine ⟨a,b,?_⟩
    have ph := physical_normal_residual_readback φ (x:=z.1) (sq_nonneg r) b
    change |(liftHeight φ (r^2) z.1 (P (σ z,Sf w (σ z))).2).2-
      (liftHeight φ (r^2) z.1 (Sf w z+r^2*h^2*(V w z-normalTransport c (refg w) h (V w) z))).2|≤Cr*h^4*r^4
    rw [readback (σ z)]
    exact ph.trans_eq (show r^2*(Cr*h^4*r^2)=Cr*h^4*r^4 by ring)
  · intro L hl
    have parentEntry := mapsH.2.2 L hl
    have core := (physical_entry_in_core (r:=r) (h:=h) valid (buf w) (show L∈Icc U.Llo U.Lhi from hl) hp).2
    refine ⟨parentEntry.1,fun v vs=>?_⟩
    have hv := hvStrip ((outerCollarEnd U.δ w,L),v) vs
    change P ((outerCollarEnd U.δ w,L),v)=RK ((outerCollarEnd U.δ w,L),v)
    unfold P ambientCommonMap commonMap
    rw [show anchoredDifference (buf w).χ₀ (Sf w) (localDifference RK time) ((outerCollarEnd U.δ w,L),v)=
      maskedDifference (buf w).χ₀ (localDifference RK time) ((outerCollarEnd U.δ w,L),v) from mask _ hv]
    exact common_masked_agreement ((buf w).core_one _ core)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
