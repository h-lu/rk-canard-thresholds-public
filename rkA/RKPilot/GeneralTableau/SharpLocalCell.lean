module
public import RKPilot.GeneralTableau.SharpLocalBudget

/-! Put the signed component estimates together on the actual
retained edge. Away from the local analytic core, use the
parent's absolute cubic estimate with the polynomial radius
absorption. This is a split of the estimate, not of the orbit. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Metric Physical FlowLimit CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open ActualGluedWingReadback
noncomputable section

theorem leading_size_bounds {ρ : Radii} {n : ℕ} {J : Data ρ} {T : Table n}
    {M D t s : ℝ} (M0 : 0≤M) (D0 : 0≤D) (t0 : 0≤t) (ts : t≤s)
    (coeff : ∀ i, |J.1 i|≤M) (qB : |heightShift T|≤D)
    (poly : |q10Constant J T|+|q10Quadratic J T|+(5/4)*|FoldResidual.gamma T|≤D) :
    |Fold.q10 J.1 (Cubic.alpha T) (Cubic.beta T) t|+|FoldResidual.gamma T*FoldResidual.hermite t|≤D*(1+s)^2 ∧
    |fastTrapFirst J T t|+|FoldResidual.gamma T*t/2|≤D*(5*M+1)*(1+s) ∧
    |firstFastSlope J/2|≤3*M := by
  have s0 := t0.trans ts
  have sq : t^2≤(1+s)^2 := pow_le_pow_left₀ t0 (by linarith only [ts]) 2
  have w : 1≤(1+s)^2 := one_le_pow₀ (by linarith only [s0])
  have g : |FoldResidual.gamma T|≤D := by
    linarith only [poly,abs_nonneg (q10Constant J T),abs_nonneg (q10Quadratic J T),abs_nonneg (FoldResidual.gamma T)]
  refine ⟨?_,?_,?_⟩
  · rw [q10_even_test,evenTest,FoldResidual.hermite,abs_mul]
    have e := abs_add_le (q10Constant J T) (q10Quadratic J T*t^2)
    rw [abs_mul,abs_of_nonneg (sq_nonneg t)] at e
    have z := (abs_sub (t^2) (1/4:ℝ))
    rw [abs_of_nonneg (sq_nonneg t),show |(1/4:ℝ)|=1/4 by norm_num] at z
    have h : |t^2-1/4|≤(5/4)*(1+s)^2 := by linarith only [z,sq,w]
    nlinarith only [e,mul_le_mul_of_nonneg_left sq (abs_nonneg (q10Quadratic J T)),
      mul_le_mul_of_nonneg_left w (abs_nonneg (q10Constant J T)),
      mul_le_mul_of_nonneg_left h (abs_nonneg (FoldResidual.gamma T)),
      mul_le_mul_of_nonneg_right poly (sq_nonneg (1+s))]
  · have c : |J.1 4+J.1 5-J.1 1/2|≤(5/2)*M := by
      have e := abs_sub (J.1 4+J.1 5) (J.1 1/2)
      rw [abs_div,show |(2:ℝ)|=2 by norm_num] at e
      linarith only [e,abs_add_le (J.1 4) (J.1 5),coeff 1,coeff 4,coeff 5]
    unfold fastTrapFirst
    rw [show Cubic.alpha T-Cubic.beta T=2*heightShift T by unfold heightShift; ring,
      abs_mul,abs_mul,abs_mul,show |(2:ℝ)|=2 by norm_num,abs_of_nonneg t0,
      abs_div,abs_mul,abs_of_nonneg t0,show |(2:ℝ)|=2 by norm_num]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left qB (by norm_num : (0:ℝ)≤2)) c (abs_nonneg _) (by positivity)
    have h' := mul_le_mul_of_nonneg_right h t0
    have g' := mul_le_mul_of_nonneg_right g t0
    nlinarith only [h',g',mul_le_mul_of_nonneg_left (show t≤1+s by linarith only [ts])
      (show 0≤D*(5*M+1) by positivity),mul_nonneg D0 t0]
  · unfold firstFastSlope
    rw [abs_div,abs_div,show |(4:ℝ)|=4 by norm_num,show |(2:ℝ)|=2 by norm_num]
    have a := abs_sub (2*(J.1 4+J.1 5)) (3*(J.1 0+J.1 1))
    rw [abs_mul,abs_mul,show |(2:ℝ)|=2 by norm_num,show |(3:ℝ)|=3 by norm_num] at a
    linarith only [a,abs_add_le (J.1 4) (J.1 5),abs_add_le (J.1 0) (J.1 1),coeff 0,coeff 1,coeff 4,coeff 5,M0]

theorem aligned_factor_shift_size {H v₀ v₁ : ℝ} (Hp : 0<H)
    (den : |H*v₀/2|≤1/2) :
    |1-alignedFactor H v₀ v₁|≤H*(|v₀|+|v₁|) := by
  let d := 1+H*v₀/2
  have dl : (1/2:ℝ)≤d := by unfold d; linarith only [(abs_le.mp den).1]
  have dp : 0<d := by linarith only [dl]
  have e : 1-alignedFactor H v₀ v₁=(H/2*(v₀+v₁))/d := by
    unfold alignedFactor d
    have de : 2+H*v₀≠0 := by intro e; apply dp.ne'; unfold d; linarith only [e]
    field_simp [de,show 1+H*v₀/2≠0 from dp.ne']; ring
  rw [e,abs_div,abs_of_pos dp,abs_mul,abs_of_pos (half_pos Hp)]
  apply (div_le_iff₀ dp).mpr
  have g := mul_le_mul_of_nonneg_left (abs_add_le v₀ v₁) (show 0≤H/2 by positivity)
  have h := mul_le_mul_of_nonneg_right dl (show 0≤H*(|v₀|+|v₁|) by positivity)
  nlinarith only [g,h]

theorem outside_coarse_signed_defect {ρ : Radii} {n : ℕ} {J : Data ρ} {T : Table n} {w : Wing}
    {r H t s D N C : ℝ} {F : Plane → Plane} {m f p v : ℝ → ℝ}
    (Hp : 0<H) (Hr : H≤r) (r1 : r≤1) (t0 : 0≤t) (ts : t≤s) (D0 : 0≤D) (N0 : 0≤N) (_C0 : 0≤C)
    (den : |H*v t/2|≤1/2) (v₀ : |v t|≤N*(1+s)) (v₁ : |v s|≤N*(1+s))
    (qB : |heightShift T|≤D)
    (lead : |Fold.q10 J.1 (Cubic.alpha T) (Cubic.beta T) t|+
      |FoldResidual.gamma T*FoldResidual.hermite t|≤D*(1+s)^2)
    (defect : |realCellDefect F m f p v H t s|≤C*(1+s)^5*H^3) :
    |signedLocalRemainder J T w r H F m f p v t s|≤(C+2*D*N+D)*(1+s)^5*H^3 := by
  have rp := Hp.trans_le Hr
  have s0 := t0.trans ts
  have s1 : 1≤1+s := by linarith only [s0]
  have a := aligned_factor_shift_size (v₁ := v s) Hp den
  have shift : |(1-alignedFactor H (v t) (v s))*heightShift T*H^2|≤2*D*N*(1+s)*H^3 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg H)]
    have e : |1-alignedFactor H (v t) (v s)|≤2*H*N*(1+s) :=
      a.trans (by nlinarith only [mul_le_mul_of_nonneg_left (add_le_add v₀ v₁) Hp.le])
    exact (mul_le_mul_of_nonneg_right (mul_le_mul e qB (abs_nonneg _) (by positivity)) (sq_nonneg H)).trans_eq (by ring)
  have ld : |outward w*H^3*(r*Fold.q10 J.1 (Cubic.alpha T) (Cubic.beta T) t+
      H*FoldResidual.gamma T*FoldResidual.hermite t)|≤D*(1+s)^2*H^3 := by
    rw [abs_mul,abs_mul,outward_abs,one_mul,abs_of_pos (pow_pos Hp 3)]
    refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (pow_nonneg Hp.le 3)).trans ?_
    rw [abs_mul,abs_of_pos rp,show H*FoldResidual.gamma T*FoldResidual.hermite t=H*(FoldResidual.gamma T*FoldResidual.hermite t) by ring,
      abs_mul,abs_of_pos Hp]
    have a := mul_le_of_le_one_left (abs_nonneg (Fold.q10 J.1 (Cubic.alpha T) (Cubic.beta T) t)) r1
    have b := mul_le_of_le_one_left (abs_nonneg (FoldResidual.gamma T*FoldResidual.hermite t)) (Hr.trans r1)
    nlinarith only [mul_le_mul_of_nonneg_left a (pow_nonneg Hp.le 3),
      mul_le_mul_of_nonneg_left b (pow_nonneg Hp.le 3),mul_le_mul_of_nonneg_left lead (pow_nonneg Hp.le 3)]
  unfold signedLocalRemainder correctedCellDefect
  have bound := (abs_add_le ..).trans (add_le_add ((abs_sub ..).trans (add_le_add defect shift)) ld)
  have p1 := pow_le_pow_right₀ s1 (show 1≤5 by decide)
  have p2 := pow_le_pow_right₀ s1 (show 2≤5 by decide)
  rw [pow_one] at p1
  nlinarith only [bound,mul_le_mul_of_nonneg_left p1 (show 0≤2*D*N*H^3 by positivity),
    mul_le_mul_of_nonneg_left p2 (show 0≤D*H^3 by positivity)]

set_option maxHeartbeats 3200000 in
/-- Sharp signed remainder on an actual selected RK cell. All the
inputs are original-class analytic/state/mesh bounds already
available in the parent and the two original remainder-jet lemmas.
There is no residual estimate in the hypotheses beyond the parent's
absolute cubic consistency bound. -/
theorem actual_signed_cell_uniform_bound {ρ Ω : Radii} {G : Set (Data ρ)}
    {n : ℕ} {J : Data ρ} {T : Table n} {w : Wing} {φ : ℝ → ℝ}
    (b : SignedLocalBudget) (bv : b.Valid)
    {r h L d a Db : ℝ} {M : Selection} {Y : Plane → ℝ} {k j : ℕ} {z : ℕ → ℝ} {v : ℝ → ℝ}
    (box : FieldBox Ω ρ G a b.field (1/128)) (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i)
    (hn : normalized G) (hJ : J∈G)
    (rp : 0<r) (dp : 0≤d) (small : StepSmall b.table b.field h)
    (da : d≤a/2) (ep : r^2≤a/2) (lp : |r^2*L|≤a/2)
    (region : b.U.stageRegion=ball 0 d)
    (ord : orderTwo T) (row : A06.RowBound T.1 b.table)
    (inv : A06.RowBound (inverseTable T).1 b.table) (wt : ∑ i, |T.2.1 i|≤b.table)
    (coeff : ∀ i, |J.1 i|≤b.coeff)
    (hc : center J∈Icc b.U.Llo b.U.Lhi) (hl : L∈Icc b.U.Llo b.U.Lhi) (window : |L-center J|≤b.detuning*r)
    (field : ∀ P, 1≤P → |L|≤P^2 → r*(P+2)<b.cutoff →
      LocalRemainderJet (scaledFoldRemainder J w r L) P (b.analytic*r^2*(P+2)^4))
    (qB : |heightShift T|≤b.projection)
    (poly : |q10Constant J T|+|q10Quadratic J T|+(5/4)*|FoldResidual.gamma T|≤b.projection)
    (read : ActualMomentAnalyticReadback J φ b.U w a d r h L b.field Db M Y)
    (chain : PaperStoppedChain T J b.U w d r h L 0 M k z) (hj : j<k)
    (ht : z j∈innerInterval b.U r) (hs : z (j+1)∈innerInterval b.U r) :
    let H := h*r
    let m := scaledReading r (innerHeight M b.U w r) L
    let f := scaledReading r Y L
    let p := spatialSlope J w r L f
    let F := scaledRates J w r L
    let t := z j
    let s := z (j+1)
    (∀ x∈innerInterval b.U r,
      |f x-(foldParabola x+r*radiusGraphJet J w x)|≤b.state*r^2*(1+x)^b.exponent ∧
      |p x-(2*x+r*radiusGraphJetSlope J w x)|≤b.slope*r^2*(1+x)^(b.exponent+1)) →
    (∀ x∈innerInterval b.U r,
      HasDerivWithinAt f (p x) (innerInterval b.U r) x ∧
      (F (x,f x)).2=p x*(F (x,f x)).1 ∧ (1/8:ℝ)≤(F (x,f x)).1 ∧
      |p x|≤8*b.field*pointSizeBudget b.U b.field*(1+x)) →
    |m t-(foldParabola t+r*radiusGraphJet J w t)|≤b.state*r^2*(1+t)^b.exponent →
    |s-t-H/2|≤b.mesh*H*r*(1+s)^7 →
    |v t|≤normalUpper b.U b.field*(1+t) → |v s|≤normalUpper b.U b.field*(1+s) →
    |heightShift T*H^3*((p t+p s)/2-(v t+v s)/2)+
      heightShift T*H^3*outward w*r*(normalFoldPolynomial J t+normalFoldPolynomial J s)/2|≤
        |heightShift T| *H^3*b.normal*r^2*(1+s)^14 →
    |realCellDefect F m f p v H t s|≤b.coarse*(1+s)^5*H^3 →
    |signedLocalRemainder J T w r H F m f p v t s|≤b.error s*H^3*r^2 := by
  dsimp only
  intro profile flow state meshJet v₀ v₁ normal coarse
  let H := h*r
  let m := scaledReading r (innerHeight M b.U w r) L
  let f := scaledReading r Y L
  let p := spatialSlope J w r L f
  let F := scaledRates J w r L
  let t := z j
  let s := z (j+1)
  let P := b.core s
  let S₀ := localCoreSize b.U b.table b.field b.coeff b.state b.detuning b.analytic b.exponent s
  let S := b.sample s
  let W := b.common s
  let N := normalUpper b.U b.field
  let Jm := b.mesh*(1+s)^7
  let Pp := 8*b.field*pointSizeBudget b.U b.field
  let Ds := b.slope*(1+s)^(b.exponent+1)
  have bvalid := bv
  obtain ⟨B1,K0,M0,D0,Ds0,CW0,Mf0,Dn0,Dp0,Mm0,Co0,afp⟩ := bvalid
  have B0 := zero_le_one.trans B1
  have hp := small.positive
  have Hp : 0<H := mul_pos hp rp
  have Hr : H≤r := by unfold H; nlinarith only [mul_le_mul_of_nonneg_right small.upper rp.le]
  have r1 := read.radius_one
  have mesh := chain.mesh j hj
  change s-t ∈ Icc (H/8) (3*H) at mesh
  have ts : t≤s := by linarith only [mesh.1,Hp]
  have t0 := ht.1
  have s0 := hs.1
  have N0 : 0≤N := by unfold N normalUpper pointSizeBudget pointTubeBudget detuningWidth; positivity
  have v0 : |v t|≤N*(1+s) := v₀.trans (mul_le_mul_of_nonneg_left (by linarith only [ts]) N0)
  have den : |H*v t/2|≤1/2 := by
    have tr : r*(1+t)≤1+b.U.δ/2 := by
      have a := (le_div_iff₀ (by positivity : 0<2*r)).mp ht.2
      nlinarith only [a,r1]
    rw [abs_div,abs_mul,abs_of_pos Hp,show |(2:ℝ)|=2 by norm_num]
    apply (div_le_iff₀ (by norm_num : 0<(2:ℝ))).mpr
    have a := mul_le_mul_of_nonneg_left v₀ Hp.le
    have b' := mul_le_mul_of_nonneg_left tr (mul_nonneg hp.le N0)
    unfold H at a
    nlinarith only [a,b',read.normal_small]
  have lead := leading_size_bounds M0 Dp0 t0 ts coeff qB poly
  by_cases core : r*(P+2)<b.cutoff
  · have Pp0 : 0≤Pp := by unfold Pp pointSizeBudget pointTubeBudget detuningWidth; positivity
    have SS : S₀≤S := by
      change S₀≤S₀+Pp*(1+s)+Ds
      nlinarith only [mul_nonneg Pp0 (show 0≤1+s by positivity),mul_nonneg Ds0 (show 0≤(1+s)^(b.exponent+1) by positivity)]
    have fit := local_core_sample_bounds rp r1 B1 K0 M0 D0 CW0 Mf0 t0 ts coeff hc hl state
    obtain ⟨P1,PL,S1,BS,MS,CWS,THS,TS,MfS,tb,lc,st,trav,fit⟩ := fit
    have S1' : 1≤S := S1.trans SS
    have MfS' : b.analytic*(P+2)^4≤S := MfS.trans SS
    have coeff' (i : Fin 7) : |J.1 i|≤S := (coeff i).trans (MS.trans SS)
    have θ : |Fold.theta J.1 (center J)|≤S :=
      (theta_size_from_coefficients M0 coeff hc).trans (THS.trans SS)
    have win : |L-center J|≤S*r := window.trans (mul_le_mul_of_nonneg_right (CWS.trans SS) rp.le)
    have hD : J.1 3+2≠0 := by
      obtain ⟨m,mp,pos⟩ := hn.2.2.1
      exact (mp.trans_le (pos J hJ)).ne'
    have Ejet := local_remainder_jet_mono (field P P1 PL core)
      (show b.analytic*r^2*(P+2)^4≤S*r^2 by nlinarith only [mul_le_mul_of_nonneg_right MfS' (sq_nonneg r)])
    have β := tableau_trap_coefficient_bounds B1 ord row wt
    obtain ⟨Z,eq,out,rx,ry,fastInc⟩ := actual_chain_stage_coefficients_core box hΩ hn hJ rp r1 B0 dp small da ep lp region ord row inv wt
      read.numerical chain hj ht S1' (BS.trans SS) coeff' (tb.trans SS) (lc.trans SS)
      win θ hD (β.1.trans (TS.trans SS)) (β.2.trans (TS.trans SS))
      (st.trans (mul_le_mul_of_nonneg_right SS (sq_nonneg r))) Ejet (trav.trans SS) fit
    have sub : Icc t s⊆innerInterval b.U r := Icc_subset_Icc ht.1 hs.2
    have fj (x : ℝ) (hx : x∈Icc t s) :
        ‖((x,f x):Plane)‖≤P ∧ |x|≤S ∧ |f x-(foldParabola x+r*radiusGraphJet J w x)|≤S*r^2 := by
      obtain ⟨_,_,_,_,_,_,_,_,_,xb,_,state,_,fit⟩ :=
        local_core_sample_bounds rp r1 B1 K0 M0 D0 CW0 Mf0 (sub hx).1 hx.2 coeff hc hl (profile x (sub hx)).1
      have A0 : 0≤selectedTravelBudget b.table b.field (pointSizeBudget b.U b.field)*(1+x) := by
        unfold selectedTravelBudget physicalTravelBudget pointSizeBudget pointTubeBudget detuningWidth
        have := (sub hx).1
        positivity
      change ‖((x,f x):Plane)‖+selectedTravelBudget b.table b.field (pointSizeBudget b.U b.field)*(1+x)≤P at fit
      exact ⟨by linarith only [fit,A0],xb.trans SS,state.trans (mul_le_mul_of_nonneg_right SS (sq_nonneg r))⟩
    have pb (x : ℝ) (hx : x∈Icc t s) : |p x|≤S := (flow x (sub hx)).2.2.2.trans (by
      change Pp*(1+x)≤S₀+Pp*(1+s)+Ds
      have d := mul_le_mul_of_nonneg_left (show 1+x≤1+s by linarith only [hx.2]) Pp0
      nlinarith only [d,zero_le_one.trans S1,mul_nonneg Ds0 (show 0≤(1+s)^(b.exponent+1) by positivity)])
    have pjet (x : ℝ) (hx : x∈Icc t s) :
        |p x-(2*x+r*radiusGraphJetSlope J w x)|≤S*r^2 := (profile x (sub hx)).2.trans (by
      have e := pow_le_pow_left₀ (show 0≤1+x by have := (sub hx).1; positivity)
        (show 1+x≤1+s by linarith only [hx.2]) (b.exponent+1)
      have e' := mul_le_mul_of_nonneg_left e (mul_nonneg Ds0 (sq_nonneg r))
      have f : Ds≤S := by
        change Ds≤S₀+Pp*(1+s)+Ds
        nlinarith only [zero_le_one.trans S1,mul_nonneg Pp0 (show 0≤1+s by positivity)]
      nlinarith only [e',mul_le_mul_of_nonneg_right f (sq_nonneg r)])
    have mc : 0≤Jm := by unfold Jm; positivity
    have flowC := actual_flow_cell_coefficients Hp Hr r1 S1' mc ts mesh.2
      (by dsimp [Jm]; exact meshJet.trans_eq (by ring)) coeff' θ win hD Ejet (fun x hx => (fj x hx).1)
      (fun x hx => (fj x hx).2.1) pb (fun x hx => (fj x hx).2.2) pjet
      (fun x hx => ((flow x (sub hx)).1).mono sub)
      (fun x hx => (flow x (sub hx)).2.1) (fun x hx => (flow x (sub hx)).2.2.1)
    have nerr := normal_numerator_at_target J T w Hp Hr
      (show 0≤|heightShift T| *b.normal*(1+s)^14 by positivity) t0 ts mesh.2
      (normal.trans_eq (by ring))
    have normalW : |heightShift T| *b.normal*(1+s)^14+6*|heightShift T| *|J.1 1| *s≤b.normalTarget s := by
      unfold SignedLocalBudget.normalTarget
      have a := mul_le_mul_of_nonneg_right qB (show 0≤b.normal*(1+s)^14 by positivity)
      have c := mul_le_mul qB (coeff 1) (abs_nonneg _) Dp0
      nlinarith only [a,mul_le_mul_of_nonneg_right c (show 0≤6*s by positivity)]
    have cap (u : ℝ) (hu : u∈b.terms s) : u≤W := SignedLocalBudget.term_le_common bv s0 hu
    have W1 : 1≤W := SignedLocalBudget.common_one bv s0
    have capS : S≤W := cap S (by simp [SignedLocalBudget.terms,S])
    have capX : actualStageErrorBudget S≤W := cap _ (by simp [SignedLocalBudget.terms,S])
    have capA : actualFastIncrementBudget S≤W := cap _ (by simp [SignedLocalBudget.terms,S])
    have capC : actualChordBudget S Jm≤W := cap _ (by simp [SignedLocalBudget.terms,S,Jm])
    have capI : actualSlopeIncrementBudget S Jm≤W := cap _ (by simp [SignedLocalBudget.terms,S,Jm])
    have capP : S+profileLinearSlopeBudget S+3≤W := cap _ (by simp [SignedLocalBudget.terms,S])
    have capV : N*(1+s)≤W := cap _ (by simp [SignedLocalBudget.terms,N])
    have capN : b.normalTarget s≤W := cap _ (by simp [SignedLocalBudget.terms])
    have capL : b.leading s≤W := cap _ (by simp [SignedLocalBudget.terms])
    have ls : b.projection*(1+s)^2≤b.leading s := by
      unfold SignedLocalBudget.leading
      nlinarith only [M0,show 0≤b.projection*(5*b.coeff+1)*(1+s) by positivity]
    have lx : b.projection*(5*b.coeff+1)*(1+s)≤b.leading s := by
      unfold SignedLocalBudget.leading
      nlinarith only [M0,show 0≤b.projection*(1+s)^2 by positivity]
    have la : 3*b.coeff≤b.leading s := by
      unfold SignedLocalBudget.leading
      nlinarith only [show 0≤b.projection*(1+s)^2 by positivity,show 0≤b.projection*(5*b.coeff+1)*(1+s) by positivity]
    let T' := inverseTable (oriented T w)
    let X := (t,m t)
    let Q := (s,m s)
    let Rx := fastStageRemainder T' F H X Q Z
    let Ry := slowStageRemainder T' F H X Q Z
    let Ef := f s-f t-(s-t)/2*(p t+p s)
    let eta := signedLocalRemainder J T w r H F m f p v t s
    have dpos : 1+H*v t/2≠0 := by intro e; linarith only [(abs_le.mp den).1,e]
    have o := outward_table ord row inv wt w
    have hq : heightShift T'=heightShift T := by
      cases w
      · have b := Cubic.inverse_coordinates ord
        unfold T' oriented heightShift
        rw [b.2.1,b.2.2]
      · have b := Cubic.inverse_coordinates ord
        have b' := Cubic.inverse_coordinates b.1
        unfold T' oriented heightShift
        rw [b'.2.1,b'.2.2,b.2.1,b.2.2]
    obtain ⟨ex,ey⟩ := signed_stage_defect o.1 eq out
    rw [hq] at ex
    have id := corrected_defect_numerator (A₀ := (F X).1) (A₁ := (F Q).1) (q := heightShift T) (p₀ := p t) (p₁ := p s) (a₁ := v s)
      (Ef := Ef) (Ey := Ry) dpos ex
    have ident : (1+H*v t/2)*eta =
        Ef-Ry+(p t+p s)/2*Rx-H/4*((F Q).1-(F X).1)*(p s-p t)+
        heightShift T*H^3*((p t+p s)/2-(v t+v s)/2)+
        (1+H*v t/2)*(outward w*H^3*(r*Fold.q10 J.1 (Cubic.alpha T) (Cubic.beta T) t+
          H*FoldResidual.gamma T*FoldResidual.hermite t)) := by
      unfold eta signedLocalRemainder realCellDefect
      rw [mul_add]
      -- Rewrite the vertical trapezoid by its exact stage identity.
      have e : Q.2-X.2-H/2*((F X).2+(F Q).2)=Ry := by exact ey
      rw [e,id]
    have pbar : |(p t+p s)/2|≤W := by
      rw [abs_div,show |(2:ℝ)|=2 by norm_num]
      have b := abs_add_le (p t) (p s)
      nlinarith only [b,pb t ⟨le_rfl,ts⟩,pb s ⟨ts,le_rfl⟩,capS]
    have est := signed_cell_from_coefficients J T w Hp Hr r1 W1 den (v0.trans capV) ident
      (flowC.1.trans (by nlinarith only [mul_le_mul_of_nonneg_right capC (show 0≤H^3*r^2 by positivity)]))
      (rx.trans (by nlinarith only [mul_le_mul_of_nonneg_right capX (show 0≤H^3*r^2 by positivity)]))
      (ry.trans (by nlinarith only [mul_le_mul_of_nonneg_right capX (show 0≤H^3*r^2 by positivity)]))
      (fastInc.trans (by nlinarith only [mul_le_mul_of_nonneg_right capA (show 0≤H*r^2 by positivity)]))
      (flowC.2.1.trans (by nlinarith only [mul_le_mul_of_nonneg_right capI (show 0≤H*r by positivity)]))
      pbar (flowC.2.2.trans (mul_le_mul_of_nonneg_right capP rp.le))
      (nerr.trans (by nlinarith only [mul_le_mul_of_nonneg_right (normalW.trans capN) (show 0≤H^3*r^2 by positivity)]))
      (lead.2.1.trans (lx.trans capL)) (lead.2.2.trans (la.trans capL)) (lead.1.trans (ls.trans capL))
    have e := mul_le_mul_of_nonneg_right (SignedLocalBudget.error_core bv s0) (show 0≤H^3*r^2 by positivity)
    change |eta|≤b.error s*H^3*r^2
    exact est.trans (by change 10*(W+W^2)*H^3*r^2≤_; nlinarith only [e])
  · have coarse' := outside_coarse_signed_defect (w := w) Hp Hr r1 t0 ts Dp0 N0 Co0 den v0 v₁ qB lead.1 coarse
    exact SignedLocalBudget.error_outer bv s0 rp Hp (not_lt.mp core) coarse'

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
