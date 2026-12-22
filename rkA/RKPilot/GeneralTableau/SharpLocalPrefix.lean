module
public import RKPilot.GeneralTableau.SharpLocalSelection

/-! Place the actual stopped-prefix sample in a weighted analytic
core. The size of the core box and every error budget are powers or
polynomials in 1+s, with constants from the original uniform data.
The core restriction is only used for the weighted Cauchy estimate. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Finset Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning FlowLimit
open ActualGluedWingReadback
noncomputable section

theorem tableau_trap_coefficient_bounds {n : ℕ} {T : Table n} {B : ℝ}
    (B1 : 1≤B) (ord : orderTwo T) (row : A06.RowBound T.1 B)
    (wt : ∑ i,|T.2.1 i|≤B) :
    |Cubic.beta T-1/12|≤B^3+1 ∧ |2*Cubic.alpha T-1/6|≤B^3+1 := by
  have B0 := zero_le_one.trans B1
  have cb (i : Fin n) : |T.2.2 i|≤B := by
    rw [← ord.1 i]
    exact (abs_sum_le_sum_abs ..).trans (row i)
  have r (i : Fin n) : |stageRow T T.2.2 i|≤B^2 := by
    unfold stageRow
    apply (abs_sum_le_sum_abs ..).trans
    simp only [abs_mul]
    calc _ ≤ ∑ j, |T.1 i j| * B := sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (cb j) (abs_nonneg _))
         _ ≤ _ := by rw [← sum_mul,pow_two]; exact mul_le_mul_of_nonneg_right (row i) B0
  have m (u : Fin n → ℝ) (ub : ∀ i, |u i|≤B^2) :
      |stageMean T u|≤B^3 := by
    unfold stageMean
    apply (abs_sum_le_sum_abs ..).trans
    simp only [abs_mul]
    calc _ ≤ ∑ i, |T.2.1 i| * B^2 := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ub i) (abs_nonneg _))
         _ ≤ B*B^2 := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right wt (sq_nonneg B)
         _ = _ := by ring
  constructor
  · rw [← contrast_nodes ord,rowContrast,show stageMean T T.2.2=1/2 from ord.2.2]
    have b := (abs_sub (stageMean T (stageRow T T.2.2)) ((1/2:ℝ)/2)).trans
      (add_le_add (m _ r) (show |(1/2:ℝ)/2|≤1 by norm_num))
    exact b
  · rw [← trap_square_nodes]
    refine (abs_sub ..).trans ?_
    have e := m (fun i => (T.2.2 i)^2) (fun i => by
      have b := pow_le_pow_left₀ (abs_nonneg _) (cb i) 2
      rw [sq_abs] at b
      exact (abs_of_nonneg (sq_nonneg _)).trans_le b)
    linarith only [e,show |(1/2:ℝ)|=1/2 by norm_num]

theorem theta_size_from_coefficients {ρ : Radii} {J : Data ρ} {U : Uniform} {M : ℝ}
    (M0 : 0≤M) (coeff : ∀ i, |J.1 i|≤M) (hc : center J ∈ Icc U.Llo U.Lhi) :
    |Fold.theta J.1 (center J)| ≤ M*(3+detuningWidth U) := by
  have f : |J.1 0+J.1 1|≤2*M := (abs_add_le ..).trans (by linarith only [coeff 0,coeff 1])
  have g : |J.1 4+J.1 5|≤2*M := (abs_add_le ..).trans (by linarith only [coeff 4,coeff 5])
  unfold Fold.theta
  refine (abs_add_le ..).trans ?_
  rw [abs_div,abs_div,show |(2:ℝ)|=2 by norm_num,show |(8:ℝ)|=8 by norm_num]
  have c := abs_add_le (J.1 2-J.1 1/2) (J.1 3*center J)
  rw [abs_mul] at c
  have c' := abs_sub (J.1 2) (J.1 1/2)
  rw [abs_div,show |(2:ℝ)|=2 by norm_num] at c'
  have d := mul_le_mul (coeff 3) (detuning_le_width hc) (abs_nonneg _) M0
  have e := abs_sub (3*(J.1 0+J.1 1)) (2*(J.1 4+J.1 5))
  rw [abs_mul,abs_mul,show |(3:ℝ)|=3 by norm_num,show |(2:ℝ)|=2 by norm_num] at e
  have cB : |J.1 2-J.1 1/2+J.1 3*center J|≤(3/2)*M+M*detuningWidth U := by
    linarith only [c,c',d,coeff 1,coeff 2]
  have eB : |3*(J.1 0+J.1 1)-2*(J.1 4+J.1 5)|≤10*M := by linarith only [e,f,g]
  nlinarith only [cB,eB,M0,mul_nonneg M0 (detuningWidth_nonneg U)]

def localCoreWidth (U : Uniform) (B K M D : ℝ) (p : ℕ) (s : ℝ) : ℝ :=
  (3+detuningWidth U+M*(6+detuningWidth U)+D+
    selectedTravelBudget B K (pointSizeBudget U K))*(1+s)^(max p 3)

def localCoreSize (U : Uniform) (B K M D CW Mf : ℝ) (p : ℕ) (s : ℝ) : ℝ :=
  let P := localCoreWidth U B K M D p s
  1+P+B+M+CW+M*(3+detuningWidth U)+B^3+1+D*(1+s)^p+Mf*(P+2)^4

theorem local_core_sample_bounds {ρ : Radii} {J : Data ρ} {U : Uniform} {w : Wing}
    {r L B K M D CW Mf t s y : ℝ} {p : ℕ}
    (rp : 0<r) (r1 : r≤1) (B1 : 1≤B) (K0 : 0≤K) (M0 : 0≤M) (D0 : 0≤D)
    (CW0 : 0≤CW) (Mf0 : 0≤Mf) (t0 : 0≤t) (ts : t≤s)
    (coeff : ∀ i, |J.1 i|≤M) (hc : center J ∈ Icc U.Llo U.Lhi)
    (hl : L ∈ Icc U.Llo U.Lhi)
    (state : |y-(foldParabola t+r*radiusGraphJet J w t)|≤D*r^2*(1+t)^p) :
    let P := localCoreWidth U B K M D p s
    let S := localCoreSize U B K M D CW Mf p s
    1≤P ∧ |L|≤P^2 ∧ 1≤S ∧ B≤S ∧ M≤S ∧ CW≤S ∧
      M*(3+detuningWidth U)≤S ∧ B^3+1≤S ∧
      Mf*(P+2)^4≤S ∧ |t|≤S ∧ |center J|≤S ∧
      |y-(foldParabola t+r*radiusGraphJet J w t)|≤S*r^2 ∧
      selectedTravelBudget B K (pointSizeBudget U K)*(1+t)≤S ∧
      ‖((t,y):Plane)‖+selectedTravelBudget B K (pointSizeBudget U K)*(1+t)≤P := by
  dsimp only
  let b := selectedTravelBudget B K (pointSizeBudget U K)
  let P := localCoreWidth U B K M D p s
  let S := localCoreSize U B K M D CW Mf p s
  let A := 3+detuningWidth U+M*(6+detuningWidth U)+D+b
  let q := max p 3
  have s0 := t0.trans ts
  have c : 0≤detuningWidth U := detuningWidth_nonneg U
  have B0 := zero_le_one.trans B1
  have b0 : 0≤b := by unfold b selectedTravelBudget physicalTravelBudget pointSizeBudget pointTubeBudget detuningWidth; positivity
  have m0 : 0≤M*(6+detuningWidth U) := by positivity
  have t1 : 1≤1+t := by linarith
  have s1 : 1≤1+s := by linarith
  have pw₁ : 1≤(1+s)^q := one_le_pow₀ s1
  have pw (k : ℕ) (hk : k≤q) : (1+t)^k≤(1+s)^q :=
    (pow_le_pow_left₀ (by positivity) (by linarith only [ts]) k).trans (pow_le_pow_right₀ s1 hk)
  have pw1 : 1+t≤(1+s)^q := by simpa using pw 1 (by dsimp [q]; omega)
  have pwp := pw p (le_max_left ..)
  have pw2 := pw 2 (show 2≤q by dsimp [q]; omega)
  have pw3 := pw 3 (le_max_right ..)
  have Aq : 0≤A := by unfold A; positivity
  have Pq : P=A*(1+s)^q := rfl
  have P1 : 1≤P := by
    have a : 1≤A := by unfold A; linarith only [c,m0,D0,b0]
    rw [Pq]
    exact (one_mul (1:ℝ)).symm.trans_le (mul_le_mul a pw₁ zero_le_one Aq)
  have Pl : detuningWidth U≤P := by
    have e : detuningWidth U≤A := by unfold A; linarith only [m0,D0,b0]
    rw [Pq]
    exact (mul_le_mul e pw₁ zero_le_one Aq).trans_eq' (by ring)
  have PS : P≤S := by
    unfold S localCoreSize
    change P≤1+P+B+M+CW+M*(3+detuningWidth U)+B^3+1+D*(1+s)^p+Mf*(P+2)^4
    nlinarith only [B0,M0,CW0,show 0≤M*(3+detuningWidth U) by positivity,
      show 0≤B^3 by positivity,show 0≤D*(1+s)^p by positivity,show 0≤Mf*(P+2)^4 by positivity]
  have x0 : 0≤P := zero_le_one.trans P1
  have S1 : 1≤S := P1.trans PS
  have yb : |y|≤(1+M*(6+detuningWidth U)+D)*(1+s)^q := by
    have f : |foldParabola t|≤(1+t)^2 := by
      unfold foldParabola
      rw [show t^2-(1/2:ℝ)=t^2-1/2 by rfl]
      refine (abs_sub ..).trans ?_
      rw [abs_of_nonneg (sq_nonneg _),show |(1/2:ℝ)|=1/2 by norm_num]
      nlinarith only [t0]
    have g := radius_graph_size (w := w) M0 coeff hc t0
    have e := (abs_le.mp state)
    have a : |y|≤|y-(foldParabola t+r*radiusGraphJet J w t)|+
        (|foldParabola t|+r*|radiusGraphJet J w t|) := by
      have h := abs_sub_le y (foldParabola t+r*radiusGraphJet J w t) 0
      rw [sub_zero,sub_zero] at h
      have b := abs_add_le (foldParabola t) (r*radiusGraphJet J w t)
      rw [abs_mul,abs_of_pos rp] at b
      linarith only [h,b]
    have r2 : r^2≤1 := by nlinarith only [mul_le_mul r1 r1 rp.le zero_le_one]
    have d := mul_le_mul_of_nonneg_right r2 (show 0≤D*(1+t)^p by positivity)
    have g' := mul_le_mul r1 g (abs_nonneg _) zero_le_one
    nlinarith only [a,state,d,g',f,pw2,mul_le_mul_of_nonneg_left pw3 m0,mul_le_mul_of_nonneg_left pwp D0]
  have Xb : ‖((t,y):Plane)‖+b*(1+t)≤P := by
    have z : 0≤1+M*(6+detuningWidth U)+D := by positivity
    have sx : ‖((t,y):Plane)‖≤(1+M*(6+detuningWidth U)+D)*(1+s)^q := by
      rw [norm_prod_le_iff]
      refine ⟨?_,yb⟩
      rw [show ‖t‖=t by rw [Real.norm_eq_abs,abs_of_nonneg t0]]
      have u := mul_le_mul_of_nonneg_right (show 1≤1+M*(6+detuningWidth U)+D by linarith only [m0,D0])
        (show 0≤(1+s)^q by positivity)
      linarith only [u,pw1]
    rw [Pq]
    unfold A
    nlinarith only [sx,mul_le_mul_of_nonneg_left pw1 b0,show 0≤(2+detuningWidth U)*(1+s)^q by positivity]
  have tz : |t|≤P := by
    have f : |t|≤‖((t,y):Plane)‖ := norm_fst_le ((t,y):Plane)
    nlinarith only [f,Xb,mul_nonneg b0 (show 0≤1+t by positivity)]
  have tb : b*(1+t)≤P := by nlinarith only [Xb,norm_nonneg ((t,y):Plane)]
  have l : |L|≤P^2 := (detuning_le_width hl).trans (Pl.trans (by nlinarith only [mul_le_mul_of_nonneg_left P1 x0]))
  have Bcap : D*(1+s)^p≤S := by
    unfold S localCoreSize
    change _≤1+P+B+M+CW+M*(3+detuningWidth U)+B^3+1+D*(1+s)^p+Mf*(P+2)^4
    nlinarith only [x0,B0,M0,CW0,show 0≤M*(3+detuningWidth U) by positivity,show 0≤B^3 by positivity,
      show 0≤Mf*(P+2)^4 by positivity]
  have cap (v : ℝ) (hv : v≤1+P+B+M+CW+M*(3+detuningWidth U)+B^3+1+Mf*(P+2)^4) : v≤S := by
    unfold S localCoreSize
    change _≤1+P+B+M+CW+M*(3+detuningWidth U)+B^3+1+D*(1+s)^p+Mf*(P+2)^4
    nlinarith only [hv,show 0≤D*(1+s)^p by positivity]
  have mθ : 0≤M*(3+detuningWidth U) := by positivity
  have q0 : 0≤B^3 := by positivity
  have f0 : 0≤Mf*(P+2)^4 := by positivity
  refine ⟨P1,l,S1,cap B (by linarith only [x0,B0,M0,CW0,mθ,q0,f0]),
    cap M (by linarith only [x0,B0,M0,CW0,mθ,q0,f0]),
    cap CW (by linarith only [x0,B0,M0,CW0,mθ,q0,f0]),
    cap _ (by linarith only [x0,B0,M0,CW0,mθ,q0,f0]),
    cap _ (by linarith only [x0,B0,M0,CW0,mθ,q0,f0]),
    cap _ (by linarith only [x0,B0,M0,CW0,mθ,q0,f0]),tz.trans PS,
    (detuning_le_width hc).trans (Pl.trans PS),?_,tb.trans PS,Xb⟩
  have e := pow_le_pow_left₀ (show 0≤1+t by positivity) (show 1+t≤1+s by linarith only [ts]) p
  exact state.trans (by
    have h := mul_le_mul_of_nonneg_left e (mul_nonneg D0 (sq_nonneg r))
    have a := mul_le_mul_of_nonneg_right Bcap (sq_nonneg r)
    nlinarith only [h,a])

/-- Uniform first-radius profile budget used below, including the
localized actual numerical ordinate error from the parent prefix. -/
def prefixStateProfileBudget (U : Uniform) (d M A CW Bt Kb Db Kf : ℝ) (p : ℕ) : ℝ :=
  let b := U.δ/2
  let G₁ := A+2*CW*(1+2*M)
  let G₂ := d+b^2+1+M*(6+detuningWidth U)*(1+b)^3
  G₁*gaussianBudget 2 (max p 2)+G₂*(4/b^2+2/((2/3)*b^2))^3+
    localizedStateBudget U Bt Kb Db Kf

set_option maxHeartbeats 2000000 in
/-- Actual original-class retained-prefix signed stage coefficients
on the weighted core, with explicit polynomial budgets. The field
input is precisely the proved uniform_scaled_fold_remainder_jet
specialized to this J,w,r,L; the first-radius height profile is
derived here, not an assumed polynomial wing. -/
theorem actual_prefix_core_stage_bounds {ρ Ω : Radii} {G : Set (Data ρ)}
    {n n₀ : ℕ} {J : Data ρ} {T : Table n} {T₀ : Table n₀}
    {U : Uniform} {φ : ℝ → ℝ} {w : Wing}
    {d r h Hf C ℓ B Bll Bm Bv KΓ Kf Df a K E c a' M₀ A CW L b Kb Db Bt af Mf : ℝ}
    {p : ℕ} {Y : Wing → Plane → ℝ} {M : Selection}
    (box : FieldBox Ω ρ G b Kb (1/128)) (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i)
    (hn : normalized G) (hj : J ∈ G) (valid : U.valid)
    (pair : TransverseMatchingPair T₀ J φ U d r Hf C ℓ B Bll Bm Bv KΓ Kf Df a K E c Y)
    (data : ValueDataBounds J a' M₀) (ap : 0<a) (ap' : 0<a')
    (rp : 0<r) (dp : 0≤d) (K0 : 0≤K) (C0 : 0≤C) (M00 : 0≤M₀)
    (A0 : 0≤A) (CW0 : 0≤CW) (Mf0 : 0≤Mf) (Bt1 : 1≤Bt) (Db0 : 0≤Db) (Kf0 : 0≤Kf)
    (majorant : ∀ z≥0, valueGlobalBudget U d K C M₀ (min a a') (1+z)≤A*(1+z)^p)
    (domain : ∀ w, ∀ v ∈ innerDomain U r, coords (innerPoint w r (Y w) v) (r^2) (r^2*v.2) ∈ disc ρ)
    (hl : L ∈ Icc U.Llo U.Lhi) (hc : center J ∈ Icc U.Llo U.Lhi) (window : |L-center J|≤CW*r)
    (small : StepSmall Bt Kb h) (da : d≤b/2) (ep : r^2≤b/2) (lp : |r^2*L|≤b/2)
    (region : U.stageRegion=ball 0 d) (ord : orderTwo T) (row : A06.RowBound T.1 Bt)
    (inv : A06.RowBound (inverseTable T).1 Bt) (wt : ∑ i, |T.2.1 i|≤Bt)
    (field : ∀ P, 1≤P → |L|≤P^2 → r*(P+2)<af →
      LocalRemainderJet (scaledFoldRemainder J w r L) P (Mf*r^2*(P+2)^4))
    (pref : ActualMomentPrefix T J U w d r h L Bt Kb Db Kf K C a M (Y w))
    (read : ActualMomentAnalyticReadback J φ U w b d r h L Kb Db M (Y w)) :
    let D := prefixStateProfileBudget U d M₀ A CW Bt Kb Db Kf p
    let q := max (max p 2) 6
    ∃ k z N, PaperStoppedChain T J U w d r h L 0 M k z ∧ N≤k ∧ 0<N ∧
      U.δ/(4*r)≤z N ∧ (∀ j<N, z j<U.δ/(4*r)) ∧ (∀ j≤N,z j∈innerInterval U r) ∧
      ∀ j<N,
        let H := h*r
        let t := z j
        let s := z (j+1)
        let P := localCoreWidth U Bt Kb M₀ D q s
        let S := localCoreSize U Bt Kb M₀ D CW Mf q s
        let T' := inverseTable (oriented T w)
        let V := scaledRates J w r L
        let m := scaledReading r (innerHeight M U w r) L
        r*(P+2)<af →
        ∃ Z : Fin n → Plane, Stages T'.1 V H (t,m t) Z ∧ (s,m s)=stepOutput T'.2.1 V H (t,m t) Z ∧
          |fastStageRemainder T' V H (t,m t) (s,m s) Z-
            H^3*(outward w*r*fastTrapFirst J T t-H*outward w*FoldResidual.gamma T*t/2)|≤
              actualStageErrorBudget S*H^3*r^2 ∧
          |slowStageRemainder T' V H (t,m t) (s,m s) Z-
            H^3*(outward w*r*slowTrapFirst J T-H*outward w*FoldResidual.gamma T/4)|≤
              actualStageErrorBudget S*H^3*r^2 ∧
          |(V (s,m s)).1-(V (t,m t)).1-H*(outward w*r*firstFastSlope J/2)|≤
            actualFastIncrementBudget S*H*r^2 := by
  dsimp only
  let D := prefixStateProfileBudget U d M₀ A CW Bt Kb Db Kf p
  let q := max (max p 2) 6
  let m := scaledReading r (innerHeight M U w r) L
  let f := scaledReading r (Y w) L
  let Bstate := localizedStateBudget U Bt Kb Db Kf
  let b₀ := U.δ/2
  let G₁ := A+2*CW*(1+2*M₀)
  let G₂ := d+b₀^2+1+M₀*(6+detuningWidth U)*(1+b₀)^3
  let Df₀ := G₁*gaussianBudget 2 (max p 2)+G₂*(4/b₀^2+2/((2/3)*b₀^2))^3
  have Kb0 := zero_le_one.trans box.bound_one
  have Bt0 := zero_le_one.trans Bt1
  have S0 : 0≤Bstate := localizedStateBudget_nonneg U Bt0 Kb0 Db0 Kf0
  have D0 : 0≤Df₀ := by
    have := (gaussianBudget_pos (by norm_num : 0<(2:ℝ)) (max p 2)).le
    have := valid.1
    have := detuningWidth_nonneg U
    unfold Df₀ G₁ G₂ b₀
    positivity
  have P0 : 0≤D := by change 0≤Df₀+Bstate; positivity
  have flow := actual_flow_first_radius_jet hn hj valid pair data ap ap' rp read.radius_one read.expanding dp K0 C0
    M00 A0 CW0 majorant domain hl hc window w
  obtain ⟨k,z,N,v,chain,Nk,Np,stop,first,nodes,_,loc,_,_,_,_,_,_,_,_,_⟩ := pref.transport
  refine ⟨k,z,N,chain,Nk,Np,stop,first,nodes,?_⟩
  intro j hjN core
  let t := z j
  let s := z (j+1)
  let P := localCoreWidth U Bt Kb M₀ D q s
  let S := localCoreSize U Bt Kb M₀ D CW Mf q s
  have ht := nodes j hjN.le
  have hs := nodes (j+1) (by omega)
  have ts : t≤s := by
    have e := (chain.mesh j (hjN.trans_le Nk)).1
    have h := mul_pos small.positive rp
    dsimp [t,s]
    linarith only [e,h]
  have yjet : |m t-(foldParabola t+r*radiusGraphJet J w t)|≤D*r^2*(1+t)^q := by
    have fjet := (flow t ht).1
    change |f t-(foldParabola t+r*radiusGraphJet J w t)|≤Df₀*r^2*(1+t)^q at fjet
    have b := loc j hjN.le
    change |m t-f t|≤Bstate*r^2*(1+t)^5 at b
    have a := pow_le_pow_right₀ (show 1≤1+t by linarith only [ht.1]) (show 5≤q by dsimp [q]; omega)
    have bb := b.trans (mul_le_mul_of_nonneg_left a (by positivity : 0≤Bstate*r^2))
    exact ((abs_sub_le _ _ _).trans (add_le_add bb fjet)).trans_eq (by change _=(Df₀+Bstate)*r^2*(1+t)^q; ring)
  obtain ⟨P1,PL,S1,BS,MS,CWS,THS,TS,MfS,tsz,csz,st,trav,fit⟩ :=
    local_core_sample_bounds rp read.radius_one Bt1 Kb0 M00 P0 CW0 Mf0 ht.1 ts data.coeff hc hl yjet
  have β := tableau_trap_coefficient_bounds Bt1 ord row wt
  have th := theta_size_from_coefficients M00 data.coeff hc
  have hD : J.1 3+2≠0 := by
    obtain ⟨m,mp,pos⟩ := hn.2.2.1
    exact (mp.trans_le (pos J hj)).ne'
  have je := local_remainder_jet_mono (field P P1 PL core)
    (show Mf*r^2*(P+2)^4≤S*r^2 by nlinarith only [mul_le_mul_of_nonneg_right MfS (sq_nonneg r)])
  exact actual_chain_stage_coefficients_core box hΩ hn hj rp read.radius_one Bt0 dp small da ep lp region ord row inv wt
    read.numerical chain (hjN.trans_le Nk) ht S1 BS (fun i => (data.coeff i).trans MS) tsz csz
    (window.trans (mul_le_mul_of_nonneg_right CWS rp.le)) (th.trans THS) hD (β.1.trans TS) (β.2.trans TS)
    st je trav fit

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
