module
public import RKPilot.GeneralTableau.MatchedCommonHermiteMixedStage

/-! R31. The first and second signed-step coefficients of the actual
moving residual cancel jointly. Keep the derivative in the true L
direction and both moving abscissae. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open BridgeDetuning ActualDetuningReadback FlowLimit
open A06 FoldResidual
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The two exact joint balances, obtained from the differentiated
graph law, not from a scalar estimate of its defect. The derivatives
of the lifted slope and curvature are evaluated at the same moving
source. -/
theorem actual_inner_comparator_moving_balances {U : Uniform} {f : Selection} {w : Wing}
    {r L x : ℝ} (D : ActualInnerComparatorDerivatives U f w r L)
    (hx : x∈Icc 0 (U.δ/r)) (vx : ℝ) :
    let j := innerComparatorColumns U f w r L
    let a := j.a x
    let p := j.p x
    let b := j.b x
    let v := actualFlowExcess f w r L x
    let vv := (p-2*x)*vx+j.Q x
    let pd := b*vx+j.Q₁ x
    let bd := j.c x*vx+j.Q₂ x
    let ell := outward w*r*L
    let s := outward w*r
    let d := ell-2*x*v
    let dd := s-2*vx*v-2*x*vv
    a*pd-p*vv=vx-s ∧
    -vv/2-bd*a^2/2+b*a*vv=(pd*d+p*dd)/2 := by
  let j := innerComparatorColumns U f w r L
  let a := j.a x
  let p := j.p x
  let b := j.b x
  let c := j.c x
  let Q := j.Q x
  let Q1 := j.Q₁ x
  let Q2 := j.Q₂ x
  let v := actualFlowExcess f w r L x
  let vv := (p-2*x)*vx+Q
  let pd := b*vx+Q1
  let bd := c*vx+Q2
  let ell := outward w*r*L
  let s := outward w*r
  let d := ell-2*x*v
  let dd := s-2*vx*v-2*x*vv
  have ⟨tangent,curvature,third,mixed,mixed2⟩ := D.identities x hx
  change a*p=x-ell at tangent
  change a*b+(2*x-p)*p=1 at curvature
  change a*c+(2-b)*p+2*(2*x-p)*b=0 at third
  change a*Q1=p*Q-s at mixed
  change a*Q2=b*Q+(2*p-2*x)*Q1 at mixed2
  have av : v=1/2-a := by unfold v actualFlowExcess a j innerComparatorColumns; dsimp only; ring
  have first : a*pd-p*vv=vx-s := by
    unfold pd vv
    linear_combination vx*curvature+mixed
  have second : a*bd-vv*b+(2*vx-pd)*p+(2*x-p)*pd=0 := by
    unfold bd vv pd
    linear_combination vx*third+mixed2
  have de : d= -a*(p-2*x) := by
    unfold d
    rw [av]
    linear_combination tangent
  have dde : dd=vv*(p-2*x)-a*(pd-2*vx) := by
    unfold dd
    rw [av]
    linear_combination first
  refine ⟨first,?_⟩
  change -vv/2-bd*a^2/2+b*a*vv=(pd*d+p*dd)/2
  rw [de,dde]
  linear_combination -(a/2)*second+(vv/2)*curvature

set_option maxHeartbeats 3000000 in
/-- Algebra of the total derivative at a genuine common target. This
lemma is used only with the actual stage rates and the two Taylor
remainders. The H and H² terms cancel by the two joint balances;
the remaining terms retain the source and target velocities. -/
theorem aligned_mixed_cubic_algebra
    {t H a p b c Q Q1 Q2 vx vy vv vl d dd Y Yd Pd Δ P E py Qy : ℝ}
    (Hp : 0<H) (H1 : H≤1) (time : |t|=H)
    (P1 : 1≤P) (E0 : 0≤E)
    (first : a*(b*vx+Q1)-p*vv=vx-vl)
    (second : -vv/2-(c*vx+Q2)*a^2/2+b*a*vv=((b*vx+Q1)*d+p*dd)/2)
    (mesh : Δ=t*(a+Y)) (motion : vy-vx=t*(-vv+Yd)) (ΔB : |Δ|≤5*H)
    (ab : |a|≤P) (pb : |p|≤P) (bb : |b|≤P) (cb : |c|≤P)
    (pdb : |b*vx+Q1|≤E) (bdb : |c*vx+Q2|≤E)
    (vyB : |vy|≤E) (vvB : |vv|≤E)
    (YB : |Y|≤P*H) (Ylin : |Y-t*d/2|≤P*H^2)
    (YdB : |Yd|≤E*H) (PdB : |Pd|≤E*H) (Ydlin : |Yd-t*dd/2|≤E*H^2)
    (TaylorP : |py-p-b*Δ-c*Δ^2/2|≤P*H^3)
    (TaylorQ : |Qy-Q-Q1*Δ-Q2*Δ^2/2|≤E*H^3) :
    |p*vx+Q+t*(vx-vl)+t^2*(-vv/2+Pd)-(py*vy+Qy)|≤40*P^2*E*H^3 := by
  let pd := b*vx+Q1
  let bd := c*vx+Q2
  let dp := py-p-b*Δ-c*Δ^2/2
  let dq := Qy-Q-Q1*Δ-Q2*Δ^2/2
  let e1 := -t*p*(Yd-t*dd/2)
  let e2 := -t*pd*(Y-t*d/2)
  let e3 := t^2*Pd
  let e4 := -b*t^2*((a+Y)*Yd-Y*vv)
  let e5 := -bd*t^2*(2*a+Y)*Y/2
  let e6 := -c*Δ^2*(vy-vx)/2
  let e7 := -dp*vy
  let e8 := -dq
  have H0 := Hp.le
  have P0 := zero_le_one.trans P1
  have t2 : t^2=H^2 := by rw [←sq_abs t,time]
  have id : p*vx+Q+t*(vx-vl)+t^2*(-vv/2+Pd)-(py*vy+Qy)=
      e1+e2+e3+e4+e5+e6+e7+e8 := by
    unfold e1 e2 e3 e4 e5 e6 e7 e8 dp dq pd bd
    rw [show vy=vx+t*(-vv+Yd) by linarith only [motion],mesh]
    linear_combination -t*first+t^2*second
  have b1 : |e1|≤P*E*H^3 := by
    unfold e1
    rw [abs_mul,abs_mul,abs_neg,time]
    calc
      _≤H*P*(E*H^2) := mul_le_mul (mul_le_mul_of_nonneg_left pb H0) Ydlin (abs_nonneg _) (by positivity)
      _=_ := by ring
  have b2 : |e2|≤P*E*H^3 := by
    unfold e2
    rw [abs_mul,abs_mul,abs_neg,time]
    calc
      _≤H*E*(P*H^2) := mul_le_mul (mul_le_mul_of_nonneg_left pdb H0) Ylin (abs_nonneg _) (by positivity)
      _=_ := by ring
  have b3 : |e3|≤E*H^3 := by
    unfold e3
    rw [abs_mul,abs_of_nonneg (sq_nonneg t),t2]
    exact (mul_le_mul_of_nonneg_left PdB (sq_nonneg H)).trans_eq (by ring)
  have Y0 : |Y|≤P := YB.trans (mul_le_of_le_one_right P0 H1)
  have aY : |a+Y|≤2*P := (abs_add_le ..).trans (by linarith only [ab,Y0])
  have a2Y : |2*a+Y|≤3*P := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [ab,Y0]
  have b4 : |e4|≤3*P^2*E*H^3 := by
    have num : |(a+Y)*Yd-Y*vv|≤3*P*E*H := by
      refine (abs_sub ..).trans ?_
      rw [abs_mul,abs_mul]
      have e := mul_le_mul aY YdB (abs_nonneg _) (by positivity)
      have f := mul_le_mul YB vvB (abs_nonneg _) (by positivity)
      nlinarith only [e,f]
    unfold e4
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg t),t2]
    calc
      _≤P*H^2*(3*P*E*H) := mul_le_mul (mul_le_mul_of_nonneg_right bb (sq_nonneg H)) num (abs_nonneg _) (by positivity)
      _=_ := by ring
  have b5 : |e5|≤(3/2)*P^2*E*H^3 := by
    unfold e5
    rw [abs_div,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sq_nonneg t),t2]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    calc
      _≤E*H^2*(3*P)*(P*H) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right bdb (sq_nonneg H)) a2Y (abs_nonneg _) (by positivity))
          YB (abs_nonneg _) (by positivity)
      _=_ := by ring
  have dvB : |vy-vx|≤2*E*H := by
    rw [motion,abs_mul,time]
    have q := YdB.trans (mul_le_of_le_one_right E0 H1)
    have e := (abs_add_le (-vv) Yd)
    rw [abs_neg] at e
    nlinarith only [mul_le_mul_of_nonneg_left e H0,mul_le_mul_of_nonneg_left q H0,
      mul_le_mul_of_nonneg_left vvB H0]
  have b6 : |e6|≤25*P*E*H^3 := by
    unfold e6
    rw [abs_div,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sq_nonneg Δ)]
    have dp := pow_le_pow_left₀ (abs_nonneg Δ) ΔB 2
    rw [sq_abs] at dp
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    calc
      _≤P*(5*H)^2*(2*E*H) := mul_le_mul (mul_le_mul cb dp (sq_nonneg _) P0)
        dvB (abs_nonneg _) (by positivity)
      _=_ := by ring
  have b7 : |e7|≤P*E*H^3 := by
    unfold e7
    rw [abs_mul,abs_neg]
    exact (mul_le_mul TaylorP vyB (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have b8 : |e8|≤E*H^3 := by unfold e8; rw [abs_neg]; exact TaylorQ
  rw [id]
  have total := (abs_add_le _ e8).trans (add_le_add
    ((abs_add_le _ e7).trans (add_le_add ((abs_add_le _ e6).trans (add_le_add
    ((abs_add_le _ e5).trans (add_le_add ((abs_add_le _ e4).trans (add_le_add
    ((abs_add_le _ e3).trans (add_le_add ((abs_add_le e1 e2).trans (add_le_add b1 b2)) b3)) b4)) b5)) b6)) b7)) b8)
  have p2 : P≤P^2 := by nlinarith only [mul_le_mul_of_nonneg_right P1 P0]
  have p02 := one_le_pow₀ P1 (n:=2)
  have l1 := mul_le_mul_of_nonneg_right p2 (show 0≤E*H^3 by positivity)
  have l2 := mul_le_mul_of_nonneg_right p02 (show 0≤E*H^3 by positivity)
  nlinarith only [total,l1,l2,show 0≤P^2*E*H^3 by positivity]

set_option maxHeartbeats 2500000 in
/-- Polynomial bookkeeping for the actual mixed stage and flow
Taylor rates. All powers are formed from a scalar weight W≥1,
so this also applies at the physical center where x is small. -/
theorem aligned_mixed_cubic_weighted_bound
    {t H r W B Bf R F a p b c Q Q1 Q2 vx vy vv vl d dd Y Yd Pd Δ py Qy : ℝ}
    (Hp : 0<H) (H1 : H≤1) (time : |t|=H) (rp : 0<r)
    (W1 : 1≤W) (B0 : 0≤B) (_Bf0 : 0≤Bf) (R0 : 0≤R) (F0 : 0≤F)
    (BW : B≤W) (BfW : Bf≤W) (RW : R≤W) (FW : F≤W)
    (first : a*(b*vx+Q1)-p*vv=vx-vl)
    (second : -vv/2-(c*vx+Q2)*a^2/2+b*a*vv=((b*vx+Q1)*d+p*dd)/2)
    (mesh : Δ=t*(a+Y)) (motion : vy-vx=t*(-vv+Yd)) (ΔB : |Δ|≤5*H)
    (ab : |a|≤1) (pb : |p|≤W) (bb : |b|≤32*W^2) (cb : |c|≤1600*W^3)
    (q1B : |Q1|≤32*W^2*r) (q2B : |Q2|≤1600*W^3*r)
    (vxB : |vx|≤W*r) (vyB : |vy|≤W*r) (vvB : |vv|≤4*W^2*r)
    (YB : |Y|≤7*B^4*H*R) (Ylin : |Y-t*d/2|≤30*B^5*H^2*R^2)
    (YdB : |Yd|≤36*B^3*H*R*(4*W^2*r)) (PdB : |Pd|≤36*B^4*H*R*(4*W^2*r))
    (Ydlin : |Yd-t*dd/2|≤400*B^6*H^2*R^2*(4*W^2*r))
    (TaylorP : |py-p-b*Δ-c*Δ^2/2|≤160000*F^4*|Δ|^3)
    (TaylorQ : |Qy-Q-Q1*Δ-Q2*Δ^2/2|≤160000*Bf*r*F^3*|Δ|^3) :
    |p*vx+Q+t*(vx-vl)+t^2*(-vv/2+Pd)-(py*vy+Qy)|≤40*(21000000:ℝ)^3*W^24*H^3*r := by
  let P := 21000000*W^7
  let E := 21000000*r*W^10
  have W0 := zero_le_one.trans W1
  have Wpow (i k : ℕ) (ik : i≤k) : W^i≤W^k := pow_le_pow_right₀ W1 ik
  have lift (i k : ℕ) (ik : i≤k) {c : ℝ} (_c0 : 0≤c) (c1 : c≤21000000) :
      c*W^i≤21000000*W^k := mul_le_mul c1 (Wpow i k ik) (pow_nonneg W0 _) (by norm_num)
  have P1 : 1≤P := by unfold P; nlinarith only [one_le_pow₀ W1 (n:=7)]
  have Eb : 0≤E := by unfold E; positivity
  have pP : |p|≤P := pb.trans (by simpa only [one_mul,pow_one,P] using lift 1 7 (by decide) (c:=1) (by norm_num) (by norm_num))
  have bP : |b|≤P := bb.trans (lift 2 7 (by decide) (by norm_num) (by norm_num))
  have cP : |c|≤P := cb.trans (lift 3 7 (by decide) (by norm_num) (by norm_num))
  have aP : |a|≤P := ab.trans P1
  have liftE (i : ℕ) (ik : i≤10) {c : ℝ} (c0 : 0≤c) (c1 : c≤21000000) :
      c*W^i*r≤E := (mul_le_mul_of_nonneg_right (lift i 10 ik c0 c1) rp.le).trans_eq (by unfold E; ring)
  have vE : |vv|≤E := vvB.trans (liftE 2 (by decide) (by norm_num) (by norm_num))
  have yE : |vy|≤E := vyB.trans (by simpa only [one_mul,pow_one] using liftE 1 (by decide) (c:=1) (by norm_num) (by norm_num))
  have slopeE : |b*vx+Q1|≤E := by
    have bnd : |b*vx+Q1|≤64*W^3*r := by
      refine (abs_add_le ..).trans ?_
      rw [abs_mul]
      have e := mul_le_mul bb vxB (abs_nonneg _) (by positivity)
      have f := mul_le_mul_of_nonneg_right (Wpow 2 3 (by decide)) (show 0≤32*r by positivity)
      nlinarith only [e,q1B,f]
    exact bnd.trans (liftE 3 (by decide) (by norm_num) (by norm_num))
  have curveE : |c*vx+Q2|≤E := by
    have bnd : |c*vx+Q2|≤3200*W^4*r := by
      refine (abs_add_le ..).trans ?_
      rw [abs_mul]
      have e := mul_le_mul cb vxB (abs_nonneg _) (by positivity)
      have f := mul_le_mul_of_nonneg_right (Wpow 3 4 (by decide)) (show 0≤1600*r by positivity)
      nlinarith only [e,q2B,f]
    exact bnd.trans (liftE 4 (by decide) (by norm_num) (by norm_num))
  have YP : |Y|≤P*H := calc
    _≤7*B^4*H*R := YB
    _≤7*W^4*H*W := by gcongr
    _=7*W^5*H := by ring
    _≤P*H := mul_le_mul_of_nonneg_right (lift 5 7 (by decide) (by norm_num) (by norm_num)) Hp.le
  have YlinP : |Y-t*d/2|≤P*H^2 := calc
    _≤30*B^5*H^2*R^2 := Ylin
    _≤30*W^5*H^2*W^2 := by gcongr
    _=30*W^7*H^2 := by ring
    _≤P*H^2 := mul_le_mul_of_nonneg_right (lift 7 7 le_rfl (by norm_num) (by norm_num)) (sq_nonneg H)
  have YdE : |Yd|≤E*H := calc
    _≤36*B^3*H*R*(4*W^2*r) := YdB
    _≤36*W^3*H*W*(4*W^2*r) := by gcongr
    _=144*W^6*r*H := by ring
    _≤E*H := mul_le_mul_of_nonneg_right (liftE 6 (by decide) (by norm_num) (by norm_num)) Hp.le
  have PdE : |Pd|≤E*H := calc
    _≤36*B^4*H*R*(4*W^2*r) := PdB
    _≤36*W^4*H*W*(4*W^2*r) := by gcongr
    _=144*W^7*r*H := by ring
    _≤E*H := mul_le_mul_of_nonneg_right (liftE 7 (by decide) (by norm_num) (by norm_num)) Hp.le
  have YdlinE : |Yd-t*dd/2|≤E*H^2 := calc
    _≤400*B^6*H^2*R^2*(4*W^2*r) := Ydlin
    _≤400*W^6*H^2*W^2*(4*W^2*r) := by gcongr
    _=1600*W^10*r*H^2 := by ring
    _≤E*H^2 := mul_le_mul_of_nonneg_right (liftE 10 le_rfl (by norm_num) (by norm_num)) (sq_nonneg H)
  have Tp : |py-p-b*Δ-c*Δ^2/2|≤P*H^3 := calc
    _≤160000*F^4*|Δ|^3 := TaylorP
    _≤160000*W^4*(5*H)^3 := by gcongr
    _=20000000*W^4*H^3 := by ring
    _≤P*H^3 := mul_le_mul_of_nonneg_right (lift 4 7 (by decide) (by norm_num) (by norm_num)) (pow_nonneg Hp.le 3)
  have Tq : |Qy-Q-Q1*Δ-Q2*Δ^2/2|≤E*H^3 := calc
    _≤160000*Bf*r*F^3*|Δ|^3 := TaylorQ
    _≤160000*W*r*W^3*(5*H)^3 := by gcongr
    _=20000000*W^4*r*H^3 := by ring
    _≤E*H^3 := mul_le_mul_of_nonneg_right (liftE 4 (by decide) (by norm_num) (by norm_num)) (pow_nonneg Hp.le 3)
  have bd := aligned_mixed_cubic_algebra Hp H1 time P1 Eb first second mesh motion ΔB aP pP bP cP
    slopeE curveE yE vE YP YlinP YdE PdE YdlinE Tp Tq
  exact bd.trans_eq (by unfold P E; ring)

/-- Keep the high polynomial exponent factored when returning from
the inner weights to the uniform family constants. -/
theorem mixed_residual_weight_repack (K R H r B Kv : ℝ) :
    40*(21000000:ℝ)^3*(K*R)^24*H^3*r+16*B^5*Kv*H^3*r*R^24 =
      (40*(21000000:ℝ)^3*K^24+16*B^5*Kv)*H^3*r*R^24 := by
  rw [mul_pow]
  ring

/-- The differentiated quartic Hermite term is already of the
required cubic detuning scale (one additional H is harmless). -/
theorem moving_hermite_leading_term_bound {H r R B Kv x vx gamma s : ℝ}
    (Hp : 0<H) (H1 : H≤1) (rp : 0<r) (R1 : 1≤R)
    (B0 : 0≤B) (Kv0 : 0≤Kv) (x0 : 0≤x) (xR : 2*x≤R)
    (sign : |s|=1) (gammaB : |gamma|≤8*B^5) (vxB : |vx|≤Kv*r*R) :
    |s*H^4*gamma*(2*x*vx)|≤16*B^5*Kv*H^3*r*R^24 := by
  rw [abs_mul,abs_mul,abs_mul,sign,one_mul,abs_of_nonneg (pow_nonneg Hp.le 4),
    abs_mul,abs_of_nonneg (by positivity : 0≤2*x)]
  have R0 := zero_le_one.trans R1
  have Rh : R^2≤R^24 := pow_le_pow_right₀ R1 (by decide)
  have H4 : H^4≤H^3 := by
    simpa only [pow_succ H 3] using mul_le_of_le_one_right (pow_nonneg Hp.le 3) H1
  have bd : H^4*|gamma| *(2*x*|vx|)≤8*B^5*Kv*H^4*r*R^2 := calc
    _≤H^4*(8*B^5)*(R*(Kv*r*R)) := by gcongr
    _=_ := by ring
  have a := mul_le_mul H4 Rh (pow_nonneg R0 _) (pow_nonneg Hp.le _)
  exact bd.trans (by nlinarith only [mul_le_mul_of_nonneg_right a (show 0≤8*B^5*Kv*r by positivity),
    show 0≤8*B^5*Kv*H^3*r*R^24 by positivity])

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
