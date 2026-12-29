module
public import RKPilot.GeneralTableau.MatchedCommonActualBridgeLaunch
import all RKPilot.GeneralTableau.InnerProjectionJet
import all RKPilot.GeneralTableau.MatchedCommonBridgeNormalIncrement

/-! R20. First variation of the canonical physical step, in the original
outward-distance/divided-height coordinates. The small vertical remainder
comes from the actual simultaneous stages, not a second graph selection. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

def bridgeCellInput (w : Wing) (L : ℝ) (q : Plane) : State :=
  (base w L q.1,q.2)

def bridgeCellDirection (w : Wing) (a : Plane) : State :=
  ((outward w*a.1,0),a.2)

def canonicalScaledCell {n : ℕ} (T : Table n) (w : Wing) (ν h L : ℝ) (q : Plane) : Plane :=
  let y := scaledDividedMap (oriented T w) ν (w.sign*h) (bridgeCellInput w L q)
  (outward w*y.1.1,y.2)

theorem bridge_cell_direction_norm (w : Wing) (a : Plane) :
    ‖bridgeCellDirection w a‖=‖a‖ := by
  cases w <;> simp [bridgeCellDirection,outward,Prod.norm_def,Real.norm_eq_abs]

private theorem bridge_cell_input_line (w : Wing) (L : ℝ) (q a : Plane) (t : ℝ) :
    bridgeCellInput w L (q+t • a)=bridgeCellInput w L q+t • bridgeCellDirection w a := by
  unfold bridgeCellInput bridgeCellDirection base
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp [smul_eq_mul]; ring
  · simp
  · rfl

private theorem bridge_line_derivative {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E→F} {p a : E}
    (reg : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t : ℝ=>f (p+t • a)) (fderiv ℝ f p a) 0 := by
  let line := fun t : ℝ=>p+t • a
  have ld : HasDerivAt line a 0 := by
    simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const a).const_add p
  have f' : HasFDerivAt f (fderiv ℝ f p) (line 0) := by simpa [line] using reg.hasFDerivAt
  exact f'.comp_hasDerivAt 0 ld

/-- Quantitative base column and weighted normal remainder, before
restriction to the retained tube. -/
theorem canonical_scaled_cell_direction {n : ℕ} {T : Table n} {w : Wing}
    {r h L P Bt K : ℝ} {q : Plane}
    (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1)
    (P1 : 1≤P) (Bt1 : 1≤Bt) (K1 : 1≤K)
    (pq : ‖bridgeCellInput w L q‖≤P)
    (small : h*Bt*K≤1/4) (smallP : h*Bt*(4*P)≤1/2)
    (ord : orderTwo (oriented T w)) (row : A06.RowBound (oriented T w).1 Bt)
    (wt : ∑ i, |(oriented T w).2.1 i|≤Bt)
    (bound : ∀ p : State, ‖p‖≤P+1 → ∀ u : Plane, ‖u‖≤1 → ‖scaledStageRate (r^2) p u‖≤K)
    (lip : ∀ p s : State, ‖p‖≤P+1 → ‖s‖≤P+1 → ∀ u v : Plane, ‖u‖≤1 → ‖v‖≤1 →
      ‖scaledStageRate (r^2) p u-scaledStageRate (r^2) s v‖≤K*max ‖p-s‖ ‖u-v‖)
    (reg : ContDiff ℝ ω (fun a : State×Plane=>scaledStageRate (r^2) a.1 a.2)) :
    let f := canonicalScaledCell T w (r^2) h L
    let C := bridgeNormalRemainderBudget P Bt (2*Bt*K)
    DifferentiableAt ℝ f q ∧
      (∀ a, |(fderiv ℝ f q a).1-a.1|≤(2*Bt*K)*h*r^2*‖a‖) ∧
      ∀ a, ‖a‖≤1 →
        |(fderiv ℝ f q a).2-a.2+2*h*(a.1*(q.2+1/2)+q.1*a.2)|≤
          C*h^2*(|q.1| * |q.2+1/2|+|a.1| * |q.2+1/2|+|q.1| * |a.2|+r^2) := by
  let p := bridgeCellInput w L q
  let τ := w.sign*h
  let A := scaledStageOutput (oriented T w) (r^2) τ
  let f := canonicalScaledCell T w (r^2) h L
  have sg : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  have og : |outward w|=1 := by cases w <;> norm_num [outward]
  have τabs : |τ|=h := by rw [show τ=w.sign*h from rfl,abs_mul,sg,one_mul,abs_of_pos hp]
  have j := scaled_stage_output_regular (T:=oriented T w) (ν:=r^2) (τ:=τ) P1 K1 Bt1
    (by rw [τabs]; exact small) row wt bound lip reg p pq
  have regA : DifferentiableAt ℝ A p := j.1.differentiableAt (by simp)
  have fformula : f=fun b =>
      let u := A (bridgeCellInput w L b)
      (b.1+r^2*outward w*u.1,b.2+u.2-2*(outward w*b.1)*u.1-r^2*u.1^2) := by
    funext b
    unfold f canonicalScaledCell scaledDividedMap bridgeCellInput base A τ
    refine Prod.ext ?_ rfl
    cases w <;> dsimp [outward] <;> ring
  have ar : DifferentiableAt ℝ (fun b=>A (bridgeCellInput w L b)) q :=
    DifferentiableAt.comp (f:=bridgeCellInput w L) (g:=A) q regA (by unfold bridgeCellInput base; fun_prop)
  have fr : DifferentiableAt ℝ f q := by
    rw [fformula]
    have dx : DifferentiableAt ℝ (fun b : Plane=>b.1) q := differentiableAt_fst
    have dy : DifferentiableAt ℝ (fun b : Plane=>b.2) q := differentiableAt_snd
    exact (dx.add (ar.fst.const_mul (r^2*outward w))).prodMk
      (((dy.add ar.snd).sub ((dx.const_mul (outward w)).const_mul 2 |>.mul ar.fst)).sub
        ((ar.fst.pow 2).const_mul (r^2)))
  refine ⟨fr,?_,?_⟩
  · intro a
    let b := bridgeCellDirection w a
    have ad : HasDerivAt (fun t : ℝ=>A (bridgeCellInput w L (q+t • a))) (fderiv ℝ A p b) 0 := by
      have eq : (fun t : ℝ=>A (bridgeCellInput w L (q+t • a)))=(fun t=>A (p+t • b)) := by
        funext t; rw [bridge_cell_input_line]
      rw [eq]
      exact bridge_line_derivative regA
    have f' := bridge_line_derivative (a:=a) fr
    have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 f'
    have du := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 ad
    have id' : HasDerivAt (fun t : ℝ=>(q+t • a).1) a.1 0 := by
      simpa [smul_eq_mul] using (((hasDerivAt_id (0:ℝ)).mul_const a.1).const_add q.1)
    have e : HasDerivAt (fun t : ℝ=>(f (q+t • a)).1)
        (a.1+(r^2*outward w)*(fderiv ℝ A p b).1) 0 := by
      rw [fformula]
      exact id'.add (du.const_mul (r^2*outward w))
    have eq : (fderiv ℝ f q a).1=a.1+(r^2*outward w)*(fderiv ℝ A p b).1 := dx.unique e
    rw [eq,add_sub_cancel_left,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg r),og,mul_one]
    have c := (norm_fst_le (fderiv ℝ A p b)).trans ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right j.2.2 (norm_nonneg b)))
    change |(fderiv ℝ A p b).1|≤_ at c
    rw [τabs,show ‖b‖=‖a‖ from bridge_cell_direction_norm w a] at c
    exact (mul_le_mul_of_nonneg_left c (sq_nonneg r)).trans_eq (by ring)
  · intro a na
    let b := bridgeCellDirection w a
    have jn := canonical_bridge_normal_remainder_line (T:=oriented T w) (ν:=r^2) (τ:=τ) (p:=p) (a:=b)
      (sq_nonneg r) (pow_le_one₀ rp.le r1) hp.le h1 τabs P1 Bt1 K1 pq
      (by rw [show ‖b‖=‖a‖ from bridge_cell_direction_norm w a]; exact na) small smallP ord row wt bound lip reg
    let R := fun t : ℝ=>(scaledDividedMap (oriented T w) (r^2) τ (p+t • b)).2-
      (p+t • b).2-τ*bridgeNormalRate (r^2) (p+t • b)
    have rate (c : Plane) : τ*bridgeNormalRate (r^2) (bridgeCellInput w L c)=
        -(2*h)*(c.1*(c.2+1/2))-τ*r^2*L := by
      cases w <;> dsimp [τ,bridgeNormalRate,bridgeCellInput,base,outward,Wing.sign] <;> ring
    have eqR : R=fun t : ℝ=>(f (q+t • a)).2-(q+t • a).2+
        (2*h)*((q+t • a).1*((q+t • a).2+1/2))+τ*r^2*L := by
      funext t
      unfold R
      rw [←bridge_cell_input_line w L q a t]
      change (f (q+t • a)).2-(q+t • a).2-τ*bridgeNormalRate (r^2) (bridgeCellInput w L (q+t • a))=_
      rw [rate]; ring
    have d := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (bridge_line_derivative (a:=a) fr)
    have d1 : HasDerivAt (fun t : ℝ=>(q+t • a).1) a.1 0 := by
      simpa [smul_eq_mul] using (((hasDerivAt_id (0:ℝ)).mul_const a.1).const_add q.1)
    have d2 : HasDerivAt (fun t : ℝ=>(q+t • a).2) a.2 0 := by
      simpa [smul_eq_mul] using (((hasDerivAt_id (0:ℝ)).mul_const a.2).const_add q.2)
    have D : HasDerivAt R ((fderiv ℝ f q a).2-a.2+2*h*(a.1*(q.2+1/2)+q.1*a.2)) 0 := by
      rw [eqR]
      have e := ((d.sub d2).add (((d1.mul (d2.add_const (1/2:ℝ))).const_mul (2*h)))).add_const (τ*r^2*L)
      simpa [Function.comp_def,add_comm,add_left_comm,add_assoc,mul_comm] using e
    have err := jn.bound 1 le_rfl
    change ‖iteratedFDeriv ℝ 1 R 0‖≤_ at err
    rw [norm_iteratedFDeriv_one,←norm_deriv_eq_norm_fderiv,D.deriv,Real.norm_eq_abs] at err
    simpa [p,b,bridgeCellInput,bridgeCellDirection,bridgeDirectionalWeight,base,abs_mul,og] using err

/-- On the retained centered strip the vertical order-h damping is
preserved after differentiation. In particular the vertical derivative
does not lose a bare O(h²) term at the fold. -/
theorem canonical_scaled_cell_jet {n : ℕ} {T : Table n} {w : Wing}
    {r h L P Bt K Kheight : ℝ} {q : Plane}
    (rp : 0<r) (r1 : r≤1) (hp : 0<h) (h1 : h≤1)
    (P1 : 1≤P) (Bt1 : 1≤Bt) (K1 : 1≤K) (Kh0 : 0≤Kheight)
    (pq : ‖bridgeCellInput w L q‖≤P) (pos : 0<q.1)
    (height : |q.2+1/2|≤Kheight*r) (center : |q.2+1/2|≤1)
    (small : h*Bt*K≤1/4) (smallP : h*Bt*(4*P)≤1/2)
    (ord : orderTwo (oriented T w)) (row : A06.RowBound (oriented T w).1 Bt)
    (wt : ∑ i, |(oriented T w).2.1 i|≤Bt)
    (bound : ∀ p : State, ‖p‖≤P+1 → ∀ u : Plane, ‖u‖≤1 → ‖scaledStageRate (r^2) p u‖≤K)
    (lip : ∀ p s : State, ‖p‖≤P+1 → ‖s‖≤P+1 → ∀ u v : Plane, ‖u‖≤1 → ‖v‖≤1 →
      ‖scaledStageRate (r^2) p u-scaledStageRate (r^2) s v‖≤K*max ‖p-s‖ ‖u-v‖)
    (reg : ContDiff ℝ ω (fun a : State×Plane=>scaledStageRate (r^2) a.1 a.2))
    (vertical : 2*bridgeNormalRemainderBudget P Bt (2*Bt*K)*h≤1) (timeRoom : 2*h*q.1≤1) :
    CellJet (canonicalScaledCell T w (r^2) h L) q r h
      (2*Bt*K+2*Kheight+bridgeNormalRemainderBudget P Bt (2*Bt*K)*(Kheight+2)) := by
  let Cn := bridgeNormalRemainderBudget P Bt (2*Bt*K)
  let C := 2*Bt*K+2*Kheight+Cn*(Kheight+2)
  let f := canonicalScaledCell T w (r^2) h L
  let e := q.2+1/2
  have Cn0 : 0≤Cn := by unfold Cn bridgeNormalRemainderBudget bridgeNormalStageBudget; positivity
  have bt0 : 0≤2*Bt*K := by positivity
  have Cb : 2*Bt*K≤C := by dsimp [C]; nlinarith only [Kh0,Cn0,mul_nonneg Cn0 Kh0]
  have Ch : 2*Kheight+Cn*(Kheight+1)≤C := by dsimp [C]; nlinarith only [Cn0,bt0]
  have Cu : Cn≤C := by dsimp [C]; nlinarith only [bt0,Kh0,Cn0,mul_nonneg Cn0 Kh0]
  obtain ⟨fr,base,cols⟩ := canonical_scaled_cell_direction (T:=T) (w:=w) rp r1 hp h1 P1 Bt1 K1 pq
    small smallP ord row wt bound lip reg
  have r2 : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  refine ⟨fr,?_,?_,?_⟩
  · intro a
    apply (base a).trans
    have b := mul_le_mul_of_nonneg_right Cb (show 0≤h*r^2*‖a‖ by positivity)
    change 2*Bt*K*h*r^2*‖a‖≤C*h*r^2*‖a‖
    nlinarith only [b]
  · have j := cols (1,0) (by norm_num [Prod.norm_def])
    have err : |(fderiv ℝ f q (1,0)).2+2*h*e|≤Cn*h^2*(q.1* |e|+|e|+r^2) := by
      simpa [f,Cn,e,abs_of_pos pos] using j
    have mag := (abs_sub ((fderiv ℝ f q (1,0)).2+2*h*e) (2*h*e))
    rw [add_sub_cancel_right,abs_mul (2*h),abs_of_nonneg (show 0≤2*h by positivity)] at mag
    have w : q.1* |e|+|e|+r^2≤q.1+(Kheight+1)*r := by
      nlinarith only [mul_le_mul_of_nonneg_left center pos.le,height,r2]
    have wh : Cn*h^2*(q.1* |e|+|e|+r^2)≤Cn*h*(q.1+(Kheight+1)*r) := by
      have z := mul_le_mul_of_nonneg_left w (show 0≤Cn*h^2 by positivity)
      have a := mul_le_mul_of_nonneg_right h1 (show 0≤Cn*h*(q.1+(Kheight+1)*r) by positivity)
      nlinarith only [z,a]
    change |(fderiv ℝ f q (1,0)).2|≤C*h*(q.1+r)
    have v := mul_le_mul_of_nonneg_left height (show 0≤2*h by positivity)
    have s := mul_le_mul_of_nonneg_right Ch (show 0≤h*r by positivity)
    have t := mul_le_mul_of_nonneg_right Cu (show 0≤h*q.1 by positivity)
    exact mag.trans (by nlinarith only [err,wh,v,s,t])
  · have j := cols (0,1) (by norm_num [Prod.norm_def])
    have err : |(fderiv ℝ f q (0,1)).2-(1-2*h*q.1)|≤Cn*h^2*(q.1* |e|+q.1+r^2) := by
      have k : |(fderiv ℝ f q (0,1)).2-1+2*h*q.1|≤Cn*h^2*(q.1* |e|+q.1+r^2) := by
        simpa [f,Cn,e,abs_of_pos pos] using j
      rw [show (fderiv ℝ f q (0,1)).2-(1-2*h*q.1)=(fderiv ℝ f q (0,1)).2-1+2*h*q.1 by ring]
      exact k
    have mag := abs_add_le ((fderiv ℝ f q (0,1)).2-(1-2*h*q.1)) (1-2*h*q.1)
    rw [sub_add_cancel,abs_of_nonneg (sub_nonneg.mpr timeRoom)] at mag
    have w : q.1* |e|+q.1+r^2≤2*q.1+r^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left center pos.le]
    have u := mul_le_mul_of_nonneg_left w (show 0≤Cn*h^2 by positivity)
    have loss := mul_le_mul_of_nonneg_right vertical (show 0≤h*q.1 by positivity)
    have nu := mul_le_mul_of_nonneg_right h1 (show 0≤Cn*h*r^2 by positivity)
    change |(fderiv ℝ f q (0,1)).2|≤1-h*q.1/4+C*h*r^2
    have b := mul_le_mul_of_nonneg_right Cu (show 0≤h*r^2 by positivity)
    have hv := mul_nonneg hp.le pos.le
    exact mag.trans (by nlinarith only [err,u,loss,nu,b,hv])

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
