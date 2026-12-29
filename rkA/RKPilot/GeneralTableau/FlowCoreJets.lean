module
public import RKPilot.GeneralTableau.FlowFastDivisor
public import RKPilot.GeneralTableau.FlowMatchingInterface

/-! Uniform compact-inner-window estimates of the genuine coefficients.
The fast divisor is identified from exact flow tangency and the
divided-height secants inherited from the actual stitched RK graphs. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open scoped Topology ContDiff
noncomputable section

def coreScale (U : Uniform) (K t : ℝ) :=
  2*(1+K)*t^2+tubeBudget U+detuningWidth U+t+1

def coreError (U : Uniform) (K C t : ℝ) :=
  K*(coreScale U K t)^3+C*t+1

theorem outward_abs (w : Wing) : |outward w| = 1 := by cases w <;> norm_num [outward]
theorem outward_sq (w : Wing) : outward w^2 = 1 := by cases w <;> norm_num [outward]

/-- All errors are in the actual physical field on a selected wing.
The compact-window coefficient M is independent of J,r,L and of the
choice of the vanishing-step filter. The height is in physical units. -/
structure CoreJets {ρ : Radii} (J : Data ρ) (w : Wing) (r : ℝ) (Y : Plane → ℝ)
    (p : Plane) (M : ℝ) : Prop where
  speed : dividedFast J w r Y p ∈ Icc (1/8:ℝ) 3
  fast : |dividedFast J w r Y p-1/2| ≤ M*r
  height : |Y p/r^2-(p.1^2-1/2)| ≤ M*r
  slow : |(flowRates J w r Y p).2/r-outward w*p.1| ≤ M*r
  fastY : |(heightRateColumn J w r Y p).1+1| ≤ M*r
  slowY : |(heightRateColumn J w r Y p).2| ≤ M
  fastL : |(lambdaRateColumn J w r Y p).1/r-J.1 3*outward w*p.1| ≤ M*r
  slowL : |(lambdaRateColumn J w r Y p).2+1| ≤ M*r

variable {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
  {n : ℕ} {T : Table n} {d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df a b Kbox K t : ℝ}
  {Y : Wing → Plane → ℝ}

private theorem critical_height_parabolic
    (box : FieldBox Ω ρ G b Kbox (1/128)) (hj : J ∈ G)
    {x y s : ℝ} (_sp : 0 < s) (s1 : s ≤ 1) (kp : 0 ≤ K)
    (q : ‖((x,y):Plane)‖ ≤ b) (root : (parts J 0 0 (x,y)).1 = 0)
    (xb : |x| ≤ s) (axis : WeightedFieldBounds J ((x,0),0) s K) :
    |y| ≤ 2*(1+K)*s^2 := by
  have q0 : ‖((x,0):Plane)‖ ≤ b := norm_prod_le_iff.mpr
    ⟨(norm_fst_le ((x,y):Plane)).trans q,by simp [box.radius_pos.le]⟩
  have ins {p : Plane} (hp : ‖p‖ ≤ b) : ‖coords p 0 0‖ ≤ b :=
    coords_le hp (by simpa using box.radius_pos.le) (by simpa using box.radius_pos.le)
  have dist : ‖coords (x,y) 0 0-coords (x,0) 0 0‖ ≤ |y| := by
    simp only [coords_sub,sub_zero]
    apply coords_le
    · rw [Prod.norm_def]
      change max |x-x| |y-0| ≤ |y|
      simp
    · simp
    · simp
  have e := (box.transverse J hj (x,y) (x,0) 0 0 0 0 rfl (ins q) (ins q0)).trans
    (mul_le_mul_of_nonneg_left dist (by norm_num : 0 ≤ (1/128:ℝ)))
  rw [root,add_zero,zero_add] at e
  have fs : |(parts J 0 0 (x,0)).1-x^2| ≤ K*s^3 := by simpa [physicalRates] using axis.fast
  have fv : |(parts J 0 0 (x,0)).1| ≤ (1+K)*s^2 := by
    have sq : x^2 ≤ s^2 := sq_le_sq' (by linarith only [(abs_le.mp xb).1]) (abs_le.mp xb).2
    have s3 : s^3 ≤ s^2 := by nlinarith only [mul_le_of_le_one_right (sq_nonneg s) s1]
    have h := abs_sub_le ((parts J 0 0 (x,0)).1) (x^2) 0
    rw [sub_zero,sub_zero,abs_of_nonneg (sq_nonneg x)] at h
    nlinarith only [h,fs,sq,mul_le_mul_of_nonneg_left s3 kp]
  have ty := abs_sub_le y ((parts J 0 0 (x,0)).1) 0
  rw [sub_zero,sub_zero] at ty
  nlinarith only [ty,e,fv,abs_nonneg y]

set_option maxHeartbeats 1400000 in
/-- Derive the scaled fast, slow and detuning jets on every admitted
bounded window of the actual continuous pair. No polynomial-field
graph or assumed leading height is substituted for the selected one. -/
theorem actual_compact_core_jets
    (box : FieldBox Ω ρ G b Kbox (1/128)) (hj : J ∈ G)
    (valid : U.valid) (region : U.stageRegion = ball 0 d) (da : d ≤ b)
    (crit : critical J U φ) (a1 : a ≤ 1) (k1 : 1 ≤ K) (cp : 0 ≤ C)
    (field : ∀ s ∈ Ioo 0 a, ∀ p, weightedState s p → WeightedFieldBounds J p s K)
    (pair : ContinuousMatchingPair T J φ U d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df Y)
    (rp : 0 < r) (t1 : 1 ≤ t) (cap : t ≤ U.δ/(2*r)) (small : coreScale U K t*r < a) :
    ∀ w, ∀ L ∈ Icc U.Llo U.Lhi, ∀ z ∈ Icc 0 t,
      CoreJets J w r (Y w) (z,L) (103*coreError U K C t) := by
  let q := coreScale U K t
  let E := coreError U K C t
  let s := q*r
  let s₀ := t*r
  have wp := detuningWidth_nonneg U
  have tube0 : 0 ≤ tubeBudget U := by unfold tubeBudget; positivity
  have kp : 0 ≤ K := by linarith
  have tp : 0 ≤ t := by linarith
  have qT : t ≤ q := by dsimp [q,coreScale]; nlinarith only [tube0,wp,mul_nonneg (by linarith : 0 ≤ 2*(1+K)) (sq_nonneg t)]
  have q1 : 1 ≤ q := t1.trans qT
  have qp : 0 < q := zero_lt_one.trans_le q1
  have sp : 0 < s := by dsimp [s]; positivity
  have s₀p : 0 < s₀ := by dsimp [s₀]; positivity
  have s₀s : s₀ ≤ s := mul_le_mul_of_nonneg_right qT rp.le
  have sa : s ∈ Ioo 0 a := ⟨sp,small⟩
  have s1 : s ≤ 1 := small.le.trans a1
  have s₀1 : s₀ ≤ 1 := s₀s.trans s1
  have s₀a : s₀ ∈ Ioo 0 a := ⟨s₀p,s₀s.trans_lt small⟩
  have E0 : 0 ≤ E := by dsimp [E,coreError]; positivity
  have Ek : K*q^3 ≤ E := by dsimp [E,coreError,q]; linarith only [mul_nonneg cp tp]
  have Eq : K*q ≤ E := by
    have q3 : q ≤ q^3 := by nlinarith only [mul_le_mul_of_nonneg_left q1 qp.le,
      mul_le_mul_of_nonneg_left q1 (sq_nonneg q)]
    exact (mul_le_mul_of_nonneg_left q3 kp).trans Ek
  have Eq2 : K*q^2 ≤ E := by
    have q3 : q^2 ≤ q^3 := by nlinarith only [mul_le_mul_of_nonneg_left q1 (sq_nonneg q)]
    exact (mul_le_mul_of_nonneg_left q3 kp).trans Ek
  have Ec : C*t ≤ E := by
    dsimp [E,coreError]
    linarith only [mul_nonneg kp (show 0 ≤ q^3 by positivity)]
  have K_E : K ≤ E := (by simpa using mul_le_mul_of_nonneg_left q1 kp : K ≤ K*q).trans Eq
  have capQ : 2*(1+K)*t^2+tubeBudget U ≤ q^2 := by
    have le : 2*(1+K)*t^2+tubeBudget U ≤ q := by dsimp [q,coreScale]; linarith
    exact le.trans (by nlinarith only [mul_le_mul_of_nonneg_left q1 qp.le])
  have widthQ : detuningWidth U ≤ q^2 := by
    have le : detuningWidth U ≤ q := by
      dsimp [q,coreScale]
      nlinarith only [tube0,tp,mul_nonneg (by linarith : 0 ≤ 2*(1+K)) (sq_nonneg t)]
    exact le.trans (by nlinarith only [mul_le_mul_of_nonneg_left q1 qp.le])
  have squareQ : 1 ≤ q^2 := by nlinarith only [mul_le_mul q1 q1 zero_le_one qp.le]
  intro w L hl
  let x := fun z : ℝ => outward w*(r*z)
  let y := fun z : ℝ => Y w (z,L)/r^2
  let v := fun z : ℝ => dividedReading φ w r (Y w) (z,L)
  let A := fun z : ℝ => dividedFast J w r (Y w) (z,L)
  let g := fun z : ℝ => outward w*((flowRates J w r (Y w) (z,L)).2/r)
  have full (z : ℝ) (hz : z ∈ Icc 0 t) : z ∈ Icc 0 (U.δ/(2*r)) := ⟨hz.1,hz.2.trans cap⟩
  have zero : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl,tp⟩
  have loc (z : ℝ) (hz : z ∈ Icc 0 t) : (z,L) ∈ innerDomain U r := ⟨full z hz,hl⟩
  have xabs (z : ℝ) (hz : z ∈ Icc 0 t) : |x z| = r*z := by
    unfold x
    rw [abs_mul,outward_abs,one_mul,abs_of_nonneg (mul_nonneg rp.le hz.1)]
  have xs (z : ℝ) (hz : z ∈ Icc 0 t) : |x z| ≤ s₀ := by
    rw [xabs z hz]
    simpa [s₀,mul_comm] using mul_le_mul_of_nonneg_left hz.2 rp.le
  have x2 (z : ℝ) : (x z)^2 = r^2*z^2 := by unfold x; rw [mul_pow,outward_sq,one_mul,mul_pow]
  have critical (z : ℝ) (hz : z ∈ Icc 0 t) :
      (parts J 0 0 (x z,φ (x z))).1 = 0 ∧ ‖((x z,φ (x z)):Plane)‖ ≤ b := by
    have xb : |x z| ≤ U.δ/2 := by
      rw [xabs z hz]
      nlinarith only [(le_div_iff₀ (by positivity : 0 < 2*r)).mp (full z hz).2]
    obtain ⟨lo,hi⟩ := abs_le.mp xb
    obtain ⟨eq,inside⟩ := crit.2.2 (x z) ⟨by linarith only [lo,valid.1],by linarith only [hi,valid.1]⟩
    have h := valid.2.2.2.2.2.2.2 inside
    rw [region,mem_ball_zero_iff] at h
    exact ⟨eq,h.le.trans da⟩
  have phiSize (z : ℝ) (hz : z ∈ Icc 0 t) : |φ (x z)| ≤ 2*(1+K)*s₀^2 := by
    obtain ⟨root,room⟩ := critical z hz
    have p : weightedState s₀ ((x z,0),0) :=
      ⟨xs z hz,by simp [sq_nonneg],by simp [sq_nonneg],by simp [sq_nonneg]⟩
    exact critical_height_parabolic box hj s₀p s₀1 kp room root (xs z hz) (field s₀ s₀a _ p)
  have phiBound (z : ℝ) (hz : z ∈ Icc 0 t) :
      |φ (x z)| ≤ s^2 := by
    have le := mul_le_mul_of_nonneg_right capQ (sq_nonneg r)
    dsimp [s,s₀] at *
    nlinarith only [phiSize z hz,le,mul_nonneg tube0 (sq_nonneg r)]
  have actualBound (z : ℝ) (hz : z ∈ Icc 0 t) : |Y w (z,L)| ≤ s^2 := by
    have tube := (pair.estimates w).slow_tube (z,L) (loc z hz)
    change |Y w (z,L)-φ (x z)| ≤ tubeBudget U*r^2 at tube
    have tri := abs_sub_le (Y w (z,L)) (φ (x z)) 0
    rw [sub_zero,sub_zero] at tri
    have le := mul_le_mul_of_nonneg_right capQ (sq_nonneg r)
    dsimp [s,s₀] at *
    nlinarith only [tri,tube,phiSize z hz,le]
  have actualJet (z : ℝ) (hz : z ∈ Icc 0 t) :
      WeightedFieldBounds J (flowState w r (Y w) (z,L)) s K := by
    apply field s sa
    refine ⟨(xs z hz).trans s₀s,actualBound z hz,?_,?_⟩
    · change |r^2| ≤ s^2
      rw [abs_of_nonneg (sq_nonneg r)]
      dsimp [s]
      nlinarith only [mul_le_mul_of_nonneg_right squareQ (sq_nonneg r)]
    · change |r^2*L| ≤ s^2
      rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
      dsimp [s]
      nlinarith only [mul_le_mul_of_nonneg_left ((detuning_le_width hl).trans widthQ) (sq_nonneg r)]
  have phiJet (z : ℝ) (hz : z ∈ Icc 0 t) : |φ (x z)-(x z)^2| ≤ K*s^3 := by
    have h := field s sa ((x z,φ (x z)),0) ⟨(xs z hz).trans s₀s,phiBound z hz,by simp [sq_nonneg],by simp [sq_nonneg]⟩
    have e := h.fast
    change |(parts J 0 0 (x z,φ (x z))).1-((x z)^2-φ (x z))| ≤ _ at e
    rw [(critical z hz).1] at e
    simpa only [zero_sub,neg_sub] using e
  have scaled (a₀ : ℝ) (hb : |a₀| ≤ K*s^3) : |a₀/r^2| ≤ E*r := by
    rw [abs_div,abs_of_nonneg (sq_nonneg r),div_le_iff₀ (sq_pos_of_pos rp)]
    have e := mul_le_mul_of_nonneg_right Ek (pow_nonneg rp.le 3)
    dsimp [s] at hb
    nlinarith only [hb,e]
  have scaled2 (a₀ : ℝ) (hb : |a₀| ≤ K*s^2) : |a₀/r| ≤ E*r := by
    rw [abs_div,abs_of_pos rp,div_le_iff₀ rp]
    have e := mul_le_mul_of_nonneg_right Eq2 (sq_nonneg r)
    dsimp [s] at hb
    nlinarith only [hb,e]
  have value (z : ℝ) (hz : z ∈ Icc 0 t) : |y z-z^2-v z| ≤ E*r := by
    have e := scaled _ (phiJet z hz)
    rw [show y z-z^2-v z = (φ (x z)-(x z)^2)/r^2 by
      unfold y v dividedReading x; dsimp only; rw [show (outward w*(r*z))^2 = r^2*z^2 from x2 z]
      field_simp [rp.ne']; ring]
    exact e
  have fast0 (z : ℝ) (hz : z ∈ Icc 0 t) : |A z+v z| ≤ 2*(E*r) := by
    have e := (actualJet z hz).fast
    change |(flowRates J w r (Y w) (z,L)).1-((x z)^2-Y w (z,L))| ≤ _ at e
    have f := scaled _ e
    have ph := scaled _ (phiJet z hz)
    rw [show A z+v z = ((flowRates J w r (Y w) (z,L)).1-((x z)^2-Y w (z,L)))/r^2-
      (φ (x z)-(x z)^2)/r^2 by unfold A dividedFast v dividedReading x; dsimp only; ring]
    exact (abs_sub ..).trans (by linarith only [f,ph])
  have speed (z : ℝ) (hz : z ∈ Icc 0 t) : A z ∈ Icc (1/8:ℝ) 3 := by
    have e := (pair.selected.wings w).tangent (z,L) (loc z hz)
    have e := e.1
    change (flowRates J w r (Y w) (z,L)).1 ∈ Icc (r^2/8) (3*r^2) at e
    exact ⟨(le_div_iff₀ (sq_pos_of_pos rp)).mpr (by linarith only [e.1]),
      (div_le_iff₀ (sq_pos_of_pos rp)).mpr e.2⟩
  have slow0 (z : ℝ) (hz : z ∈ Icc 0 t) :
      |(flowRates J w r (Y w) (z,L)).2/r-outward w*z| ≤ E*r := by
    have e := (actualJet z hz).slow
    change |(flowRates J w r (Y w) (z,L)).2-x z| ≤ _ at e
    have f := scaled2 _ e
    have eq : ((flowRates J w r (Y w) (z,L)).2-x z)/r =
        (flowRates J w r (Y w) (z,L)).2/r-outward w*z := by unfold x; field_simp [rp.ne']
    rwa [eq] at f
  have slow (z : ℝ) (hz : z ∈ Icc 0 t) : |g z-z| ≤ E*r := by
    rw [show g z-z = outward w*((flowRates J w r (Y w) (z,L)).2/r-outward w*z) by
      unfold g; have h := outward_sq w; nlinarith only [congrArg (· * z) h]]
    rw [abs_mul,outward_abs,one_mul]
    exact slow0 z hz
  have sec (z : ℝ) (hz : z ∈ Icc 0 t) : |v z-v 0| ≤ E*r := by
    have e := pair.selected.spatial w L hl 0 (full 0 zero) z (full z hz)
    change |v z-v 0| ≤ C*r*|z-0| at e
    rw [sub_zero,abs_of_nonneg hz.1] at e
    have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz.2 cp) rp.le
    nlinarith only [e,b,mul_le_mul_of_nonneg_right Ec rp.le]
  have tangent (z : ℝ) (hz : z ∈ Icc 0 t) : HasDerivWithinAt y (g z/A z) (Icc 0 t) z := by
    have f := (spatial_slice_derivative (pair.selected.wings w).regular (full z hz) hl).div_const (r^2)
    have der := f.mono (fun _ hz => full _ hz)
    have e := ((pair.selected.wings w).tangent (z,L) (loc z hz)).2
    have nz : (flowRates J w r (Y w) (z,L)).1 ≠ 0 :=
      (flowRates_positive (pair.selected.wings w) rp (loc z hz)).ne'
    have eq : fderivWithin ℝ (Y w) (innerDomain U r) (z,L) (1,0)/r^2 = g z/A z := by
      change fderivWithin ℝ (Y w) (innerDomain U r) (z,L) (1,0)*(flowRates J w r (Y w) (z,L)).1 =
        (outward w*r)*(r^2*(flowRates J w r (Y w) (z,L)).2) at e
      unfold g A dividedFast
      field_simp [nz,rp.ne']
      nlinarith only [e,mul_comm (outward w) r]
    exact eq ▸ der
  have identified := divisor_from_actual_tangency t1 (mul_nonneg E0 rp.le) speed value fast0 sec slow tangent
  intro z hz
  obtain ⟨fast,height⟩ := identified z hz
  have jet := actualJet z hz
  have E1 : E ≤ 103*E := by linarith
  have raised : E*r ≤ (103*E)*r := mul_le_mul_of_nonneg_right E1 rp.le
  refine ⟨speed z hz,fast.trans (by nlinarith only [mul_nonneg E0 rp.le]),height.trans_eq (by ring),
    (slow0 z hz).trans raised,?_,?_,?_,?_⟩
  · have e := jet.fastY
    change |(heightRateColumn J w r (Y w) (z,L)).1+1| ≤ K*s at e
    exact e.trans ((show K*s ≤ E*r by dsimp [s]; nlinarith only [mul_le_mul_of_nonneg_right Eq rp.le]).trans raised)
  · exact jet.slowY.trans (K_E.trans E1)
  · have e := jet.fastL
    change |(lambdaRateColumn J w r (Y w) (z,L)).1-J.1 3*x z| ≤ K*s^2 at e
    have f := scaled2 _ e
    rw [show ((lambdaRateColumn J w r (Y w) (z,L)).1-J.1 3*x z)/r =
        (lambdaRateColumn J w r (Y w) (z,L)).1/r-J.1 3*outward w*z by
      unfold x; field_simp [rp.ne']] at f
    exact f.trans raised
  · have e := jet.slowL
    change |(lambdaRateColumn J w r (Y w) (z,L)).2+1| ≤ K*s at e
    exact e.trans ((show K*s ≤ E*r by dsimp [s]; nlinarith only [mul_le_mul_of_nonneg_right Eq rp.le]).trans raised)

end
end RKPilot.SmallStep.CompactFold.FlowLimit
