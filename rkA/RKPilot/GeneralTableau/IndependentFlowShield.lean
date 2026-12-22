module
public import RKPilot.GeneralTableau.IndependentWingGeometry

/-! Same-dynamics comparison of an arbitrary admitted continuous wing
with the parent's actual inner continuous wing. The latter need not be
a member of flowOK: it is used only on its verified inner interval. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.IndependentWings
open Set Metric Filter Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning FlowLimit NumericRoot
open ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

/-- Retain just the actual selected continuous slice needed by the
two comparisons. Its lower spatial slope is in the rescaled height. -/
structure ReferenceSlice {ρ : Radii} (J : Data ρ) (U : Uniform) (w : Wing)
    (b d r L K Kf : ℝ) (Y : Plane → ℝ) : Prop where
  room : ∀ z ∈ innerInterval U r, ‖innerPoint w r Y (z,L)‖ ≤ d/2
  box : ∀ z ∈ innerInterval U r, (z,scaledReading r Y L z) ∈ scaledBox w r L b
  fast : ∀ z ∈ innerInterval U r,
    (scaledRates J w r L (z,scaledReading r Y L z)).1 ∈ Icc (1/8:ℝ) 3
  spatial : let f := scaledReading r Y L
    let p := spatialSlope J w r L f
    ∀ z ∈ innerInterval U r,
      HasDerivWithinAt f (p z) (innerInterval U r) z ∧
      (scaledRates J w r L (z,f z)).2 = p z*(scaledRates J w r L (z,f z)).1 ∧
      z/1152-2*(3*responseLoss U Kf+K)*r ≤ p z

theorem selected_reference_slice {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ}
    {φ : ℝ → ℝ} {U : Uniform} {w : Wing} {b K d r L Kf Df Kg B Bll : ℝ} {Y : Plane → ℝ}
    (box : FieldBox Ω ρ G b K (1/128)) (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (hj : J ∈ G) (valid : U.valid) (crit : critical J U φ)
    (region : U.stageRegion = ball 0 d) (dp : 0 < d) (da : d ≤ b/2)
    (rp : 0 < r) (r1 : r ≤ 1) (Kf0 : 0 ≤ Kf) (hl : L ∈ Icc U.Llo U.Lhi)
    (ep : r^2 ≤ b/2) (lp : |r^2*L| ≤ b/2)
    (g : InnerFlowWing J φ U w d r Kg B Bll Y)
    (rates : ActualResponseBounds J φ U w r Kf Df Y)
    (reg : ∀ q : Plane × Plane, ‖q‖ ≤ b → ContDiffAt ℝ ω (physicalRates J) q)
    (db : ∀ q : Plane × Plane, ‖q‖ < b → ‖fderiv ℝ (physicalRates J) q‖ ≤ K) :
    ReferenceSlice J U w b d r L K Kf Y := by
  have fast (z : ℝ) (hz : z ∈ innerInterval U r) :
      (parts J (r^2) (r^2*L) (innerPoint w r Y (z,L))).1 ∈ Icc (r^2/8) (3*r^2) :=
    (g.tangent (z,L) ⟨hz,hl⟩).1
  have bf := actual_reading_bounds box hΩ hn hj valid crit region dp da rp r1 hl ep lp
    (fun z hz => g.room (z,L) ⟨hz,hl⟩) (fun z hz =>
      ⟨(by nlinarith only [sq_nonneg r] : r^2/16 ≤ r^2/8).trans (fast z hz).1,
        (fast z hz).2.trans (by nlinarith only [sq_nonneg r])⟩)
  have flow := actual_flow_spatial box hn hj rp Kf0 hl g rates bf reg db
  refine ⟨fun z hz => g.room (z,L) ⟨hz,hl⟩,bf.box,?_,?_⟩
  · intro z hz
    rw [scaledRates,scaledState_apply,rateRead_apply,chart_reading rp]
    change (parts J (r^2) (r^2*L) (innerPoint w r Y (z,L))).1/r^2 ∈ _
    exact ⟨(le_div_iff₀ (sq_pos_of_pos rp)).mpr (by linarith only [(fast z hz).1]),
      (div_le_iff₀ (sq_pos_of_pos rp)).mpr (fast z hz).2⟩
  · dsimp only
    intro z hz
    exact ⟨(flow z hz).1,(flow z hz).2.1,(flow z hz).2.2.2.2⟩

/-- The arbitrary admitted graph has genuine room in the analytic box,
even though it has not been constructed in the central half-ball. -/
theorem admitted_scaled_box {φ : ℝ → ℝ}
    {U : Uniform} {w : Wing} {b d r L B : ℝ} {M : Selection}
    (ad : admittedGraphs U φ r M 4 B) (valid : U.valid) (region : U.stageRegion = ball 0 d)
    (da : d ≤ b/2) (rp : 0 < r) (hl : L ∈ Icc U.Llo U.Lhi)
    (ep : r^2 ≤ b/2) (lp : |r^2*L| ≤ b/2) :
    ∀ z ∈ innerInterval U r,
      (z,scaledReading r (innerHeight M U w r) L z) ∈ scaledBox w r L b := by
  intro z hz
  change ‖scaledState w r L (z,scaledReading r (innerHeight M U w r) L z)‖ ≤ b/2
  rw [scaledState_apply,chart_reading rp]
  exact norm_prod_le_iff.mpr ⟨(admitted_point_room ad valid region w
      (Or.inr (outward_inner_bridge valid rp w hz)) hl).trans da,
    norm_prod_le_iff.mpr ⟨by simpa [abs_of_nonneg (sq_nonneg r)] using ep,lp⟩⟩

/-- Read the actual tangency of any flowOK graph in the inner abscissa.
At the terminal and section faces continuity is retained; the
differential equation on the open interval suffices for shielding. -/
theorem admitted_flow_scaled {ρ : Radii} {J : Data ρ} {φ : ℝ → ℝ}
    {U : Uniform} {w : Wing} {r L : ℝ} {M : Selection}
    (ad : flowOK U φ J r M) (valid : U.valid) (rp : 0 < r)
    (hl : L ∈ Icc U.Llo U.Lhi) :
    let I := innerInterval U r
    let m := scaledReading r (innerHeight M U w r) L
    ContinuousOn m I ∧
    (∀ z ∈ I, (scaledRates J w r L (z,m z)).1 ∈ Icc U.driftLo U.driftHi) ∧
    ∀ z ∈ interior I,
      HasDerivAt m (deriv m z) z ∧
      (scaledRates J w r L (z,m z)).2 = deriv m z*(scaledRates J w r L (z,m z)).1 := by
  let I := innerInterval U r
  let m := scaledReading r (innerHeight M U w r) L
  let K := bridge U.δ w
  let K' := collar U.δ w ∪ K
  let x := fun z => outward w*(r*z)
  let p := fun z => derivWithin (M.u w · L) K (x z)*(outward w*r)/r^2
  have map : MapsTo x I K := fun z hz => outward_inner_bridge valid rp w hz
  have hd (z : ℝ) (hz : z ∈ I) : HasDerivWithinAt m (p z) I z := by
    have h := ((ad.1 w).2.2.2 0 (by decide) 0 (by decide)).2 (x z) (map hz) L hl
    have df : DifferentiableWithinAt ℝ (M.u w · L) K (x z) := h.2.1 (by decide)
    have line : HasDerivWithinAt x (outward w*r) I z := by
      simpa only [x,mul_assoc,mul_one] using ((hasDerivAt_id' z).const_mul (outward w*r)).hasDerivWithinAt
    have D := (df.hasDerivWithinAt.comp z line map).div_const (r^2)
    apply D.congr
    · intro v hv
      change (M.paste U.δ w (x v) L)/r^2 = (M.u w (x v) L)/r^2
      rw [paste_on_bridge ad.1 w (map hv) hl]
    · change (M.paste U.δ w (x z) L)/r^2 = (M.u w (x z) L)/r^2
      rw [paste_on_bridge ad.1 w (map hz) hl]
  have eqRate (z : ℝ) :
      scaledRates J w r L (z,m z) =
        (((parts J (r^2) (r^2*L) (x z,M.paste U.δ w (x z) L)).1)/r^2,
          outward w*(parts J (r^2) (r^2*L) (x z,M.paste U.δ w (x z) L)).2/r) := by
    rw [scaledRates,scaledState_apply,rateRead_apply,chart_reading rp]
    rfl
  refine ⟨fun z hz => (hd z hz).continuousWithinAt,?_,?_⟩
  · intro z hz
    have e := (ad.2 w (x z) (Or.inr (map hz)) L hl).2
    rw [eqRate]
    exact ⟨(le_div_iff₀ (sq_pos_of_pos rp)).mpr e.1,(div_le_iff₀ (sq_pos_of_pos rp)).mpr e.2⟩
  · intro z hz
    have zi : z ∈ Ioo 0 (U.δ/(2*r)) := by simpa only [I,innerInterval,interior_Icc] using hz
    have hi : z ∈ I := interior_subset hz
    have reg := (hd z hi).hasDerivAt (Icc_mem_nhds zi.1 zi.2)
    refine ⟨reg.deriv ▸ reg,?_⟩
    have rx : r*z < U.δ/2 := by
      have h := (lt_div_iff₀ (by positivity : 0 < 2*r)).mp zi.2
      linarith only [h]
    have rx0 := mul_pos rp zi.1
    have nh : K ∈ nhds (x z) := by
      cases w
      · apply Icc_mem_nhds <;> simp only [x,outward,neg_one_mul] <;> linarith only [rx,rx0,valid.1]
      · apply Icc_mem_nhds <;> simp only [x,outward,one_mul] <;> linarith only [rx,rx0,valid.1]
    have nh' : K' ∈ nhds (x z) := mem_of_superset nh (subset_union_right)
    have same : (M.paste U.δ w · L) =ᶠ[nhds (x z)] (M.u w · L) :=
      Filter.mem_of_superset nh (fun y hy => paste_on_bridge ad.1 w hy hl)
    have D : derivWithin (M.paste U.δ w · L) K' (x z) = derivWithin (M.u w · L) K (x z) := by
      rw [derivWithin_of_mem_nhds nh',derivWithin_of_mem_nhds nh,same.deriv_eq]
    have tan := (ad.2 w (x z) (Or.inr (map hi)) L hl).1
    change r^2*(parts J (r^2) (r^2*L) (x z,M.paste U.δ w (x z) L)).2 =
      derivWithin (M.paste U.δ w · L) K' (x z)*(parts J (r^2) (r^2*L) (x z,M.paste U.δ w (x z) L)).1 at tan
    rw [D] at tan
    rw [eqRate,reg.deriv]
    dsimp only [p]
    field_simp [rp.ne']
    nlinarith only [congrArg (fun t : ℝ => outward w*t) tan]

/-- Integrating-factor comparison does not divide by a gap or
require a continuous chosen secant at a coincident height. -/
theorem inward_square_bound {T a l : ℝ} {g : ℝ → ℝ}
    (Tp : 0 < T) (cont : ContinuousOn g (Icc 0 T))
    (diff : DifferentiableOn ℝ g (Ioo 0 T))
    (growth : ∀ z ∈ Ioo 0 T, (a*z-l)*(g z)^2 ≤ g z*deriv g z) :
    |g 0| ≤ Real.exp (-a*T^2/2+l*T)*|g T| := by
  let w := fun z : ℝ => Real.exp (-a*z^2+2*l*z)*(g z)^2
  have dw (z : ℝ) (hz : z ∈ Ioo 0 T) :
      HasDerivAt w (Real.exp (-a*z^2+2*l*z)*(2*g z*deriv g z+(-2*a*z+2*l)*(g z)^2)) z := by
    have D := (diff z hz).differentiableAt (Ioo_mem_nhds hz.1 hz.2)
    have a' : HasDerivAt (fun z : ℝ => -a*z^2+2*l*z) (-2*a*z+2*l) z := by
      convert (((hasDerivAt_id' z).pow 2).const_mul (-a)).add ((hasDerivAt_id' z).const_mul (2*l)) using 1; ring
    convert a'.exp.fun_mul (D.hasDerivAt.pow 2) using 1
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply]; ring
  have wc : ContinuousOn w (Icc 0 T) :=
    ( (by fun_prop : ContinuousOn (fun z : ℝ => Real.exp (-a*z^2+2*l*z)) (Icc 0 T)).mul (cont.pow 2))
  have mono : MonotoneOn w (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) wc
    · rw [interior_Icc]; exact fun z hz => (dw z hz).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      rw [(dw z hz).deriv]
      exact mul_nonneg (Real.exp_pos _).le (by nlinarith only [growth z hz])
  have endp := mono (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,Tp.le⟩) ⟨Tp.le,le_rfl⟩ Tp.le
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,sq_abs,← Real.exp_nat_mul]
  have e : (2:ℕ)*( -a*T^2/2+l*T) = -a*T^2+2*l*T := by push_cast; ring
  rw [e]
  simpa [w] using endp

def flowShieldDecay (U : Uniform) : ℝ := U.δ^2/(18432*U.driftHi)
def flowShieldAmplitude (U : Uniform) (d K Kf : ℝ) : ℝ :=
  2*d*Real.exp (normalLoss U Kf K/U.driftLo*(U.δ/2))

set_option maxHeartbeats 900000 in
/-- Absolute selection shielding on each genuine admitted flow wing.
This is the value part of the same-dynamics comparison in S2.4,
against the actual, partially admitted parent reference. -/
theorem admitted_flow_shield {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ}
    {φ : ℝ → ℝ} {U : Uniform} {w : Wing} {b d r L K Kf : ℝ} {M : Selection} {Y : Plane → ℝ}
    (box : FieldBox Ω ρ G b K (1/128)) (hj : J ∈ G) (valid : U.valid)
    (region : U.stageRegion = ball 0 d) (da : d ≤ b/2)
    (rp : 0 < r) (r1 : r ≤ 1) (Kf0 : 0 ≤ Kf) (hl : L ∈ Icc U.Llo U.Lhi)
    (ep : r^2 ≤ b/2) (lp : |r^2*L| ≤ b/2)
    (ad : flowOK U φ J r M) (ref : ReferenceSlice J U w b d r L K Kf Y) :
    |M.u w 0 L-Y (0,L)| ≤ flowShieldAmplitude U d K Kf*Real.exp (-flowShieldDecay U/r^2) := by
  let I := innerInterval U r
  let T := U.δ/(2*r)
  let m := scaledReading r (innerHeight M U w r) L
  let f := scaledReading r Y L
  let p := spatialSlope J w r L f
  let F := scaledRates J w r L
  let g := m-f
  let a := 1/(2304*U.driftHi)
  let l := normalLoss U Kf K/U.driftLo*r
  have Tp : 0 < T := div_pos valid.1 (by positivity)
  have K0 := zero_le_one.trans box.bound_one
  have E0 : 0 ≤ responseLoss U Kf := by
    unfold responseLoss slowErrorBudget tubeBudget detuningWidth; positivity
  have L0 : 0 ≤ normalLoss U Kf K := by unfold normalLoss; positivity
  have mh := admitted_flow_scaled (w := w) ad valid rp hl
  have mb := admitted_scaled_box (w := w) ad.1 valid region da rp hl ep lp
  have cont : ContinuousOn g I := mh.1.sub (fun z hz => (ref.spatial z hz).1.continuousWithinAt)
  have diff (z : ℝ) (hz : z ∈ Ioo 0 T) : HasDerivAt g (deriv m z-p z) z := by
    have hi : z ∈ interior I := by simpa only [I,innerInterval,T,interior_Icc] using hz
    exact (mh.2.2 z hi).1.sub ((ref.spatial z (interior_subset hi)).1.hasDerivAt (Icc_mem_nhds hz.1 hz.2))
  have growth (z : ℝ) (hz : z ∈ Ioo 0 T) : (a*z-l)*(g z)^2 ≤ g z*deriv g z := by
    have hi : z ∈ interior I := by simpa only [I,innerInterval,T,interior_Icc] using hz
    have hz' : z ∈ I := interior_subset hi
    obtain ⟨fast,slow⟩ := actual_vertical_secants box hj rp (mb z hz') (ref.box z hz')
    obtain ⟨v,law,low,_⟩ := same_abscissa_normal rp r1 hz'.1 K0 E0 fast slow
      (ref.spatial z hz').2.1 (ref.spatial z hz').2.2
    let A := (F (z,m z)).1
    have speed := mh.2.1 z hz'
    change A ∈ Icc U.driftLo U.driftHi at speed
    have Ap := valid.2.2.2.1.trans_le speed.1
    have q : deriv g z*A = v*g z := by
      rw [(diff z hz).deriv]
      have h := (mh.2.2 z hi).2
      change (F (z,m z)).2 = deriv m z*A at h
      change (F (z,m z)).2-p z*A = v*g z at law
      linarith only [h,law]
    have term : a*z-l ≤ v/A := by
      apply (le_div_iff₀ Ap).mpr
      have up : A/U.driftHi ≤ 1 := (div_le_iff₀ valid.2.2.2.2.1).mpr (by simpa using speed.2)
      have lo : 1 ≤ A/U.driftLo := (le_div_iff₀ valid.2.2.2.1).mpr (by simpa using speed.1)
      have e := mul_le_mul_of_nonneg_left up (show 0 ≤ z/2304 by have := hz'.1; positivity)
      have f := mul_le_mul_of_nonneg_left lo (mul_nonneg L0 rp.le)
      change z/2304-normalLoss U Kf K*r ≤ v at low
      have id : (a*z-l)*A = z/2304*(A/U.driftHi)-normalLoss U Kf K*r*(A/U.driftLo) := by
        dsimp [a,l]; ring
      rw [id]
      linarith only [e,f,low]
    have id : deriv g z = v/A*g z := by
      -- Use the same positive speed to divide the exact secant equation.
      rw [show v/A*g z = (v*g z)/A by ring]
      exact (eq_div_iff Ap.ne').mpr (by simpa [mul_comm] using q)
    rw [id]
    nlinarith only [mul_le_mul_of_nonneg_right term (sq_nonneg (g z))]
  have bound := inward_square_bound Tp cont (fun z hz => (diff z hz).differentiableAt.differentiableWithinAt) growth
  have terminal : r^2*|g T| ≤ 2*d := by
    have ht : T ∈ I := ⟨Tp.le,le_rfl⟩
    let x := outward w*(r*T)
    have h₁ := (norm_snd_le ((x,M.paste U.δ w x L):Plane)).trans
      (admitted_point_room ad.1 valid region w (Or.inr (outward_inner_bridge valid rp w ht)) hl)
    have h₂ := (norm_snd_le (innerPoint w r Y (T,L))).trans (ref.room T ht)
    change |M.paste U.δ w x L| ≤ d at h₁
    change |Y (T,L)| ≤ d/2 at h₂
    have he : r^2*|g T| = |M.paste U.δ w x L-Y (T,L)| := by
      dsimp [g,m,f,scaledReading,innerHeight,x]
      rw [← sub_div,abs_div,abs_of_nonneg (sq_nonneg r)]
      field_simp [rp.ne']
    rw [he]
    have e := abs_sub (M.paste U.δ w x L) (Y (T,L))
    have d0 : 0 ≤ d := (norm_nonneg _).trans (admitted_point_room ad.1 valid region w
      (Or.inr (outward_inner_bridge valid rp w ht)) hl)
    linarith only [e,h₁,h₂,d0]
  have sec : r^2*|g 0| = |M.u w 0 L-Y (0,L)| := by
    dsimp [g,m,f,scaledReading,innerHeight]
    rw [mul_zero,mul_zero,paste_on_bridge ad.1 w
      (by simpa only [mul_zero] using outward_bridge w (show (0:ℝ) ∈ Icc 0 U.δ from ⟨le_rfl,valid.1.le⟩)) hl,
      ← sub_div,abs_div,abs_of_nonneg (sq_nonneg r)]
    field_simp [rp.ne']
  rw [← sec]
  calc
    _ ≤ Real.exp (-a*T^2/2+l*T)*(r^2*|g T|) := (mul_le_mul_of_nonneg_left bound (sq_nonneg r)).trans_eq (by ring)
    _ ≤ Real.exp (-a*T^2/2+l*T)*(2*d) := mul_le_mul_of_nonneg_left terminal (Real.exp_pos _).le
    _ = _ := by
      have eq : -a*T^2/2+l*T = normalLoss U Kf K/U.driftLo*(U.δ/2)-flowShieldDecay U/r^2 := by
        dsimp [a,T,l,flowShieldDecay]
        field_simp [rp.ne']; ring
      rw [eq,sub_eq_add_neg,Real.exp_add]
      unfold flowShieldAmplitude
      rw [← neg_div]; ac_rfl

end
end RKPilot.SmallStep.CompactFold.IndependentWings
