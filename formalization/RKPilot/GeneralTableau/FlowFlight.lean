module
public import RKPilot.GeneralTableau.FlowResponseLocalization
public import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! Exact physical flight of the selected inner graph. The clock is
obtained from the original positive fast rate. It is not the numerical
step clock and no approximation in time is used here. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Function Metric MeasureTheory Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open scoped Topology ContDiff
noncomputable section

variable {ρ : Radii} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
  {d r K B Bₗₗ : ℝ} {Y : Plane → ℝ}

def flightClock (J : Data ρ) (w : Wing) (r : ℝ) (Y : Plane → ℝ) (L z : ℝ) : ℝ :=
  ∫ s in 0..z, r/(flowRates J w r Y (s,L)).1

/-- The flight time is measured *outward*, so the derivative in physical
time is multiplied by σ=-1 on the attracting wing, +1 on the repelling
wing. Equivalently the signed physical time along the curve is σ t.
The section and the inner collar face are both attained. -/
structure ActualFlight (J : Data ρ) (U : Uniform) (w : Wing) (r L : ℝ)
    (Y : Plane → ℝ) (T : ℝ) (z : ℝ → ℝ) (P : ℝ → Plane) : Prop where
  duration : T ∈ Icc (U.δ/(6*r^2)) (4*U.δ/r^2)
  ordered : StrictMonoOn z (Icc 0 T)
  range : MapsTo z (Icc 0 T) (Icc 0 (U.δ/(2*r)))
  first : z 0 = 0
  last : z T = U.δ/(2*r)
  trace : ∀ t ∈ Icc 0 T, P t = innerPoint w r Y (z t,L)
  time : ∀ t ∈ Icc 0 T, flightClock J w r Y L (z t) = t
  continuous : ContinuousOn P (Icc 0 T)
  ode : ∀ t ∈ Ioo 0 T,
    HasDerivAt P (outward w • vector J (r^2) (r^2*L) (P t)) t

set_option maxHeartbeats 1100000 in
theorem actual_inner_flight {G : Set (Data ρ)} (hn : normalized G) (hj : J ∈ G)
    (g : InnerFlowWing J φ U w d r K B Bₗₗ Y) (valid : U.valid) (rp : 0 < r)
    (domain : ∀ p ∈ innerDomain U r, coords (innerPoint w r Y p) (r^2) (r^2*p.2) ∈ disc ρ)
    {L : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) :
    ∃ T > (0:ℝ), ∃ z P, ActualFlight J U w r L Y T z P := by
  let Z := U.δ/(2*r)
  let I := Icc 0 Z
  let f := fun z : ℝ => (flowRates J w r Y (z,L)).1
  let integrand := fun z : ℝ => r/f z
  let clock := flightClock J w r Y L
  let T := clock Z
  let Jt := Icc 0 T
  let V := vector J (r^2) (r^2*L)
  let σ := outward w
  let graph := fun z => innerPoint w r Y (z,L)
  have zp : 0 < Z := div_pos valid.1 (by positivity)
  have gp (z : ℝ) (hz : z ∈ I) : (z,L) ∈ innerDomain U r := ⟨hz,hl⟩
  have band (z : ℝ) (hz : z ∈ I) : f z ∈ Icc (r^2/8) (3*r^2) := (g.tangent (z,L) (gp z hz)).1
  have fp (z : ℝ) (hz : z ∈ I) : 0 < f z := (by positivity : 0 < r^2/8).trans_le (band z hz).1
  have fg : ContinuousOn (flowRates J w r Y) (innerDomain U r) := fun q hq =>
    (physical_rates_regular hn hj (domain q hq)).continuousAt.comp_continuousWithinAt
      (flowState_continuous g q hq)
  have fc : ContinuousOn f I := fg.fst.comp (by fun_prop) gp
  have ic : ContinuousOn integrand I := continuousOn_const.div fc fun z hz => (fp z hz).ne'
  have ics (z : ℝ) (hz : z ∈ I) : integrand z ∈ Icc (1/(3*r)) (8/r) := by
    refine ⟨(le_div_iff₀ (fp z hz)).mpr ?_,(div_le_iff₀ (fp z hz)).mpr ?_⟩
    · rw [show 1/(3*r)*f z = f z/(3*r) by ring]
      exact (div_le_iff₀ (by positivity : 0 < 3*r)).mpr ((band z hz).2.trans_eq (by ring))
    · have b := mul_le_mul_of_nonneg_left (band z hz).1 (by norm_num : 0 ≤ (8:ℝ))
      rw [show 8/r*f z = 8*f z/r by ring]
      apply (le_div_iff₀ rp).mpr
      nlinarith only [b]
  have int (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) :
      IntervalIntegrable integrand volume a b :=
    (ic.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have c0 : clock 0 = 0 := by simp [clock,flightClock]
  have sec (s t : ℝ) (hs : s ∈ I) (ht : t ∈ I) (st : s ≤ t) :
      (t-s)/(3*r) ≤ clock t-clock s ∧ clock t-clock s ≤ 8*(t-s)/r := by
    have e := intervalIntegral.integral_add_adjacent_intervals (int 0 s ⟨le_rfl,zp.le⟩ hs) (int s t hs ht)
    change clock s+(∫ v in s..t, integrand v) = clock t at e
    have map : Icc s t ⊆ I := Icc_subset_Icc hs.1 ht.2
    have lo := intervalIntegral.integral_mono_on st intervalIntegrable_const (int s t hs ht)
      (fun v hv => (ics v (map hv)).1)
    have hi := intervalIntegral.integral_mono_on st (int s t hs ht) intervalIntegrable_const
      (fun v hv => (ics v (map hv)).2)
    rw [intervalIntegral.integral_const,smul_eq_mul] at lo hi
    rw [show (t-s)*(1/(3*r)) = (t-s)/(3*r) by ring] at lo
    rw [show (t-s)*(8/r) = 8*(t-s)/r by ring] at hi
    exact ⟨by nlinarith only [lo,e],by nlinarith only [hi,e]⟩
  have mono : StrictMonoOn clock I := fun s hs t ht st =>
    lt_of_sub_pos (lt_of_lt_of_le (div_pos (sub_pos.mpr st) (by positivity)) (sec s t hs ht st.le).1)
  have zero : (0:ℝ) ∈ I := ⟨le_rfl,zp.le⟩
  have endp : Z ∈ I := ⟨zp.le,le_rfl⟩
  have clockpos : 0 < T := by
    have t := mono zero endp zp
    rw [c0] at t; exact t
  have duration : T ∈ Icc (U.δ/(6*r^2)) (4*U.δ/r^2) := by
    have b := sec 0 Z zero endp zp.le
    rw [c0,sub_zero,sub_zero] at b
    have a : Z/(3*r) = U.δ/(6*r^2) := by dsimp [Z]; field_simp [rp.ne']; ring
    have c : 8*Z/r = 4*U.δ/r^2 := by dsimp [Z]; field_simp [rp.ne']; ring
    exact ⟨a ▸ b.1,c ▸ b.2⟩
  have cc : ContinuousOn clock I := by
    have ii : IntegrableOn integrand (uIcc 0 Z) := by
      rw [uIcc_of_le zp.le]; exact ic.integrableOn_compact isCompact_Icc
    have c := intervalIntegral.continuousOn_primitive_interval ii
    rw [uIcc_of_le zp.le] at c
    exact c
  have cm : MapsTo clock I Jt := fun s hs =>
    ⟨c0 ▸ mono.monotoneOn zero hs hs.1,mono.monotoneOn hs endp hs.2⟩
  have surj : SurjOn clock I Jt := by
    intro t ht
    apply intermediate_value_Icc zp.le cc
    rw [c0]; exact ht
  let z := invFunOn clock I
  have inside : MapsTo z Jt I := surj.mapsTo_invFunOn
  have left := mono.injOn.leftInvOn_invFunOn
  have right := surj.rightInvOn_invFunOn
  have first : z 0 = 0 := by simpa only [c0] using left zero
  have last : z T = Z := left endp
  have zMono : StrictMonoOn z Jt := fun s hs t ht st =>
    (mono.lt_iff_lt (inside hs) (inside ht)).mp (by rw [right hs,right ht]; exact st)
  have zlip (s t : ℝ) (hs : s ∈ Jt) (ht : t ∈ Jt) :
      |z t-z s| ≤ 3*r* |t-s| := by
    wlog le : s ≤ t generalizing s t with ih
    · rw [abs_sub_comm (z t),abs_sub_comm t]
      exact ih t s ht hs (le_of_not_ge le)
    have order := zMono.monotoneOn hs ht le
    have b := (sec (z s) (z t) (inside hs) (inside ht) order).1
    rw [right ht,right hs] at b
    rw [abs_of_nonneg (sub_nonneg.mpr order),abs_of_nonneg (sub_nonneg.mpr le)]
    exact (div_le_iff₀ (by positivity : 0 < 3*r)).mp b |>.trans_eq (by ring)
  have zCont : ContinuousOn z Jt := by
    apply (LipschitzOnWith.of_dist_le_mul (K := ⟨3*r,by positivity⟩) (f := z) (s := Jt) ?_).continuousOn
    intro s hs t ht
    rw [Real.dist_eq,Real.dist_eq]
    exact zlip t s ht hs
  have graphCont : ContinuousOn graph I :=
    (show ContinuousOn (fun s : ℝ => σ*(r*s)) I by fun_prop).prodMk
      (g.regular.continuousOn.comp (by fun_prop) gp)
  refine ⟨T,clockpos,z,graph ∘ z,⟨duration,zMono,inside,first,last,fun _ _ => rfl,right,graphCont.comp zCont inside,?_⟩⟩
  intro t ht
  have ht' : t ∈ Jt := ⟨ht.1.le,ht.2.le⟩
  have zt : z t ∈ Ioo 0 Z := by
    exact ⟨first ▸ zMono ⟨le_rfl,clockpos.le⟩ ht' ht.1,last ▸ zMono ht' ⟨clockpos.le,le_rfl⟩ ht.2⟩
  have iopen (u : ℝ) (hu : u ∈ Ioo 0 Z) : ContinuousAt integrand u := ic.continuousAt (Icc_mem_nhds hu.1 hu.2)
  have clockDer : HasDerivAt clock (integrand (z t)) (z t) :=
    intervalIntegral.integral_hasDerivAt_right (int 0 (z t) zero (inside ht'))
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo iopen (z t) zt) (iopen _ zt)
  have zDer := HasDerivAt.of_local_left_inverse (zCont.continuousAt (Icc_mem_nhds ht.1 ht.2))
    clockDer (ne_of_gt (div_pos rp (fp _ (inside ht'))))
    (by filter_upwards [Icc_mem_nhds ht.1 ht.2] with t ht using right ht)
  have yDer := (spatial_slice_derivative g.regular (inside ht') hl).hasDerivAt (Icc_mem_nhds zt.1 zt.2)
  have eq := (g.tangent (z t,L) (gp _ (inside ht'))).2
  have yn : fderivWithin ℝ Y (innerDomain U r) (z t,L) (1,0) =
      (σ*r/f (z t))*(V (graph (z t))).2 := by
    have eq' : fderivWithin ℝ Y (innerDomain U r) (z t,L) (1,0)*f (z t) =
        σ*r*(V (graph (z t))).2 := eq
    exact (eq_div_iff (fp _ (inside ht')).ne').mpr eq' |>.trans (by ring)
  have xDer : HasDerivAt (fun s : ℝ => σ*(r*s)) (σ*r) (z t) := by
    simpa only [mul_one] using (((hasDerivAt_id' (z t)).const_mul r).const_mul σ)
  have gd : HasDerivAt graph ((σ*r/f (z t)) • V (graph (z t))) (z t) := by
    have same : ((σ*r,fderivWithin ℝ Y (innerDomain U r) (z t,L) (1,0)):Plane) =
        (σ*r/f (z t)) • V (graph (z t)) := by
      apply Prod.ext
      · change σ*r = σ*r/f (z t)*f (z t)
        field_simp [(fp _ (inside ht')).ne']
      · exact yn
    exact same ▸ xDer.prodMk yDer
  have final := gd.scomp t zDer
  have sc : (integrand (z t))⁻¹ * (σ*r/f (z t)) = σ := by
    unfold integrand; field_simp [rp.ne',(fp _ (inside ht')).ne']
  rwa [smul_smul,sc] at final

end
end RKPilot.SmallStep.CompactFold.FlowLimit
