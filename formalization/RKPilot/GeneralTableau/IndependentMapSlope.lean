module
public import RKPilot.GeneralTableau.IndependentMapSecant

/-! The low-order admitted geometry suffices to bound the slope of
an arbitrary map wing. Its slope is not an inherited small centered
Hessian estimate of the constructed graph. Compare its bounded-drift
height to the selected continuous height, then use a chord of
physical length r and the admitted second spatial derivative. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.IndependentWings
open Set Metric Physical FlowLimit NumericRoot OverlapOrbit CoupledTransport.SelectedWing BridgeDetuning
open scoped ContDiff
noncomputable section

theorem closed_interval_secant {a b : ℝ} {f D : ℝ → ℝ}
    (der : ∀ x ∈ Icc a b, HasDerivWithinAt f (D x) (Icc a b) x)
    {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    ∃ x ∈ uIcc u v, f v-f u = D x*(v-u) := by
  have one {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (st : s < t) :
      ∃ x ∈ Ioo s t, f t-f s=D x*(t-s) := by
    have sub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    obtain ⟨x,hx,e⟩ := exists_deriv_eq_slope f st
      (fun y hy => ((der y (sub hy)).mono sub).continuousWithinAt)
      (fun y hy => ((der y (sub ⟨hy.1.le,hy.2.le⟩)).hasDerivAt
        (Icc_mem_nhds (hs.1.trans_lt hy.1) (hy.2.trans_le ht.2))).differentiableAt.differentiableWithinAt)
    have d := (der x (sub ⟨hx.1.le,hx.2.le⟩)).hasDerivAt
      (Icc_mem_nhds (hs.1.trans_lt hx.1) (hx.2.trans_le ht.2))
    refine ⟨x,hx,?_⟩
    rw [d.deriv] at e
    exact ((eq_div_iff (sub_ne_zero.mpr st.ne')).mp e).symm
  rcases lt_trichotomy u v with h|h|h
  · obtain ⟨x,hx,e⟩ := one hu hv h
    exact ⟨x,by rw [uIcc_of_le h.le]; exact ⟨hx.1.le,hx.2.le⟩,e⟩
  · subst v; exact ⟨u,left_mem_uIcc,by ring⟩
  · obtain ⟨x,hx,e⟩ := one hv hu h
    exact ⟨x,by rw [uIcc_of_ge h.le]; exact ⟨hx.1.le,hx.2.le⟩,by linarith only [e]⟩

theorem chord_distance {u v x : ℝ} (hx : x ∈ uIcc u v) : |x-u| ≤ |v-u| := by
  rcases le_total u v with h|h
  · rw [uIcc_of_le h] at hx
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hx.2]
  · rw [uIcc_of_ge h] at hx
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hx.1]

/-- A one-sided secant gives a lower slope using absolute value
closeness and the arbitrary graph's own second derivative bound. -/
theorem slope_lower_from_tube {Z r a E C B : ℝ} {m f Dm Df : ℝ → ℝ}
    (rp : 0 < r) (r1 : r ≤ 1) (wide : 2*r ≤ Z)
    (a0 : 0 ≤ a) (E0 : 0 ≤ E) (_C0 : 0 ≤ C) (B0 : 0 ≤ B)
    (md : ∀ u ∈ Icc 0 Z, HasDerivWithinAt m (Dm u) (Icc 0 Z) u)
    (fd : ∀ u ∈ Icc 0 Z, HasDerivWithinAt f (Df u) (Icc 0 Z) u)
    (low : ∀ u ∈ Icc 0 Z, a*u-E*r^2 ≤ Df u)
    (lip : ∀ u ∈ Icc 0 Z, ∀ v ∈ Icc 0 Z, |Dm u-Dm v| ≤ B* |u-v|)
    (close : ∀ u ∈ Icc 0 Z, |m u-f u| ≤ C*r^2) :
    ∀ u ∈ Icc 0 Z, a*u-(a+E+2*C+B)*r ≤ Dm u := by
  intro u hu
  obtain ⟨v,hv,dist⟩ : ∃ v ∈ Icc 0 Z, |v-u| = r := by
    by_cases h : u+r ≤ Z
    · exact ⟨u+r,⟨by linarith only [hu.1,rp],h⟩,by rw [show u+r-u=r by ring,abs_of_pos rp]⟩
    · exact ⟨u-r,⟨by linarith only [wide,not_le.mp h],by linarith only [hu.2,rp]⟩,
        by rw [show u-r-u = -r by ring,abs_neg,abs_of_pos rp]⟩
  have sub : uIcc u v ⊆ Icc 0 Z := (convex_Icc ..).ordConnected.uIcc_subset hu hv
  obtain ⟨x,hx,ex⟩ := closed_interval_secant md hu hv
  obtain ⟨y,hy,ey⟩ := closed_interval_secant fd hu hv
  have dx := (chord_distance hx).trans_eq dist
  have dy := (chord_distance hy).trans_eq dist
  have dyl : a*(u-r)-E*r^2 ≤ Df y := by
    have d : u-r ≤ y := by linarith only [(abs_le.mp dy).1]
    linarith only [low y (sub hy),mul_le_mul_of_nonneg_left d a0]
  have cmp := (abs_sub (m v-f v) (m u-f u)).trans (add_le_add (close v hv) (close u hu))
  rw [show m v-f v-(m u-f u) = (m v-m u)-(f v-f u) by ring,ex,ey,← sub_mul,abs_mul,dist] at cmp
  have e : |Dm x-Df y| ≤ 2*C*r := by
    apply le_of_mul_le_mul_right _ rp
    linarith only [cmp]
  have b := (lip x (sub hx) u hu).trans (mul_le_mul_of_nonneg_left dx B0)
  have r2 : r^2 ≤ r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  linarith only [dyl,(abs_le.mp e).1,(abs_le.mp b).2,mul_le_mul_of_nonneg_left r2 E0]

def mapTubeBudget (U : Uniform) (K : ℝ) := 2*(admittedFastBudget U K+3)

def mapSlopeLoss (U : Uniform) (K Kf : ℝ) :=
  1/1152+2*(3*responseLoss U Kf+K)+2*mapTubeBudget U K+U.graphBound

/-- The derivative lower bound for any admitted RK height in the
outward physical abscissa. It uses only an O(r²) height tube, not
the reference map's actual local signed residual. -/
theorem admitted_map_slope {n : ℕ} {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ}
    {T : Table n} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
    {b K η B d r h L Kf : ℝ} {M : Selection} {Y : Plane → ℝ}
    (box : FieldBox Ω ρ G b K η) (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (hj : J ∈ G) (η0 : 0 ≤ η) (η1 : η ≤ 1/2) (B0 : 0 ≤ B)
    (valid : U.valid) (region : U.stageRegion = ball 0 d) (da : d ≤ b)
    (rp : 0 < r) (r1 : r ≤ 1) (wide : 2*r ≤ U.δ/2) (Kf0 : 0 ≤ Kf)
    (ep : r^2 ≤ b) (lp : |r^2*L| ≤ b)
    (small : AdmissionStepSmall U B K h) (row : A06.RowBound T.1 B)
    (wt : ∑ i, |T.2.1 i| ≤ B) (ord : orderTwo T)
    (ad : mapOK U φ J T r h M) (hl : L ∈ Icc U.Llo U.Lhi)
    (ref : ReferenceSlice J U w b d r L K Kf Y) :
    let I := Icc 0 (U.δ/2)
    let m := fun u => M.u w (outward w*u) L
    ∀ u ∈ I, u/1152-mapSlopeLoss U K Kf*r ≤ derivWithin m I u := by
  let I := Icc 0 (U.δ/2)
  let m := fun u => M.u w (outward w*u) L
  let f := fun u => Y (u/r,L)
  let y := scaledReading r Y L
  let p := spatialSlope J w r L y
  let x := fun u => outward w*u
  let F := fun u : Plane => (parts J (r^2) (r^2*L) u).1
  let E := 2*(3*responseLoss U Kf+K)
  have K0 := zero_le_one.trans box.bound_one
  have E0 : 0 ≤ E := by unfold E responseLoss slowErrorBudget tubeBudget detuningWidth; positivity
  have C0 : 0 ≤ mapTubeBudget U K := by unfold mapTubeBudget admittedFastBudget; have := valid.2.2.2.2.1; positivity
  have map : MapsTo (fun u => u/r) I (innerInterval U r) := fun u hu =>
    ⟨div_nonneg hu.1 rp.le,(div_le_div_of_nonneg_right hu.2 rp.le).trans_eq (by ring)⟩
  have fd (u : ℝ) (hu : u∈I) : HasDerivWithinAt f (r*p (u/r)) I u := by
    have l : HasDerivWithinAt (fun v => v/r) (1/r) I u := ((hasDerivAt_id' u).div_const r).hasDerivWithinAt
    have h := ((ref.spatial _ (map hu)).1.comp u l map).const_mul (r^2)
    convert h using 1
    · funext v
      dsimp [f,y,scaledReading,Function.comp_def]
      field_simp [rp.ne']
    · dsimp [p,y]; field_simp [rp.ne']
  have lower (u : ℝ) (hu : u∈I) : (1/1152:ℝ)*u-E*r^2 ≤ r*p (u/r) := by
    have a := mul_le_mul_of_nonneg_left (ref.spatial _ (map hu)).2.2 rp.le
    have id : r*((u/r)/1152-E*r) = (1/1152:ℝ)*u-E*r^2 := by field_simp [rp.ne']
    exact id ▸ a
  have clos (u : ℝ) (hu : u∈I) : |m u-f u| ≤ mapTubeBudget U K*r^2 := by
    let q : Plane := (x u,m u)
    let s : Plane := (x u,f u)
    have xb : x u∈bridge U.δ w := outward_bridge w ⟨hu.1,hu.2.trans (by linarith only [valid.1])⟩
    have eqm := paste_on_bridge ad.1 w xb hl
    have qr : ‖q‖ ≤ d := by
      have a := admitted_point_room ad.1 valid region w (Or.inr xb) hl
      rwa [eqm] at a
    have ss : s = innerPoint w r Y (u/r,L) := by
      unfold s x f innerPoint
      apply Prod.ext
      · dsimp only; field_simp [rp.ne']
      · rfl
    have sr := (ref.room _ (map hu))
    rw [← ss] at sr
    have d0 : 0 ≤ d := (norm_nonneg _).trans qr
    have fastm := admitted_map_fast box hΩ hn hj η0 B0 valid region da rp r1 ep lp small row wt ord ad (Or.inr xb) hl
    have fastm := fastm.2
    rw [eqm] at fastm
    have fastf := ref.fast _ (map hu)
    rw [scaledRates,scaledState_apply,rateRead_apply,chart_reading rp,← ss] at fastf
    change F s/r^2 ∈ Icc (1/8:ℝ) 3 at fastf
    have fs : |F s| ≤ 3*r^2 := by
      have lo := (le_div_iff₀ (sq_pos_of_pos rp)).mp fastf.1
      rw [abs_of_nonneg (by linarith only [lo,sq_nonneg r] : 0≤F s)]
      exact (div_le_iff₀ (sq_pos_of_pos rp)).mp fastf.2
    have e := (fast_slow_pair_secants box hj η0 ep lp (qr.trans da) (sr.trans (by linarith only [da,d0]))).1
    change |F q-F s+(m u-f u)| ≤ K* |x u-x u|+η* |m u-f u| at e
    rw [sub_self,abs_zero,mul_zero,zero_add] at e
    have b := abs_sub_le (m u-f u) (F s-F q) 0
    rw [sub_zero,sub_zero,show m u-f u-(F s-F q)=F q-F s+(m u-f u) by ring] at b
    have tri := abs_sub (F s) (F q)
    change |F q| ≤ _ at fastm
    unfold mapTubeBudget
    nlinarith only [b,e,tri,fs,fastm,mul_le_mul_of_nonneg_right η1 (abs_nonneg (m u-f u))]
  have md := admitted_inner_slice ad.1 valid valid.2.2.1.le w hl
  dsimp only
  intro u hu
  have e := slope_lower_from_tube rp r1 wide (by norm_num) E0 C0 valid.2.2.1.le
    (fun u hu => (md.1 u hu).1) fd lower md.2 clos u hu
  change u/1152-mapSlopeLoss U K Kf*r ≤ derivWithin m I u
  unfold mapSlopeLoss
  dsimp [E] at e
  linarith only [e]

end
end RKPilot.SmallStep.CompactFold.IndependentWings
