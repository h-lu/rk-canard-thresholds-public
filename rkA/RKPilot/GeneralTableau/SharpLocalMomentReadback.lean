module
public import RKPilot.GeneralTableau.SharpLocalBound

/-! Retain the physical room and the stage smallness already proved
in SharpMomentInterface. The original root construction is unchanged;
this readback exposes the hypotheses needed by the local signed
coefficient estimates. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning FlowLimit
open ActualGluedWingReadback
open scoped ContDiff
noncomputable section

set_option maxHeartbeats 2200000 in
theorem uniform_actual_numeric_root_moments_with_room {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) (A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ h_f > (0:ℝ), ∃ h₀ ∈ Ioc 0 (min h_f 1),
      ∃ B > (0:ℝ), ∃ Bll > (0:ℝ), ∃ Bm > (0:ℝ), ∃ Bv > (0:ℝ),
      ∃ KΓ ≥ (1:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀, ∃ Kf ≥ (1:ℝ), ∃ Df ≥ (1:ℝ),
      ∃ a > (0:ℝ), ∃ K ≥ (1:ℝ), ∃ E > (0:ℝ), ∃ c > (0:ℝ), ∃ V > (0:ℝ), ∃ CW > (0:ℝ),
      ∃ Bt ≥ (1:ℝ), ∃ Kb ≥ (1:ℝ), ∃ Db ≥ (1:ℝ),
      ∃ Bs ≥ (1:ℝ), ∃ Ks ≥ (1:ℝ), ∃ Ds ≥ (1:ℝ),
      ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ), ∃ θ₀ : F.Param, ∃ b > (0:ℝ),
        FieldBox Ω ρ G b Ks (1/128) ∧ d ≤ b/2 ∧
        (∀ θ : F.Param, A06.RowBound (F.atParam θ).1 Bs ∧ A06.RowBound (inverseTable (F.atParam θ)).1 Bs ∧
          ∑ i, |(F.atParam θ).2.1 i| ≤ Bs) ∧
        (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, r^2 ≤ b/2 ∧ |r^2*L| ≤ b/2) ∧ U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
        V < 2*c*CW ∧
        (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Ioo U.Llo U.Lhi) ∧
        (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
        (∀ J ∈ G, 2*c ≤ slopeCoefficient J) ∧
        ∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∃ (Y : Wing → Plane → ℝ) (lamf : ℝ),
          RootedMatchingPair (F.atParam θ₀) J (φ J) U d r h_f C ℓ B Bll Bm Bv KΓ Kf Df a K E c V CW Y lamf ∧
          ∀ θ : F.Param, ∀ h ∈ Ioc 0 h₀,
            ∃ (S : Wing → Plane → ℝ) (e : Wing → Plane ≃ₜ Plane) (aₛ : Wing → ℝ → ℝ)
              (N : Wing → ℝ → ℕ) (y : Wing → ℝ → ℝ) (lamm : ℝ),
              let T := F.atParam θ
              let M := gluedSelection T J (φ J) U d r h S aₛ N
              StepSmall Bs Ks h ∧
              (∀ w, GluedWing T J (φ J) U w d r h C ℓ B Bll Bm Bv KΓ (S w) (e w) (aₛ w) (N w) (y w) ∧
                ∀ L ∈ Icc U.Llo U.Lhi, ∀ u ∈ Icc 0 (U.δ/2),
                  ∃ k z, PaperStoppedChain T J U w d r h L u M k z ∧
                    ∀ k' z', PaperStoppedChain T J U w d r h L u M k' z' → k = k' ∧ ∀ j ≤ k, z j = z' j) ∧
              (∀ w, ∀ L ∈ Icc U.Llo U.Lhi, ActualPrefixComparison T J U w d r h L Bt Kb Db Kf M (Y w)) ∧
              ActualNumericRoot J U r h CW c Bll Bt Kb Db Kf Y M lamf lamm ∧
              (∀ w, ∀ L ∈ Icc U.Llo U.Lhi,
                ActualMomentPrefix T J U w d r h L Bs Ks Ds Kf K C a M (Y w) ∧
                  ActualMomentAnalyticReadback J (φ J) U w b d r h L Ks Ds M (Y w)) := by
  obtain ⟨b,Ks,box⟩ := field_box hΩ hn (show (0:ℝ) < 1/128 by norm_num)
  obtain ⟨Ds,Ds1,rates⟩ := uniform_rate_derivative hΩ hn box
  obtain ⟨Bs,Bs1,tables⟩ := A06.family_bounds F
  let Ω' : Radii := fun i => min (Ω i) (b/8)
  have bp := box.radius_pos
  have smaller (i : Fin 4) : 0 < Ω' i ∧ Ω' i < ρ i :=
    ⟨lt_min (hΩ i).1 (by positivity),(min_le_left ..).trans_lt (hΩ i).2⟩
  obtain ⟨R₀,R₀p,hf,hfp,hprev,hprevp,B,Bp,Bll,Bllp,Bm,Bmp,Bv,Bvp,KΓ,kg,C,Cp,ℓ,ℓp,Kf,Kf1,Df,Df1,
    a,ap,K,K1,E,Ep,c,cp,V,Vp,CW,CWp,Bt,Bt1,Kb,Kb1,Db,Db1,U,φ,d,dp,θ₀,valid,region,crit,margin,win,dom,coef,_,selected⟩ :=
    uniform_actual_numeric_matching_root smaller hn F A₀ ℓ₀
  have probe : ((d/2,0):Plane) ∈ U.stageRegion := by
    rw [region,mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
    exact ⟨by change |d/2| < d; rw [abs_of_pos (half_pos dp)]; linarith,by simpa using dp⟩
  have da : d ≤ b/2 := by
    have p := dom R₀ ⟨R₀p,le_rfl⟩ U.Llo ⟨le_rfl,valid.2.1.le⟩ _ probe 0
    have e : d/2 < b/8 := by
      simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp] using
        (p.trans_le (min_le_right (Ω 0) (b/8)) : ‖coords (d/2,0) (R₀^2) (R₀^2*U.Llo) 0‖ < b/8)
    linarith only [e,bp]
  have params (r : ℝ) (hr : r ∈ Ioc 0 R₀) (L : ℝ) (hl : L ∈ Icc U.Llo U.Lhi) :
      r^2 ≤ b/2 ∧ |r^2*L| ≤ b/2 := by
    have p := dom r hr L hl _ probe
    have e : r^2 < b/8 := by
      simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)] using
        ((p 2).trans_le (min_le_right (Ω 2) (b/8)))
    have f : |r^2*L| < b/8 := by
      simpa [coords,Complex.norm_real,Real.norm_eq_abs] using
        ((p 3).trans_le (min_le_right (Ω 3) (b/8)))
    exact ⟨by linarith only [e,bp],by linarith only [f,bp]⟩
  obtain ⟨R,hr,h₀,hh,tests⟩ := capture_rectangle (U := U) (R₀ := min R₀ (U.δ/2)) (H₀ := hprev)
    (B := Bs) (K := Ks) (D := Ds) (Kf := Kf) (Bll := Bll) (V := V) (CW := CW)
    valid (lt_min R₀p (half_pos valid.1)) hprevp.1 Bs1 box.bound_one (zero_le_one.trans Ds1)
    (zero_le_one.trans Kf1) Bllp.le cp margin
  have rad {r : ℝ} (h : r ∈ Ioc 0 R) : r ∈ Ioc 0 R₀ := ⟨h.1,h.2.trans (hr.2.trans (min_le_left ..))⟩
  have hnew : h₀ ∈ Ioc 0 (min hf 1) := ⟨hh.1,hh.2.trans ((min_le_left ..).trans hprevp.2)⟩
  refine ⟨R,hr.1,hf,hfp,h₀,hnew,B,Bp,Bll,Bllp,Bm,Bmp,Bv,Bvp,KΓ,kg,C,Cp,ℓ,ℓp,Kf,Kf1,Df,Df1,
    a,ap,K,K1,E,Ep,c,cp,V,Vp,CW,CWp,Bt,Bt1,Kb,Kb1,Db,Db1,Bs,Bs1,Ks,box.bound_one,Ds,Ds1,U,φ,d,dp,θ₀,
    b,bp,box,da,tables,(fun r hr L hl => params r (rad hr) L hl),valid,region,crit,margin,(fun J hj r hr => win J hj r (rad hr)),
    (fun r hr L hl p hp i => (dom r (rad hr) L hl p hp i).trans_le (min_le_left ..)),
    coef,?_⟩
  intro J hj r hr'
  obtain ⟨Y,lamf,pair,numeric⟩ := selected J hj r (rad hr')
  refine ⟨Y,lamf,pair,?_⟩
  intro θ h ht
  have ht' : h ∈ Ioc 0 hprev := ⟨ht.1,ht.2.trans (hh.2.trans (min_le_left ..))⟩
  obtain ⟨S,e,aₛ,N,y,lamm,actual,compared,root⟩ := numeric θ h ht'
  let T := F.atParam θ
  let M := gluedSelection T J (φ J) U d r h S aₛ N
  have ⟨r1,small,normal,cap,_,_⟩ := tests r hr' h ht
  have Z1 : 1 ≤ U.δ/(2*r) := (le_div_iff₀ (by have := hr'.1; positivity)).mpr (by
    have b := hr'.2.trans (hr.2.trans (min_le_right R₀ (U.δ/2)))
    linarith only [b])
  obtain ⟨row,inv,wt⟩ := tables θ
  obtain ⟨reg,db,lip⟩ := rates J hj
  refine ⟨S,e,aₛ,N,y,lamm,small,actual,compared,root,?_⟩
  intro w L hl
  have par := params r (rad hr') L hl
  exact actual_moment_prefix box hΩ hn hj valid (crit J hj) region dp da hr'.1 r1 Z1 hl par.1 par.2
    (zero_le_one.trans Bs1) (zero_le_one.trans Ds1) (zero_le_one.trans Kf1) (zero_le_one.trans K1) Cp.le ap
    small normal cap row inv (F.order θ.1 θ.2) wt reg db lip pair.transverse
    (fun l hl u hu => by obtain ⟨k,z,c,_⟩ := (actual w).2 l hl u hu; exact ⟨k,z,c⟩)

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
