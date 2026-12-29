module
public import RKPilot.GeneralTableau.CollarDetuningBounds
public import RKPilot.GeneralTableau.CollarDetuningStages
public import RKPilot.GeneralTableau.InnerProjectionBounds

/-! The sharp entrance jet after (S2.21) for the constructed numerical
graph of the normalized compact fold and order-two RK families. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube ActualTangent
open InnerProjection CollarDetuning
noncomputable section

/-- The actual collar is selected before the detuning. On the fixed
physical middle overlap and the entire closed fundamental arc, the value
and the first two fixed-abscissa L derivatives of W are O(r²). Each
certified launch uses that same graph, arc and continued physical orbit. -/
theorem uniform_actual_detuning_entrance {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ K > (0:ℝ), ∃ Kt > (0:ℝ), ∃ ℓ > max 1 ℓ₀,
    ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ),
      U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ w (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H, ∃ S e,
        CollarChoice (F.atParam θ) J (φ J) U w d r h ℓ S e ∧ ∀ L ∈ Icc U.Llo U.Lhi,
          (∀ u ∈ Icc (5*U.δ/8) (7*U.δ/8), EntranceJet J (φ J) S (outward w*u) L (r^2) K) ∧
          ∃ a ∈ Icc (3*U.δ/4+h*r^2/64) (3*U.δ/4+3*(h*r^2)), inward w e L a = 3*U.δ/4 ∧
            ∀ u ∈ Icc (3*U.δ/4) a, EntranceJet J (φ J) S (outward w*u) L (r^2) K ∧
              let p := collarGraphPoint (φ J) (r^2) S (base w L u)
              ∃ N > 0, Retained (F.atParam θ) J (φ J) U w d r h L Kt p N ∧
                radius w (orbit (F.atParam θ) J d r h L w p N) ≤ U.δ/8 := by
  obtain ⟨a,Kf,box⟩ := field_box hΩ hn (show (0:ℝ) < 1/128 by norm_num)
  obtain ⟨δ,δp,room,d8,ψ,curve⟩ := uniform_critical_slope hΩ hn box (by norm_num) le_rfl
  let Ω' : Radii := fun i => min (Ω i) (δ/4)
  have inner (i) : 0 < Ω' i ∧ Ω' i < ρ i :=
    ⟨lt_min (hΩ i).1 (by positivity),(min_le_left ..).trans_lt (hΩ i).2⟩
  obtain ⟨R,Rp,H,Hp,κ,κp,C,Cp,ℓ,lp,M,_,Bc,_,B₂,Bp,A,ap,U,φ,d,dp,χ,Kχ,_,σ,sp,Ks,ks,
    _,_,Kt,kt,_,valid,region,_,_,crit,cut,win,dom,selection⟩ :=
    uniform_actual_inner_tube inner hn F CW A₀ ℓ₀
  have a1 := (le_max_left 1 A₀).trans ap.le
  obtain ⟨R₁,rp₁,H₁,hp₁,C₂,c₂p,stage⟩ := reference_jets hΩ hn F box δp room d8
    (fun J hJ => (curve J hJ).2) valid a1
  have probe : ((d/2,0) : Plane) ∈ U.stageRegion := by
    rw [region,mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
    exact ⟨by change |d/2| < d; rw [abs_of_pos (half_pos dp)]; linarith,by simpa using dp⟩
  have coord := dom R ⟨Rp,le_rfl⟩ U.Llo ⟨le_rfl,valid.2.1.le⟩ _ probe 0
  have inside : d/2 < δ/4 := by
    simpa [coords,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp] using
      (coord.trans_le (min_le_right ..) : ‖coords (d/2,0) (R^2) (R^2*U.Llo) 0‖ < δ/4)
  have da : d ≤ a := by linarith
  have lp' := zero_lt_one.trans_le ((le_max_left 1 ℓ₀).trans lp.le)
  let R' := min R (min R₁ 1)
  let k := C*(1+ℓ)
  have kp : 0 < k := by dsimp [k]; positivity
  let H' := min H (min H₁ (min (1/κ) (min (1/k) (U.δ/24))))
  have rp : 0 < R' := lt_min Rp (lt_min rp₁ zero_lt_one)
  have ud := valid.1
  have hp : 0 < H' := lt_min Hp (lt_min hp₁ (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  let K₀ := (Ks+3*ℓ)/κ
  let K₂ := curvatureCost κ C ℓ B₂ C₂
  let width := U.Lhi-U.Llo
  let K := max K₀ (max K₂ (2*K₀/width+K₂*width))
  have pos₀ : 0 < K₀ := by dsimp [K₀]; positivity
  have pos₂ : 0 ≤ K₂ := by dsimp [K₂,curvatureCost,forcingCost]; positivity
  have rR {r : ℝ} (b : r ∈ Ioc 0 R') : r ∈ Ioc 0 R := ⟨b.1,b.2.trans (min_le_left ..)⟩
  refine ⟨R',rp,H',hp,K,pos₀.trans_le (le_max_left ..),Kt,kt,ℓ,lp,U,φ,d,dp,valid,region,crit,
    fun J hJ r hr => win J hJ r (rR hr),?_,?_⟩
  · intro r hr L hL p hp i
    exact (dom r (rR hr) L hL p hp i).trans_le (min_le_left ..)
  intro J hJ w θ r hr h hh
  obtain ⟨Q,_,_,_,_,sel⟩ := selection J hJ w
  obtain ⟨E,P,D,S,e,c,data⟩ := sel θ r (rR hr) h ⟨hh.1,hh.2.trans (min_le_left ..)⟩
  refine ⟨S,e,⟨A,κ,C,M,Bc,B₂,_,χ w,Q,E,P,D,c⟩,?_⟩
  have rcap := hr.2.trans (min_le_right .. : R' ≤ min R₁ 1)
  have r1 := rcap.trans (min_le_right ..)
  have νb : r^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith only [mul_le_mul r1 r1 hr.1.le zero_le_one]⟩
  have hcap := hh.2.trans (min_le_right .. : H' ≤ _)
  have raw := stage J hJ θ w r ⟨hr.1,rcap.trans (min_le_left ..)⟩ h ⟨hh.1,hcap.trans (min_le_left ..)⟩
  have tail := hcap.trans (min_le_right ..)
  have normal : κ*h ≤ 1 := by
    have b := (le_div_iff₀ κp).mp (tail.trans (min_le_left ..)); linarith only [b]
  have tail' := tail.trans (min_le_right ..)
  have small : C*h*r^2*(1+ℓ) ≤ 1 := by
    have b := (le_div_iff₀ kp).mp (tail'.trans (min_le_left ..))
    have cap := mul_le_of_le_one_right (mul_nonneg hh.1.le kp.le) νb.2
    dsimp only [k] at b cap
    nlinarith only [b,cap]
  have travel : 3*(h*r^2) ≤ U.δ/8 := by
    linarith only [mul_le_of_le_one_right hh.1.le νb.2,tail'.trans (min_le_right ..)]
  obtain ⟨roomU,agree⟩ := critical_agreement box hJ valid region (crit J hJ) room inside
    (fun x hx => ⟨((curve J hJ).2 x hx).1,((curve J hJ).2 x hx).2.1⟩)
  have curvature (t : ℝ) (ht : t ∈ Icc U.Llo U.Lhi) {u : ℝ} (hu : u ∈ Icc (5*U.δ/8) (7*U.δ/8)) :
      |secondVariation S (base w t u) detuning detuning| ≤ K₂*r^2 := by
    apply interior_curvature c (cut w) ud νb hh.1 κp Cp.le c₂p.le normal small _ hu
    intro v hv
    exact selected_transverse c (cut w) (data t ht).1 raw region da valid roomU agree sp.le
      (mul_nonneg hh.1.le νb.1) travel ht hv
  intro L hL
  have onBand (u) (hu : u ∈ Icc (5*U.δ/8) (7*U.δ/8)) : EntranceJet J (φ J) S (outward w*u) L (r^2) K := by
    apply jet_from_curvature (K₀ := K₀) (K₂ := K₂) valid c.smooth _ νb.1 pos₂ _ _ hL
    · intro t ht
      exact ((data t ht).2.1 u ⟨by linarith only [hu.1,ud,sp],by linarith only [hu.2,ud]⟩).2.2
    · intro t ht
      exact curvature t ht hu
  obtain ⟨b,hb,atCut,kept⟩ := (data L hL).2.2.2
  refine ⟨onBand,b,hb,atCut,fun u hu => ⟨onBand u ?_,kept u hu⟩⟩
  exact ⟨by linarith only [hu.1,ud],by linarith only [hu.2,hb.2,travel]⟩

end
end RKPilot.SmallStep.CompactFold
