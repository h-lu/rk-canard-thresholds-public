module
public import RKPilot.GeneralTableau.DotMatchedShiftedWingMap
public import RKPilot.GeneralTableau.DotMatchedFittedCollar
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning IndependentWings AdmissionJets
open CommonCompletion ActualDetuningReadback ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section


set_option maxHeartbeats 1400000 in
/-- One common budget and rectangle for arbitrary choices of shifted
collars. The two step directions use the same glued selection. -/
theorem shifted_map_on_chart {ρ Ω : Radii} {G : Set (Data ρ)} {F : Family}
    {U : Uniform} {φ : Data ρ → ℝ → ℝ} {R H A d Kf η Bt₀ W B σ D : ℝ}
    (hΩ : ∀ i, 0<Ω i ∧ Ω i<ρ i) (hn : normalized G)
    (geo : CollarChartBounds Ω G F U φ R H A d Kf η Bt₀ W)
    (valid : U.valid) (Rp : 0<R) (Hp : 0<H) (bp : 0<B) (sp : 0<σ) (d1 : 1≤D) :
    ∃ P≥(1:ℝ), (∀ J∈G, ∀ x, |x|<3*U.δ → JetBound (𝕜 := ℝ) 7 P (φ J) x) ∧
    ∃ R' ∈ Ioc 0 R, ∃ H' ∈ Ioc 0 H, ∀ J∈G, ∀ θ : F.Param,
      ∀ r ∈ Ioc 0 R', ∀ h∈ Ioc 0 H', ∀ {E Kₑ K C : ℝ}
      {S : Wing→Plane→ℝ} {e : Wing→Plane≃ₜ Plane} {a : Wing→ℝ→ℝ}
      {N : Wing→ℝ→ℕ} {y : Wing→ℝ→ℝ},
      (∀ w, ShiftedPaste (F.atParam θ) J (φ J) U w d r h B σ E Kₑ K C D
        (S w) (e w) (a w) (N w) (y w)) →
      (∀ w, ∀ x∈collar U.δ w ∪ bridge U.δ w, ∀ L∈Icc U.Llo U.Lhi,
        ‖(x,gluedHeight (F.atParam θ) J (φ J) U w d r h (S w) (a w) (N w) (outward w*x,L))‖ ≤ 3*d/8) ∧
      mapOK (bridgeAdmissionGeometry U (P+max B D)) (φ J) J (F.atParam θ) r h
        (gluedSelection (F.atParam θ) J (φ J) U d r h S a N) := by
  obtain ⟨P,p1,_,_,curve,_⟩ := uniform_critical_rate_jets hΩ hn geo 7
  obtain ⟨Bt,bt1,tables⟩ := A06.family_bounds F
  have dp := geo.field.radius_pos
  have k1 := geo.field.bound_one
  have uδ := valid.1
  let D₁ := max B D
  let cap := P+D₁
  have Dp : 0<D₁ := bp.trans_le (le_max_left ..)
  have cap1 : 1≤cap := p1.trans (le_add_of_nonneg_right Dp.le)
  have criticalRoom (J : Data ρ) (hj : J∈G) (x : ℝ) (hx : |x|≤2*U.δ) :
      ‖(x,φ J x)‖≤d/3 := by
    apply norm_prod_le_iff.mpr
    refine ⟨hx.trans (by linarith only [geo.room]),?_⟩
    exact (geo.graph J hj x (hx.trans (by linarith only [uδ]))).1.trans (by linarith only [dp])
  let R' := min R (min 1 (d/(24*D₁)))
  let H' := min H (min (U.δ/(8*Bt*Kf)) (min (d/(4*Bt*Kf)) (min (1/(2*Bt*Kf)) (1/(96*Bt*Kf*cap)))))
  refine ⟨P,p1,curve,R',⟨by unfold R'; positivity,min_le_left ..⟩,
    H',⟨by unfold H'; positivity,min_le_left ..⟩,?_⟩
  intro J hj θ r hr h hh E Kₑ K C S e a N y cert
  let T := F.atParam θ
  have rr : r ∈ Ioc 0 R := ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  have r1 : r≤1 := hr.2.trans ((min_le_right ..).trans (min_le_left ..))
  have margin : r^2*D₁≤d/24 := by
    have b := (le_div_iff₀ (show 0<24*D₁ by positivity)).mp (hr.2.trans ((min_le_right ..).trans (min_le_right ..)))
    have c : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 hr.1.le]
    nlinarith only [b,mul_le_mul_of_nonneg_right c Dp.le]
  let Z := gluedSelection T J (φ J) U d r h S a N
  have room (w : Wing) (x : ℝ) (hx : x∈collar U.δ w ∪ bridge U.δ w) (L : ℝ) (hl : L∈Icc U.Llo U.Lhi) :
      ‖(x,Z.paste U.δ w x L)‖≤3*d/8 := by
    rcases hx with hc|hb
    · have law : Z.paste U.δ w x L=φ J x+r^2*S w (x,L) := by simp [Selection.paste,hc,Z,gluedSelection]
      rw [law]
      exact (cert w).incoming.numeric.room (x,L) ⟨hc,hl⟩
    · rw [gluedSelection_paste]
      exact (cert w).glued_room valid hr.1 r1 bp.le dp sp margin (criticalRoom J hj) x hb L hl
  have ad : admittedGraphs (bridgeAdmissionGeometry U cap) (φ J) r Z 4 cap := by
    intro w
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx L hl
      exact (gluedSelection_agrees (T := T) (J := J) (φ := φ J) (U := U) (d := d)
        (r := r) (h := h) (S := S) (a := a) (N := N) w (L := L) hx.1).symm
    · intro x hx L hl
      change (x,Z.paste U.δ w x L)∈U.graphRegion
      rw [geo.physical.1,mem_ball_zero_iff]
      exact (room w x hx L hl).trans_lt (by linarith only [dp])
    · exact jetBounds_mono (cert w).incoming.numeric.mixed (fun i _ =>
        mul_le_mul_of_nonneg_right (by change B≤P+max B D; linarith only [p1,le_max_left B D]) (sq_nonneg r))
    · exact (cert w).glued_mixed valid hr.1 r1 bp.le (zero_le_one.trans d1)
        (zero_le_one.trans p1) sp (curve J hj)
  have hb := hh.2
  simp only [H',le_min_iff] at hb
  obtain ⟨_,hBuffer,hMargin,hSmall,hSecant⟩ := hb
  have buffer : h*Bt*Kf≤U.δ/8 := by
    nlinarith only [(le_div_iff₀ (by positivity : 0<8*Bt*Kf)).mp (hBuffer)]
  have stepMargin : h*Bt*Kf≤d/4 := by
    nlinarith only [(le_div_iff₀ (by positivity : 0<4*Bt*Kf)).mp (hMargin)]
  have contraction : h*Bt*Kf≤1/2 := by
    nlinarith only [(le_div_iff₀ (by positivity : 0<2*Bt*Kf)).mp (hSmall)]
  have secantSmall : 2*h*Bt*Kf*cap≤1/48 := by
    nlinarith only [(le_div_iff₀ (by positivity : 0<96*Bt*Kf*cap)).mp (hSecant)]
  obtain ⟨row,inv,wt⟩ := tables θ
  refine ⟨?_,ad,?_⟩
  · intro w x hx L hl
    have b := room w x hx L hl
    unfold Z at b
    rw [gluedSelection_paste] at b
    exact b
  intro w
  dsimp only
  intro x hx L hl
  change L∈Icc U.Llo U.Lhi at hl
  let V := vector J (r^2) (r^2*L)
  have slice : SliceBounds V (r^2) d Kf η := by
    have m := (geo.radii r rr).2.2
    have ll := geo.detuning L ⟨by linarith only [hl.1],by linarith only [hl.2]⟩
    apply field_slice hΩ hn geo.field geo.tolerance.1 hj ⟨sq_nonneg _,(geo.radii r rr).1⟩
    · linarith only [le_mul_of_one_le_right (sq_nonneg r) geo.width,m,dp]
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    linarith only [mul_le_mul_of_nonneg_left ll (sq_nonneg r),m,dp]
  have box : AdmissionStageBox T V d h Bt Kf :=
    ⟨dp,hh.1.le,bt1,k1,row,inv,wt,contraction,stepMargin,slice.bounded,slice.lip⟩
  have law := (cert w).wing_map_branches valid sp geo.region geo.physical.1
    geo.physical.2.1 geo.physical.2.2 hr.1 hh.1 cap1 ad hl box buffer secantSmall hx
  change (∃! out, branch T V U.stageRegion 1 h (x,Z.paste U.δ w x L) out) ∧
    (∃! pre, branch (inverseTable T) V U.stageRegion (-1) h (x,Z.paste U.δ w x L) pre) ∧
    (∀ out, branch T V U.stageRegion 1 h (x,Z.paste U.δ w x L) out →
      U.driftLo*h*r^2≤out.1-x ∧ out.1-x≤3*h*r^2 ∧
        (out.1∈collar U.δ w ∪ bridge U.δ w → out=(out.1,Z.paste U.δ w out.1 L))) ∧
    (∀ pre, branch (inverseTable T) V U.stageRegion (-1) h (x,Z.paste U.δ w x L) pre →
      pre.1∈collar U.δ w ∪ bridge U.δ w → pre=(pre.1,Z.paste U.δ w pre.1 L))
  rw [geo.physical.2.1]
  exact law

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
