module
public import RKPilot.GeneralTableau.DividedStepSecond
public import RKPilot.GeneralTableau.CoupledInverse
import all RKPilot.GeneralTableau.CoupledInverse

/-! Keep the local second jets when completing the two coordinates of the RK
step. The field box, critical graph, cutoffs and continued stages are shared. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter Physical
open scoped Topology ContDiff
noncomputable section
variable {ρ Ω : Radii} {G : Set (Data ρ)} {n : ℕ}

/-- Both coordinates here come from the canonical stage output, on the full
buffer around the physical collar. -/
def rawSecondOnBox (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform) (w : Wing)
    (d ν h A C₂ : ℝ) : Prop :=
  let p := fun s : Plane × ℝ => chartOutput (oriented T w) J φ d ν (w.sign*h) s.2 s.1
  ∀ z ∈ chartRectangle U, ∀ v, |v| ≤ A+1 →
    (∀ dest, branch (oriented T w) (vector J ν (ν*z.2)) U.stageRegion w.sign h
      (chartInput φ ν v z) dest ↔ dest = p (z,v)) ∧
    transverseSecondJet (fun s => (p s).1) (fun s => dividedHeight φ ν (p s)) (z,v) ν h C₂

/-- Retain the second variations from the *same* compact field box when
applying the fixed-height completion and the coupled inverse. -/
theorem uniform_coupled_transverse_second (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (F : Family) (CW A₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∃ C₂ > (0:ℝ),
      ∃ A : ℝ, ∃ ap : max 1 A₀ < A, ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ),
      ∃ χ : Wing → Plane → ℝ, ∃ K > (0:ℝ),
      U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ J ∈ G, ∀ x, |x| ≤ 3*U.δ → ContDiffAt ℝ 2 (φ J) x) ∧
      (∀ w, ChartCutoff U w (χ w) K) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Icc 0 H, ∀ w,
        rawSecondOnBox (F.atParam θ) J (φ J) U w d (r^2) h A C₂ ∧
        ∃ E P D, coupledChart (F.atParam θ) J (φ J) U w d (r^2) h A κ C
          ((le_max_left 1 A₀).trans ap.le) (χ w) E P D := by
  obtain ⟨R,rp,H,hp,κ,kp,Cn,_,A,ap,U,φ,valid,h4,ke,d8,ka,crit,_,win,dom,
    ⟨d,K,η,B,W,geo⟩,normal⟩ := uniform_normal_contraction_with_bounds hΩ hn F CW A₀
  have a1 := (le_max_left 1 A₀).trans ap.le
  obtain ⟨C₀,cp,cells⟩ := uniform_joint_base_cells hΩ hn geo valid d8 a1
  obtain ⟨C₂,c₂p,second⟩ := uniform_divided_transverse_second hΩ hn geo valid d8
  obtain ⟨Kχ,χp,χ,cut⟩ := uniform_chart_cutoff valid
  obtain ⟨Z,z1,zb⟩ := normal_taper_bound a1
  let C := 1+C₀*(Kχ+1)+(1+Z*(A+1))*((C₀+κ*(A+1))*Kχ+C₀)+(Z+1)*C₀
  have hb₁ : 0 ≤ C₀*(Kχ+1) := by positivity
  have hb₂ : 0 ≤ (1+Z*(A+1))*((C₀+κ*(A+1))*Kχ+C₀) := by positivity
  have hb₃ : 0 ≤ (Z+1)*C₀ := by positivity
  have Cp : 0 < C := by dsimp [C]; linarith only [hb₁,hb₂,hb₃]
  let H' := min H (1/(8*(C+3)))
  have hp' : 0 < H' := lt_min hp (by positivity)
  refine ⟨R,rp,H',hp',κ,kp,C,Cp,C₂,c₂p,A,ap,U,φ,d,geo.field.radius_pos,χ,Kχ,χp,
    valid,geo.region,crit,fun J hJ x hx => ((geo.graph J hJ x hx).2.2.1).of_le (by simp),cut,win,dom,?_⟩
  intro J hJ θ r hr h hh w
  have hH := hh.2.trans (min_le_left .. : H' ≤ H)
  have hh₀ : h ∈ Icc 0 H := ⟨hh.1,hH⟩
  have νb : r^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg r,(geo.radii r hr).1⟩
  have budget : (C+3)*h ≤ 1/8 := by
    have bound := (le_div_iff₀ (by positivity : 0 < 8*(C+3))).mp
      (hh.2.trans (min_le_right .. : H' ≤ 1/(8*(C+3))))
    linarith only [bound]
  have kh : C*h*r^2 ≤ 1/8 :=
    (mul_le_of_le_one_right (mul_nonneg Cp.le hh.1) νb.2).trans (by linarith only [budget,hh.1])
  have localJets := cells J hJ θ r hr h hh₀ w
  have onBox (z) (hz : z ∈ chartRectangle U) (v) (hv : |v| ≤ A+1) :=
    localJets z (abs_le.mpr hz.1) hz.2 v hv
  obtain ⟨E,P,base,formula⟩ := complete_base_chart_with_formula a1 hh.1 νb.1 kp.le χp.le
    (by linarith : 0 ≤ Z) cp.le Cp.le (cut w) geo.region zb
    (by dsimp [C]; linarith only [hb₂,hb₃]) (by dsimp [C]; linarith only [hb₁,hb₃])
    (by linarith only [kh]) (hH.trans h4) (by linarith only [ke,d8]) ka
    (fun z hx hl v hv => (localJets z hx hl v hv).1) (normal J hJ θ r hr h hh₀ w)
  obtain ⟨regE,regP,vertical⟩ := joint_cutoff_coordinates a1 (mul_nonneg (mul_nonneg cp.le hh.1) νb.1)
    (by linarith : 0 ≤ Z) (cut w) zb base formula onBox
  have cap : (Z+1)*(C₀*h*r^2) ≤ C*h*r^2 := by
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by dsimp [C]; linarith only [hb₁,hb₂]) hh.1) νb.1
  obtain ⟨D,chart⟩ := couple_chart a1 hh.1 kp.le Cp.le νb budget base formula regE regP
    (fun z v u => (vertical z v u).trans (mul_le_mul_of_nonneg_right cap (abs_nonneg _)))
  exact ⟨second J hJ θ r hr h hh₀ w,E,P,D,chart⟩

/-- Transfer the raw jet to the completed map on the open plateau around
every graph input, including at the boundary of the paper's closed collar. -/
theorem coupledChart.transverse_at_graph {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
    {w : Wing} {d ν h A κ C C₂ K : ℝ} {a1 : 1 ≤ A} {χ : Plane → ℝ} {E P D}
    (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D) (cut : ChartCutoff U w χ K)
    (jets : rawSecondOnBox T J φ U w d ν h A C₂) {z : Plane} (hz : z ∈ normalBase U w)
    {v : ℝ} (hv : |v| ≤ A) :
    transverseSecondJet (fun s : Plane × ℝ => (E s.2 s.1).1) (fun s => P s.1 s.2) (z,v) ν h C₂ := by
  let p := fun s : Plane × ℝ => chartOutput (oriented T w) J φ d ν (w.sign*h) s.2 s.1
  have inBox {t : Plane} (ht : t ∈ normalBase U w) : t ∈ chartRectangle U := by
    obtain ⟨hx,hL⟩ := cut.support t ((cut.plateau t ht) ▸ one_ne_zero)
    exact ⟨abs_le.mp hx.1,hL⟩
  have jet := (jets z (inBox hz) v (by linarith)).2
  have germ : ∀ᶠ s : Plane × ℝ in 𝓝 (z,v),
      (E s.2 s.1).1 = (p s).1 ∧ P s.1 s.2 = dividedHeight φ ν (p s) := by
    have nearZ := (cut.open_base.preimage continuous_fst).mem_nhds (x := (z,v)) hz
    have nearV := (isOpen_lt (continuous_abs.comp (continuous_snd (X := Plane))) continuous_const).mem_nhds
      (x := (z,v)) (show |v| < A+1/4 by linarith)
    filter_upwards [nearZ,nearV] with s hs hv'
    obtain ⟨b,actual,fw,out⟩ := c.fixed.agreement s.1 hs s.2 hv'.le
    have identify := ((jets s.1 (inBox hs) s.2 (by dsimp at hv'; linarith)).1 b).mp ((actual b).mpr rfl)
    have fx : (E s.2 s.1).1 = b.1 := by rw [fw]
    exact ⟨fx.trans (congrArg Prod.fst identify),out.trans (congrArg _ identify)⟩
  let X := fun s : Plane × ℝ => (E s.2 s.1).1
  let N := fun s : Plane × ℝ => P s.1 s.2
  have hx : X =ᶠ[𝓝 (z,v)] (fun s => (p s).1) := germ.mono fun _ t => t.1
  have hn : N =ᶠ[𝓝 (z,v)] (fun s => dividedHeight φ ν (p s)) := germ.mono fun _ t => t.2
  refine ⟨jet.base_regular.congr_of_eventuallyEq hx,jet.normal_regular.congr_of_eventuallyEq hn,?_⟩
  intro a b ha hb bx
  change |secondVariation X _ _ _| ≤ _ ∧ |secondVariation N _ _ _| ≤ _
  rw [SecondVariation.congr hx,SecondVariation.congr hn]
  exact jet.bounds a b ha hb bx

end
end RKPilot.SmallStep.CompactFold
