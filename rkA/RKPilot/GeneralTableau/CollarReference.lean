module
public import RKPilot.GeneralTableau.NormalConsistency
public import RKPilot.GeneralTableau.Location
public import RKPilot.GeneralTableau.GraphTransform
import all RKPilot.GeneralTableau.CoupledInverse

/-! The reduced reference extended by the very cutoffs of the numerical map.
Its root is taken at the joint leading face. No fixed-positive-step value of
the divided-height quotient at radius zero is used. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter Physical
open scoped Topology ContDiff
noncomputable section
variable {ρ Ω : Radii} {G : Set (Data ρ)} {n : ℕ}

/-- On the height plateau the completion blends the physical normal rate
with the exterior rate −κv. -/
def cutoffCriticalRate (J : Data ρ) (φ : ℝ → ℝ) (w : Wing) (κ : ℝ)
    (χ : Plane → ℝ) (z : Plane) (v : ℝ) : ℝ :=
  χ z * criticalNormal J φ w z v - (1-χ z)*κ*v

/-- Quantitative consistency for the two coordinates of the same completed
chart, including its transition region and its entire exterior. -/
theorem coupledChart.critical_consistency {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
    {w : Wing} {d ν h A κ C K M : ℝ} {a1 : 1 ≤ A} {χ : Plane → ℝ} {E P D}
    (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D) (cut : ChartCutoff U w χ K)
    (raw : consistentCollarStep T J φ U w d ν h A M) (mp : 0 ≤ M) (hp : 0 ≤ h) (vp : 0 ≤ ν)
    (z : Plane) (v : ℝ) (hv : |v| ≤ A) :
    ‖E v z-z‖ ≤ M*h*ν ∧ |P z v-v-h*cutoffCriticalRate J φ w κ χ z v| ≤ M*h*(h+ν) := by
  let X := (chartOutput (oriented T w) J φ d ν (w.sign*h) v z).1
  let N := dividedHeight φ ν (chartOutput (oriented T w) J φ d ν (w.sign*h) v z)
  have plateau : normalTaper A a1 v = 1 := (normalTaper A a1).one_of_mem_closedBall
    (by simp only [mem_closedBall,Real.dist_eq,sub_zero]; change |v| ≤ A+1/4; linarith)
  have base : ‖E v z-z‖ = |χ z*(X-z.1)| := by
    rw [c.fixed.cutoff,plateau]
    simp [X,Prod.norm_def]
    positivity
  have normal : P z v-v-h*cutoffCriticalRate J φ w κ χ z v =
      χ z*(N-v-h*criticalNormal J φ w z v) := by
    rw [(c.normal_formula z).1 v (by linarith)]
    unfold cutoffCriticalRate
    dsimp only [N]
    ring
  rw [base,normal]
  by_cases hz : χ z = 0
  · simp [hz,mul_nonneg (mul_nonneg mp hp) vp,mul_nonneg (mul_nonneg mp hp) (add_nonneg hp vp)]
  obtain ⟨side,L⟩ := cut.support z hz
  obtain ⟨_,_,travel,consistency,_⟩ := raw z ⟨abs_le.mp side.1,L⟩ v (by linarith)
  have bound (y : ℝ) : |χ z*y| ≤ |y| := by
    rw [abs_mul,abs_of_nonneg (cut.range z).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (cut.range z).2
  exact ⟨(bound _).trans travel,(bound _).trans consistency⟩

/-- Keep the field box used for the raw consistency estimate when invoking the
parent's physical cutoff, joint columns and coupled inverse constructors. -/
theorem uniform_consistent_charts (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (F : Family) (CW A₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∃ M > (0:ℝ),
      ∃ A : ℝ, ∃ ap : max 1 A₀ < A, ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ),
      ∃ χ : Wing → Plane → ℝ, ∃ Kχ > (0:ℝ),
      U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ w, ChartCutoff U w (χ w) Kχ) ∧
      (∀ J ∈ G, ∀ w x, nearCollar U.δ w x → reducedNormalSlope J (φ J) w x ≤ -5*κ ∧
        DifferentiableAt ℝ (physicalRates J) (criticalPoint (φ J) x)) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      U.δ ≤ 1/8 ∧ (∃ H₀ K η B W, H ≤ H₀ ∧ CollarChartBounds Ω G F U φ R H₀ A d K η B W) ∧
      ∀ J ∈ G, ∀ (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H, ∀ w,
        consistentCollarStep (F.atParam θ) J (φ J) U w d (r^2) h A M ∧
        ∃ E P D, coupledChart (F.atParam θ) J (φ J) U w d (r^2) h A κ C
          ((le_max_left 1 A₀).trans ap.le) (χ w) E P D := by
  obtain ⟨R,rp,H,hp,κ,kp,_,_,A,ap,U,φ,valid,h4,ke,d8,ka,crit,sign,win,dom,
    ⟨d,K,η,B,W,geo⟩,normal⟩ := uniform_normal_contraction_with_bounds hΩ hn F CW A₀
  have a1 := (le_max_left 1 A₀).trans ap.le
  obtain ⟨M,mp,raw⟩ := uniform_normal_consistency hΩ hn geo valid d8 a1
  obtain ⟨C₀,cp,cells⟩ := uniform_joint_base_cells hΩ hn geo valid d8 a1
  obtain ⟨Kχ,χp,χ,cut⟩ := uniform_chart_cutoff valid
  obtain ⟨Z,z1,zb⟩ := normal_taper_bound a1
  obtain ⟨_,_,rateReg⟩ := uniform_rate_derivative hΩ hn geo.field
  let baseCost := C₀*(Kχ+1)
  let normalCost := (1+Z*(A+1))*((C₀+κ*(A+1))*Kχ+C₀)
  let heightCost := (Z+1)*C₀
  let C := max 1 (max baseCost (max normalCost heightCost))
  have Cp : 0 < C := zero_lt_one.trans_le (le_max_left ..)
  have cb : baseCost ≤ C := (le_max_left ..).trans (le_max_right ..)
  have cn : normalCost ≤ C := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have cv : heightCost ≤ C := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  let H' := min H (1/(8*(C+3)))
  refine ⟨R,rp,H',lt_min hp (by positivity),κ,kp,C,Cp,M,mp,A,ap,U,φ,d,geo.field.radius_pos,χ,Kχ,χp,
    valid,geo.region,crit,cut,?_,win,dom,d8,⟨H,K,η,B,W,min_le_left ..,geo⟩,?_⟩
  · intro J hJ w x hx
    have xb : |x| ≤ 3*U.δ := by linarith only [hx.1,valid.1]
    have dp := geo.field.radius_pos
    have inside : ‖criticalPoint (φ J) x‖ ≤ d := norm_prod_le_iff.mpr
      ⟨norm_prod_le_iff.mpr ⟨xb.trans (geo.room.le.trans (by linarith)),
        ((geo.graph J hJ x xb).1).trans (by linarith)⟩,by simpa [criticalPoint] using dp.le⟩
    exact ⟨sign J hJ w x hx,((rateReg J hJ).1 _ inside).differentiableAt (by decide)⟩
  intro J hJ θ r hr h hh w
  have hh₀ : h ∈ Icc 0 H := ⟨hh.1.le,hh.2.trans (min_le_left ..)⟩
  have νb : r^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg r,(geo.radii r hr).1⟩
  have budget : (C+3)*h ≤ 1/8 := by
    have b := (le_div_iff₀ (by positivity : 0 < 8*(C+3))).mp
      (hh.2.trans (min_le_right .. : H' ≤ 1/(8*(C+3))))
    linarith only [b]
  have small : C*h*r^2 ≤ 1/2 := (mul_le_of_le_one_right (mul_nonneg Cp.le hh.1.le) νb.2).trans
    (by linarith only [budget,hh.1.le])
  have localJets := cells J hJ θ r hr h hh₀ w
  have onBox (z) (hz : z ∈ chartRectangle U) (v) (hv : |v| ≤ A+1) := localJets z (abs_le.mpr hz.1) hz.2 v hv
  obtain ⟨E,P,base,formula⟩ := complete_base_chart_with_formula a1 hh.1.le νb.1 kp.le χp.le
    (by linarith : 0 ≤ Z) cp.le Cp.le (cut w) geo.region zb cb cn small (hh₀.2.trans h4)
    (by linarith only [ke,d8]) ka (fun z hx hl v hv => (localJets z hx hl v hv).1)
    (normal J hJ θ r hr h hh₀ w)
  obtain ⟨regE,regP,vertical⟩ := joint_cutoff_coordinates a1 (mul_nonneg (mul_nonneg cp.le hh.1.le) νb.1)
    (by linarith : 0 ≤ Z) (cut w) zb base formula onBox
  have cap : (Z+1)*(C₀*h*r^2) ≤ C*h*r^2 := by
    simpa only [heightCost,mul_assoc] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cv hh.1.le) νb.1
  obtain ⟨D,c⟩ := couple_chart a1 hh.1.le kp.le Cp.le νb budget base formula regE regP
    (fun z v u => (vertical z v u).trans (mul_le_mul_of_nonneg_right cap (abs_nonneg _)))
  exact ⟨raw J hJ θ r hr h hh₀ w,E,P,D,c⟩

private theorem leading_face_le {a b C R H : ℝ} (rp : 0 < R) (hp : 0 < H)
    (bound : ∀ r ∈ Ioc 0 R, ∀ h ∈ Ioc 0 H, a ≤ b+C*(h+r^2)) : a ≤ b := by
  have limit : Tendsto (fun t : ℝ => b+C*(t+t^2)) (𝓝[>] 0) (𝓝 b) := by
    have reg : Continuous (fun t : ℝ => b+C*(t+t^2)) := by fun_prop
    simpa using ((reg.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)).tendsto
  apply ge_of_tendsto limit
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds rp),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)] with t ht tr th
  exact bound t ⟨ht,le_of_lt tr⟩ t ⟨ht,le_of_lt th⟩

/-- The leading normal root of this particular cutoff is globally in the strip.
Its slope comes from the uniform base column on the same completed maps. -/
theorem cutoff_reference {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform} {w : Wing} {T : Table n}
    {A κ C M K R H d : ℝ} {a1 : 1 ≤ A} {χ : Plane → ℝ}
    (rp : 0 < R) (hp : 0 < H) (kp : 0 < κ) (mp : 0 ≤ M) (cut : ChartCutoff U w χ K)
    (side : ∀ x, nearCollar U.δ w x → reducedNormalSlope J φ w x ≤ -5*κ ∧
      DifferentiableAt ℝ (physicalRates J) (criticalPoint φ x))
    (family : ∀ r ∈ Ioc 0 R, ∀ h ∈ Ioc 0 H,
      consistentCollarStep T J φ U w d (r^2) h A M ∧
      ∃ E P D, coupledChart T J φ U w d (r^2) h A κ C a1 χ E P D) :
    ∃ Q : Plane → ℝ, (∀ z, cutoffCriticalRate J φ w κ χ z (Q z) = 0) ∧
      (∀ z, |Q z| ≤ A) ∧ graphSlope (C/κ) Q ∧
      (∀ z ∈ normalBase U w, Q z = collarGamma J φ z) := by
  let f := cutoffCriticalRate J φ w κ χ
  let b := fun z : Plane => (1-χ z)*κ-χ z*reducedNormalSlope J φ w z.1
  have affine (z : Plane) (v : ℝ) : f z v = f z 0 - b z*v := by
    by_cases zero : χ z = 0
    · simp [f,cutoffCriticalRate,b,zero]
    have raw := criticalNormal_affine w (side _ (cut.support z zero).1).2 v
    dsimp only [f,cutoffCriticalRate,b]
    rw [raw]
    ring
  have gap (z : Plane) : κ ≤ b z := by
    by_cases zero : χ z = 0
    · simp [b,zero]
    have ng := (side _ (cut.support z zero).1).1
    dsimp only [b]
    linarith only [mul_le_mul_of_nonneg_left (ng.trans (by linarith : -5*κ ≤ -κ)) (cut.range z).1]
  let Q := fun z => f z 0 / b z
  have hit (z) : f z (Q z) = 0 := by
    rw [affine]
    dsimp only [Q]
    field_simp [(kp.trans_le (gap z)).ne']
    ring
  have ends (z) : f z A ≤ -1 ∧ 1 ≤ f z (-A) := by
    suffices both : ∀ r ∈ Ioc 0 R, ∀ h ∈ Ioc 0 H,
        f z A ≤ -1+M*(h+r^2) ∧ -f z (-A) ≤ -1+M*(h+r^2) by
      have lo := leading_face_le rp hp (fun r hr h hh => (both r hr h hh).2)
      exact ⟨leading_face_le rp hp (fun r hr h hh => (both r hr h hh).1),by linarith⟩
    intro r hr h hh
    obtain ⟨raw,E,P,D,c⟩ := family r hr h hh
    have atA : |A| ≤ A := (abs_of_nonneg (zero_le_one.trans a1)).le
    have atNeg : |-A| ≤ A := by rwa [abs_neg]
    have inward := (c.fixed.normal.2.2.2 z).2.2.2
    have plus := abs_le.mp (c.critical_consistency cut raw mp hh.1.le (sq_nonneg r) z A atA).2
    have minus := abs_le.mp (c.critical_consistency cut raw mp hh.1.le (sq_nonneg r) z (-A) atNeg).2
    constructor <;> apply le_of_mul_le_mul_left _ hh.1
    · change h*f z A ≤ h*(-1+M*(h+r^2))
      linarith only [plus.1,(abs_le.mp (inward A atA)).2,show
        h*cutoffCriticalRate J φ w κ χ z A = h*f z A from rfl]
    · change h*(-f z (-A)) ≤ h*(-1+M*(h+r^2))
      linarith only [minus.2,(abs_le.mp (inward (-A) atNeg)).1,show
        h*cutoffCriticalRate J φ w κ χ z (-A) = h*f z (-A) from rfl]
  have strip (z) : |Q z| ≤ A := by
    obtain ⟨hi,lo⟩ := ends z
    rw [affine] at hi lo
    exact abs_le.mpr ⟨(le_div_iff₀ (kp.trans_le (gap z))).2 (by linarith only [lo]),
      (div_le_iff₀ (kp.trans_le (gap z))).2 (by linarith only [hi])⟩
  have lip (v : ℝ) (hv : |v| ≤ A) (z y : Plane) : |f z v-f y v| ≤ C*‖z-y‖ := by
    apply leading_face_le (C := 2*M) rp hp
    intro r hr h hh
    obtain ⟨raw,E,P,D,c⟩ := family r hr h hh
    have defect (t : Plane) : |P t v-v-h*f t v| ≤ M*h*(h+r^2) :=
      (c.critical_consistency cut raw mp hh.1.le (sq_nonneg r) t v hv).2
    have eb := c.fixed.normal_secant v z y
    have zerr := abs_le.mp (defect z)
    have yerr := abs_le.mp (defect y)
    apply le_of_mul_le_mul_left _ hh.1
    rw [← abs_of_pos hh.1,← abs_mul,abs_of_pos hh.1]
    apply abs_le.mpr
    constructor <;> linarith only [zerr.1,zerr.2,yerr.1,yerr.2,(abs_le.mp eb).1,(abs_le.mp eb).2]
  have lower (z : Plane) (v u : ℝ) : κ*|v-u| ≤ |f z v-f z u| := by
    rw [affine z v,affine z u,show f z 0-b z*v-(f z 0-b z*u) = -(b z*(v-u)) by ring,
      abs_neg,abs_mul,abs_of_pos (kp.trans_le (gap z))]
    exact mul_le_mul_of_nonneg_right (gap z) (abs_nonneg _)
  refine ⟨Q,hit,strip,?_,?_⟩
  · intro z y
    have lo := lower z (Q z) (Q y)
    have hi := lip (Q y) (strip y) z y
    rw [hit z,zero_sub,abs_neg] at lo
    rw [hit y,sub_zero] at hi
    have bnd := (le_div_iff₀ kp).2 (by linarith only [lo,hi] : |Q z-Q y| *κ ≤ C*‖z-y‖)
    exact bnd.trans_eq (by ring)
  intro z hz
  have one := cut.plateau z hz
  have sg := side _ (cut.support z (one ▸ one_ne_zero)).1
  have zero : f z (collarGamma J φ z) = 0 := by
    simp [f,cutoffCriticalRate,one,collarGamma_root sg.2 (sg.1.trans_lt (by linarith))]
  have compare := reference_root_location_of_coercivity (R := fun _ => f z) (Q := fun _ => Q z)
    (Γ := fun _ => collarGamma J φ z) (a := 0) (h := 0) (fun _ => hit z)
    (fun _ => by simp [zero]) (fun _ => lower z) kp z
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using compare))

end
end RKPilot.SmallStep.CompactFold
