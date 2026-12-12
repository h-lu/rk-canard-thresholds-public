module
public import RKPilot.GeneralTableau.CollarReference
import all RKPilot.GeneralTableau.GraphTransform
import Mathlib.Topology.MetricSpace.Thickening

/-! Frozen (S2.17) for the selected numerical graphs on both closed collars. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Physical
noncomputable section
variable {ρ Ω : Radii} {G : Set (Data ρ)} {n : ℕ}

/-- The physical point at a base on the reconstructed numerical graph. -/
def collarGraphPoint (φ : ℝ → ℝ) (ν : ℝ) (S : Plane → ℝ) (z : Plane) : Plane :=
  chartInput φ ν (S z) z

/-- Exact endpoint and the return along the complementary continued branch. -/
def collarEndpoint (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform) (w : Wing)
    (ν h : ℝ) (S : Plane → ℝ) (e : Plane ≃ₜ Plane) (z : Plane) : Prop :=
  let V := vector J ν (ν*z.2)
  let p := collarGraphPoint φ ν S
  (e z).2 = z.2 ∧
    (∀ b, branch (oriented T w) V U.stageRegion w.sign h (p z) b ↔ b = p (e z)) ∧
    ∀ b, branch (inverseTable (oriented T w)) V U.stageRegion (-w.sign) h (p (e z)) b ↔ b = p z

private theorem physical_endpoint {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
    {A κ C M K ν h d ℓ : ℝ} {a1 : 1 ≤ A} {χ : Plane → ℝ} {E P D S e}
    (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    (cut : ChartCutoff U w χ K) (raw : consistentCollarStep T J φ U w d ν h A M)
    (inv : invariantStripGraph E P A S) (step : GraphStep E P (C*h*ν) (1-κ*h) ℓ S e)
    (vp : 0 < ν) (z : Plane) (hz : z ∈ normalBase U w) :
    collarEndpoint T J φ U w ν h S e z := by
  have hv := inv.1 z
  obtain ⟨p,actual,base,normal⟩ := c.fixed.agreement z hz (S z) (by linarith)
  have fw : e z = (p.1,z.2) := (step.inverse.forward z).trans base
  have height : S (e z) = dividedHeight φ ν p := by rw [step.inverse.forward,inv.2.1,normal]
  have px : (e z).1 = p.1 := by rw [fw]
  have phys : collarGraphPoint φ ν S (e z) = p := by
    refine Prod.ext (by exact px) ?_
    change φ (e z).1+ν*S (e z) = p.2
    change S (e z) = (p.2-φ p.1)/ν at height
    rw [px]
    linarith only [(eq_div_iff vp.ne').mp height]
  obtain ⟨side,L⟩ := cut.support z ((cut.plateau z hz) ▸ one_ne_zero)
  obtain ⟨fwd,back,_,_⟩ := raw z ⟨abs_le.mp side.1,L⟩ (S z) (by linarith)
  have selected := (fwd p).mp ((actual p).mpr rfl)
  refine ⟨by rw [fw],fun b => (actual b).trans (by rw [phys]),?_⟩
  intro b
  rw [phys,selected]
  exact back b

/-- The actual map, its unique invariant strip graph, its global one-step defect
on the extended reference and its location. Both ends of a step at a closed
collar face lie in the region of physical agreement. -/
structure locatedCollarGraph (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform)
    (w : Wing) (d ν h A κ C ℓ M : ℝ) (a1 : 1 ≤ A) (χ Q : Plane → ℝ)
    (E : ℝ → Plane ≃ₜ Plane) (P : Plane → ℝ → ℝ) (D : (Plane × ℝ) ≃ₜ (Plane × ℝ))
    (S : Plane → ℝ) (e : Plane ≃ₜ Plane) : Prop where
  chart : coupledChart T J φ U w d ν h A κ C a1 χ E P D
  step : GraphStep E P (C*h*ν) (1-κ*h) ℓ S e
  gap : κ*h/2 ≤ 1-((1-κ*h)+ℓ*(C*h*ν))
  invariant : invariantStripGraph E P A S
  unique : ∀ S', invariantStripGraph E P A S' → S' = S
  slope : graphSlope ℓ S
  defect : ∀ z, |P z (Q z)-Q (E (Q z) z)| ≤ M*h*(h+ν)
  comparison : ∀ z, |S z-Q z| ≤ (2*M/κ)*(h+ν)
  location : ∀ z ∈ normalBase U w, |S z-collarGamma J φ z| ≤ (2*M/κ)*(h+ν)
  endpoint : ∀ z ∈ normalBase U w, collarEndpoint T J φ U w ν h S e z
  faces : ∀ z ∈ collar U.δ w ×ˢ Icc U.Llo U.Lhi,
    e z ∈ normalBase U w ∧ e.symm z ∈ normalBase U w ∧ (e.symm z).2 = z.2 ∧
    ∀ b, branch (inverseTable (oriented T w)) (vector J ν (ν*z.2)) U.stageRegion
      (-w.sign) h (collarGraphPoint φ ν S z) b ↔ b = collarGraphPoint φ ν S (e.symm z)

/-- The location construction, retaining the very same field box, raw step
and closing-gap bounds for consumers of the selected graph. -/
theorem uniform_actual_collar_location_with_bounds (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀, ∃ M > (0:ℝ),
      ∃ F₀ > (0:ℝ),
      ∃ A : ℝ, ∃ ap : max 1 A₀ < A, ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ,
      ∃ d > (0:ℝ), ∃ χ : Wing → Plane → ℝ, ∃ K > (0:ℝ),
      U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ w, ChartCutoff U w (χ w) K) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      (∀ J ∈ G, ∀ w x, nearCollar U.δ w x → reducedNormalSlope J (φ J) w x ≤ -5*κ ∧
        DifferentiableAt ℝ (physicalRates J) (criticalPoint (φ J) x)) ∧
      U.δ ≤ 1/8 ∧ (∃ R₀ H₀ K₀ η B W, R ≤ R₀ ∧ H ≤ H₀ ∧
        CollarChartBounds Ω G F U φ R₀ H₀ A d K₀ η B W) ∧
      ∀ J ∈ G, ∀ w, ∃ Q : Plane → ℝ, (∀ z, cutoffCriticalRate J (φ J) w κ (χ w) z (Q z) = 0) ∧
        graphSlope ℓ Q ∧ (∀ z, |Q z| ≤ A) ∧ (∀ z ∈ normalBase U w, Q z = collarGamma J (φ J) z) ∧
        ∀ (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H, ∃ E P D S e,
          locatedCollarGraph (F.atParam θ) J (φ J) U w d (r^2) h A κ C ℓ M
              ((le_max_left 1 A₀).trans ap.le) (χ w) Q E P D S e ∧
            ClosingGap (C*h*r^2) (C*h) (1-κ*h) ℓ (κ*h) ∧
            consistentCollarStep (F.atParam θ) J (φ J) U w d (r^2) h A F₀ := by
  obtain ⟨R,rp,H,hp,κ,kp,C,cp,F₀,fp,A,ap,U,φ,d,dp,χ,K,Kp,valid,region,crit,
    cut,side,win,dom,d8,⟨H₀,K₀,η,B,W,hH,geo⟩,family⟩ := uniform_consistent_charts hΩ hn F CW A₀
  let ℓ := max 1 ℓ₀+2*C/κ
  have lbig : max 1 ℓ₀ < ℓ := lt_add_of_pos_right _ (by positivity)
  have lp : 0 ≤ ℓ := zero_le_one.trans ((le_max_left ..).trans lbig.le)
  have slack : 2*C ≤ κ*ℓ := by
    dsimp [ℓ]
    rw [mul_add,show κ*(2*C/κ) = 2*C by field_simp]
    linarith only [mul_nonneg kp.le (zero_le_one.trans (le_max_left 1 ℓ₀))]
  let M := (1+ℓ)*F₀
  have mp : 0 < M := by dsimp [M]; positivity
  have margin (w : Wing) : ∃ t > (0:ℝ), thickening t (collar U.δ w ×ˢ Icc U.Llo U.Lhi) ⊆ normalBase U w := by
    have compact : IsCompact (collar U.δ w) := by cases w <;> exact isCompact_Icc
    exact (compact.prod isCompact_Icc).exists_thickening_subset_open (cut w).open_base (cut w).collar_base
  choose t tp near using margin
  let t₀ := min (t .attracting) (t .repelling)
  have tpos : 0 < t₀ := lt_min (tp _) (tp _)
  have tbound (w : Wing) : t₀ ≤ t w := by cases w <;> first | exact min_le_left .. | exact min_le_right ..
  let R' := min R (min 1 (κ/(28*C*(1+ℓ))))
  let H' := min H (min (1/(2*κ)) (t₀/(2*F₀)))
  have rp' : 0 < R' := lt_min rp (lt_min zero_lt_one (by positivity))
  have hp' : 0 < H' := lt_min hp (lt_min (by positivity) (by positivity))
  have radius {r : ℝ} (hr : r ∈ Ioc 0 R') : r ∈ Ioc 0 R := ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  refine ⟨R',rp',H',hp',κ,kp,C,cp,ℓ,lbig,M,mp,F₀,fp,A,ap,U,φ,d,dp,χ,K,Kp,valid,region,crit,
    cut,fun J hj r hr => win J hj r (radius hr),fun r hr => dom r (radius hr),side,d8,
    ⟨R,H₀,K₀,η,B,W,min_le_left ..,(min_le_left ..).trans hH,geo⟩,?_⟩
  intro J hJ w
  let i : Fin F.pieces := ⟨0,F.inhabitedPieces⟩
  let θ₀ : F.Param := ⟨i,Classical.choice (F.nonempty i)⟩
  obtain ⟨Q,root,stripQ,slopeQ,plateau⟩ := cutoff_reference rp hp kp fp.le (cut w) (side J hJ w)
    (fun r hr h hh => family J hJ θ₀ r hr h hh w)
  have slope : graphSlope ℓ Q := fun z y => (slopeQ z y).trans (mul_le_mul_of_nonneg_right
    ((div_le_iff₀ kp).2 (by linarith only [slack,cp.le] : C ≤ ℓ*κ)) (norm_nonneg _))
  refine ⟨Q,root,slope,stripQ,plateau,?_⟩
  intro θ r hr h hh
  obtain ⟨raw,E,P,D,c⟩ := family J hJ θ r (radius hr) h ⟨hh.1,hh.2.trans (min_le_left ..)⟩ w
  let ν := r^2
  have vp : 0 < ν := sq_pos_of_pos hr.1
  have rc := hr.2.trans (min_le_right .. : R' ≤ min 1 (κ/(28*C*(1+ℓ))))
  have r1 := rc.trans (min_le_left ..)
  have vr : ν ≤ r := by dsimp [ν]; nlinarith only [mul_le_mul_of_nonneg_left r1 hr.1.le]
  have cap := hh.2.trans (min_le_right .. : H' ≤ min (1/(2*κ)) (t₀/(2*F₀)))
  have gcap : κ*h ≤ 1/2 := by
    have b := (le_div_iff₀ (by positivity : 0 < 2*κ)).mp (cap.trans (min_le_left ..))
    linarith only [b]
  have small := (le_div_iff₀ (by positivity : 0 < 28*C*(1+ℓ))).mp (vr.trans (rc.trans (min_le_right ..)))
  have scale : C*h*ν*(1+ℓ) ≤ κ*h/28 := by linarith only [mul_le_mul_of_nonneg_right small hh.1.le]
  have k0 : 0 ≤ C*h*ν := mul_nonneg (mul_nonneg cp.le hh.1.le) vp.le
  have m0 : 0 ≤ 1-κ*h := by linarith only [gcap]
  have rates := closing_gap k0 lp (mul_nonneg kp.le hh.1.le) gcap scale
    (show C*h ≤ κ*h*ℓ/2 by linarith only [mul_le_mul_of_nonneg_right slack hh.1.le])
  have gap : (κ/2)*h ≤ 1-((1-κ*h)+ℓ*(C*h*ν)) := by
    linarith only [rates.normal,mul_nonneg kp.le hh.1.le]
  have steps (S : Plane → ℝ) := c.graphBlocks.regraph k0 m0 lp
    (by linarith only [rates.small] : C*h*ν*(1+ℓ) < 1) rates.cone (S := S)
  have a1 := (le_max_left 1 A₀).trans ap.le
  have Ap : 0 ≤ A := zero_le_one.trans a1
  obtain ⟨S,slopeS,_,fixed,unique⟩ := invariant_of_graph_steps Ap lp hh.1.le
    (add_nonneg m0 (mul_nonneg lp k0)) (by linarith only [rates.normal,mul_pos kp hh.1])
    (fun z => (c.fixed.normal.2.2.2 z).2.2.2) steps
  obtain ⟨e,step⟩ := steps S slopeS
  have inv (z) : S (e z) = P z (S z) := by rw [step.inverse.forward,fixed.2.1]
  have defect (z : Plane) : |P z (Q z)-Q (E (Q z) z)| ≤ M*h*(h+ν) := by
    obtain ⟨base,normal⟩ := c.critical_consistency (cut w) raw fp.le hh.1.le vp.le z (Q z) (stripQ z)
    rw [root z,mul_zero,sub_zero] at normal
    have move := slope (E (Q z) z) z
    rw [abs_sub_comm] at move
    have slide := move.trans (mul_le_mul_of_nonneg_left base lp)
    apply (abs_sub_le _ (Q z) _).trans
    apply (add_le_add normal slide).trans
    dsimp only [M]
    linarith only [mul_nonneg (mul_nonneg lp fp.le) (sq_nonneg h)]
  have bound : ∃ b ≥ (0:ℝ), ∀ z, |S z-Q z| ≤ b :=
    ⟨A+A,add_nonneg Ap Ap,fun z => (abs_sub ..).trans (add_le_add (fixed.1 z) (stripQ z))⟩
  -- The direct defect has scale h(h+ν). Use the parent's comparison with
  -- error parameter h+ν, the same reference on both sides, and C₀ = 0.
  have compare := collar_location_decomposition (Γ := Q) (C₀ := 0) c.graphBlocks step inv slope
    (fun z => by simp) defect k0 m0 lp le_rfl mp.le hh.1 (add_nonneg hh.1.le vp.le)
    (half_pos kp) gap bound
  have location (z : Plane) : |S z-Q z| ≤ (2*M/κ)*(h+ν) := by
    simpa only [zero_mul,zero_add,show M/(κ/2) = 2*M/κ by ring] using (compare z).1
  have endpoint := physical_endpoint c (cut w) raw fixed step vp
  have inside (z : Plane) : ‖e z-z‖ < t w := by
    have b := (c.critical_consistency (cut w) raw fp.le hh.1.le vp.le z (S z) (fixed.1 z)).1
    change ‖E (S z) z-z‖ ≤ F₀*h*ν at b
    have drift := b.trans (mul_le_of_le_one_right (mul_nonneg fp.le hh.1.le) (vr.trans r1))
    have short := (le_div_iff₀ (by positivity : 0 < 2*F₀)).mp (cap.trans (min_le_right ..))
    rw [step.inverse.forward]
    change ‖E (S z) z-z‖ < _
    linarith only [drift,short,tpos,tbound w]
  refine ⟨E,P,D,S,e,⟨c,step,by linarith only [gap],fixed,unique,slopeS,defect,location,
    fun z hz => (plateau z hz) ▸ location z,endpoint,?_⟩,rates,raw⟩
  intro z hz
  have both (y : Plane) (dist : ‖y-z‖ < t w) := near w
    (mem_thickening_iff.mpr ⟨z,hz,by rwa [dist_eq_norm]⟩ : y ∈ thickening (t w) _)
  have pre := inside (e.symm z)
  rw [e.apply_symm_apply,norm_sub_rev] at pre
  have pbase := both _ pre
  obtain ⟨det,_,back⟩ := endpoint _ pbase
  rw [e.apply_symm_apply] at det back
  exact ⟨both _ (inside z),pbase,det.symm,by simpa only [← det] using back⟩

/-- The full numerical location estimate on independent positive radius and
step intervals, including their upper faces and the closed detuning window.
Q is fixed before the tableau and both small parameters. -/
theorem uniform_actual_collar_location (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀, ∃ M > (0:ℝ),
      ∃ A : ℝ, ∃ ap : max 1 A₀ < A, ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ,
      ∃ d > (0:ℝ), ∃ χ : Wing → Plane → ℝ, ∃ K > (0:ℝ),
      U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ w, ChartCutoff U w (χ w) K) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ w, ∃ Q : Plane → ℝ, (∀ z, cutoffCriticalRate J (φ J) w κ (χ w) z (Q z) = 0) ∧
        graphSlope ℓ Q ∧ (∀ z, |Q z| ≤ A) ∧ (∀ z ∈ normalBase U w, Q z = collarGamma J (φ J) z) ∧
        ∀ (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H, ∃ E P D S e,
          locatedCollarGraph (F.atParam θ) J (φ J) U w d (r^2) h A κ C ℓ M
            ((le_max_left 1 A₀).trans ap.le) (χ w) Q E P D S e := by
  obtain ⟨R,rp,H,hp,κ,kp,C,cp,ℓ,lp,M,mp,_,_,A,ap,U,φ,d,dp,χ,K,Kp,valid,region,crit,
    cut,win,dom,_,_,_,family⟩ := uniform_actual_collar_location_with_bounds hΩ hn F CW A₀ ℓ₀
  refine ⟨R,rp,H,hp,κ,kp,C,cp,ℓ,lp,M,mp,A,ap,U,φ,d,dp,χ,K,Kp,valid,region,crit,cut,win,dom,?_⟩
  intro J hJ w
  obtain ⟨Q,root,slope,strip,plateau,graph⟩ := family J hJ w
  refine ⟨Q,root,slope,strip,plateau,?_⟩
  intro θ r hr h hh
  obtain ⟨E,P,D,S,e,g,_,_⟩ := graph θ r hr h hh
  exact ⟨E,P,D,S,e,g⟩

end
end RKPilot.SmallStep.CompactFold
