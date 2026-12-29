module
public import RKPilot.GeneralTableau.CollarDetuningTransport
public import RKPilot.GeneralTableau.ActualTangent
import all RKPilot.GeneralTableau.OverlapOrbit

/-! Localize the fixed-target Hessian equation inside the physical collar.
A detuning chord on the common closed interval then recovers the first jet. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CollarDetuning
open Set Filter Physical OverlapOrbit CoupledTransport.SelectedWing
open scoped Topology ContDiff
noncomputable section

private def weight (δ u : ℝ) := max (δ/4-|u-3*δ/4|) 0

private theorem weight_move (δ u v : ℝ) : weight δ v ≤ weight δ u + |v-u| := by
  have chord := abs_sub_le u v (3*δ/4)
  rw [abs_sub_comm u v] at chord
  unfold weight
  exact max_le (by linarith only [chord,le_max_left (δ/4-|u-3*δ/4|) 0])
    (add_nonneg (le_max_right ..) (abs_nonneg _))

private theorem weight_band {δ u : ℝ} (on : 0 < weight δ u) : u ∈ Ioo (δ/2) δ := by
  have b : |u-3*δ/4| < δ/4 := by
    rcases lt_max_iff.mp on with ht | ht
    · linarith
    · exact (lt_irrefl _ ht).elim
  obtain ⟨l,t⟩ := abs_lt.mp b
  constructor <;> linarith

private theorem weight_inner {δ u : ℝ} (hu : u ∈ Icc (5*δ/8) (7*δ/8)) :
    δ/8 ≤ weight δ u := by
  have b : |u-3*δ/4| ≤ δ/8 := abs_le.mpr ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
  exact (by linarith : δ/8 ≤ δ/4-|u-3*δ/4|).trans (le_max_left ..)

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
  {d ν h A κ C ℓ M B B₂ : ℝ} {a1 : 1 ≤ A} {χ Q : Plane → ℝ}
  {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ} {D : (Plane × ℝ) ≃ₜ (Plane × ℝ)}
  {S : Plane → ℝ} {e : Plane ≃ₜ Plane}

private theorem displacement
    (c : actualNumericalCollar T J φ U w d ν h A κ C ℓ M B B₂ a1 χ Q E P D S e)
    {K : ℝ} (cut : ChartCutoff U w χ K) (δp : 0 < U.δ) (loss : 0 ≤ C*h*ν*(1+ℓ)) (z : Plane) :
    ‖e z-z‖ ≤ C*h*ν*(1+ℓ)*(5*U.δ/2) := by
  have off {p : Plane} (eq : χ p = 0) : e p = p := by
    rw [c.location.step.inverse.forward,baseOnGraph,c.location.chart.fixed.cutoff,eq]
    simp
  let anchor : Plane := (0,z.2)
  have fix : e anchor = anchor := by
    apply off
    by_contra nz
    have side := (cut.support anchor nz).1.2
    change w.sign*0 ≤ -7*U.δ/16 at side
    linarith
  by_cases nz : χ z = 0
  · rw [off nz,sub_self,norm_zero]
    exact mul_nonneg loss (by positivity)
  have inc := c.location.step.inverse.increment z anchor
  rw [fix,sub_self,sub_zero] at inc
  have dist : ‖z-anchor‖ ≤ 5*U.δ/2 := norm_prod_le_iff.mpr
    ⟨by simpa [anchor] using (cut.support z nz).1.1, by simp [anchor]; positivity⟩
  exact inc.trans (mul_le_mul_of_nonneg_left dist loss)

/-- Bound for the fixed-x second derivative on the middle of the overlap. -/
def curvatureCost (κ C ℓ B₂ C₂ : ℝ) := (4*forcingCost C₂ ℓ B₂ C + 40*B₂*C*(1+ℓ))/κ

/-- Only the step on the open physical band needs the sharp transverse
second variation. The completed dynamics provide a predecessor at each
target of the same detuning and the coarse uniform Hessian elsewhere. -/
theorem interior_curvature
    (c : actualNumericalCollar T J φ U w d ν h A κ C ℓ M B B₂ a1 χ Q E P D S e)
    {K C₂ L : ℝ} (cut : ChartCutoff U w χ K) (δp : 0 < U.δ)
    (νb : ν ∈ Icc 0 1) (hp : 0 < h) (κp : 0 < κ) (cp : 0 ≤ C) (c₂p : 0 ≤ C₂)
    (normal : κ*h ≤ 1) (small : C*h*ν*(1+ℓ) ≤ 1)
    (jet : ∀ u ∈ Ioo (U.δ/2) U.δ, let z := base w L u
      transverseSecondJet (fun s : Plane × ℝ => (E s.2 s.1).1) (fun s => P s.1 s.2) (z,S z) ν h C₂)
    {u : ℝ} (hu : u ∈ Icc (5*U.δ/8) (7*U.δ/8)) :
    |secondVariation S (base w L u) detuning detuning| ≤ curvatureCost κ C ℓ B₂ C₂*ν := by
  let δ := U.δ
  let f := inward w e L
  let g := fun v => |secondVariation S (base w L v) detuning detuning|
  let W := fun v => weight δ v * g v
  let m := 1-κ*h/2
  let F := forcingCost C₂ ℓ B₂ C
  let K₀ := δ/4*F+B₂*C*(1+ℓ)*(5*δ/2)
  have lp := (norm_nonneg _).trans (c.first 0)
  have Bp := (norm_nonneg _).trans (c.second 0)
  have loss : 0 ≤ C*h*ν*(1+ℓ) := by have := νb.1; positivity
  have fp : 0 ≤ F := by dsimp [F,forcingCost]; positivity
  have mp : 0 ≤ m := by dsimp [m]; linarith
  have unit : ‖detuning‖ = 1 := by norm_num [detuning,Prod.norm_def]
  have coarse (v) : g v ≤ B₂ := by simpa [g,unit] using SecondVariation.norm_bound (c.second (base w L v)) detuning detuning
  have same (z : Plane) : (e z).2 = z.2 := by rw [c.location.step.inverse.forward,baseOnGraph,c.location.chart.fixed.cutoff]
  have fw (v) : e (base w L v) = base w L (f v) := (rebase (same (base w L v))).symm
  have onto : Function.Surjective f := by
    intro v
    let z := e.symm (base w L v)
    have ez : e z = base w L v := e.apply_symm_apply _
    have zL : z.2 = L := (same z).symm.trans (congrArg Prod.snd ez)
    exact ⟨radius w z,by dsimp [f,inward]; rw [rebase zL,ez,radius_base]⟩
  have wp (v) : 0 ≤ weight δ v := le_max_right ..
  have top (v) : weight δ v ≤ δ/4 := max_le (sub_le_self _ (abs_nonneg _)) (by dsimp [δ]; positivity)
  have step (v) : W (f v) ≤ m*W v+K₀*h*ν := by
    let z := base w L v
    have travel := displacement c cut δp loss z
    have rad : |f v-v| ≤ C*h*ν*(1+ℓ)*(5*δ/2) := by
      rw [show f v-v = outward w*((e z).1-z.1) by
        change radius w (e z)-v = _
        calc
          radius w (e z)-v = radius w (e z)-radius w z := by rw [show radius w z = v from radius_base ..]
          _ = _ := (mul_sub ..).symm]
      rw [abs_mul,sign_abs,one_mul]
      exact (norm_fst_le (e z-z)).trans travel
    have weighted : weight δ v*g (f v) ≤ m*W v+(δ/4*F)*h*ν := by
      by_cases pos : 0 < weight δ v
      · have atZ := fixed_target_second c (jet v (weight_band pos)) νb hp cp c₂p normal small
        rw [fw] at atZ
        change g (f v) ≤ m*g v+F*h*ν at atZ
        have b := mul_le_mul_of_nonneg_left atZ pos.le
        have relax := mul_le_mul_of_nonneg_right (top v) (mul_nonneg (mul_nonneg fp hp.le) νb.1)
        dsimp only [W]
        nlinarith only [b,relax]
      · have zero := le_antisymm (le_of_not_gt pos) (wp v)
        simp only [W,zero,zero_mul,mul_zero,zero_add]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by dsimp [δ]; positivity) fp) hp.le) νb.1
    have wmove := (weight_move δ v (f v)).trans (add_le_add le_rfl rad)
    have pay := mul_le_mul_of_nonneg_right wmove (abs_nonneg _ : 0 ≤ g (f v))
    have price := mul_le_mul_of_nonneg_left (coarse (f v))
      (mul_nonneg loss (by dsimp [δ]; positivity) : 0 ≤ C*h*ν*(1+ℓ)*(5*δ/2))
    change weight δ (f v)*g (f v) ≤ _
    dsimp only [K₀]
    nlinarith only [weighted,pay,price]
  let sup := ⨆ v, W v
  have bounded : BddAbove (range W) := by
    refine ⟨δ/4*B₂,?_⟩
    rintro _ ⟨v,rfl⟩
    exact mul_le_mul (top v) (coarse v) (abs_nonneg _) (by dsimp [δ]; positivity)
  have point (v) : W v ≤ sup := le_ciSup bounded v
  have bound : sup ≤ m*sup+K₀*h*ν := by
    apply ciSup_le
    intro y
    obtain ⟨v,rfl⟩ := onto y
    exact (step v).trans (add_le_add (mul_le_mul_of_nonneg_left (point v) mp) le_rfl)
  have atPoint : δ/8*g u ≤ sup := (mul_le_mul_of_nonneg_right (weight_inner hu) (abs_nonneg _ : 0 ≤ g u)).trans (point u)
  change g u ≤ _
  apply le_of_mul_le_mul_left _ κp
  rw [curvatureCost,← mul_assoc,mul_div_cancel₀ _ κp.ne']
  apply le_of_mul_le_mul_left _ (mul_pos hp δp)
  dsimp only [m,K₀,δ,F] at bound
  dsimp only [δ] at atPoint
  nlinarith only [bound,mul_le_mul_of_nonneg_left atPoint (mul_nonneg κp.le hp.le)]

/-- The launch excess as a function of normalized detuning at one physical
abscissa. The physical graph height is φ(x) + ν S(x,L). -/
def launchExcess (J : Data ρ) (φ : ℝ → ℝ) (S : Plane → ℝ) (x L : ℝ) : ℝ :=
  S (x,L)-collarGamma J φ (x,L)

/-- Γ is affine in L on each fixed-x slice. Its second derivative drops
out identically, including at the closed detuning faces. -/
theorem fixed_x_derivatives (reg : ContDiff ℝ 2 S) (x L : ℝ) :
    ContDiff ℝ 2 (launchExcess J φ S x) ∧
    HasDerivAt (deriv (launchExcess J φ S x)) (secondVariation S (x,L) detuning detuning) L := by
  let p : Plane := (x,φ x)
  let a := (parts J 0 0 p).2/deriv φ x - deriv (fun ε => (parts J ε 0 p).1) 0
  let b := deriv (fun l => (parts J 0 l p).1) 0
  let c := deriv (fun y => (parts J 0 0 (x,y)).1) (φ x)
  let γ := fun l : ℝ => (a-l*b)/c
  have line (l : ℝ) : HasDerivAt (fun t => (x,t)) detuning l :=
    (hasDerivAt_const l x).prodMk (hasDerivAt_id l)
  have center (l) : HasDerivAt γ ((0-1*b)/c) l :=
    ((hasDerivAt_const l a).sub ((hasDerivAt_id l).mul_const b)).div_const c
  have form : launchExcess J φ S x = fun l => S (x,l)-γ l := rfl
  have first : deriv (launchExcess J φ S x) =
      fun l => fderiv ℝ S (x,l) detuning - (0-1*b)/c := by
    funext l
    rw [form]
    exact (((reg.differentiable (by decide) (x,l)).hasFDerivAt.comp_hasDerivAt l (line l)).sub (center l)).deriv
  refine ⟨?_,?_⟩
  · rw [form]
    exact (reg.comp (contDiff_const.prodMk contDiff_id)).sub (by dsimp [γ]; fun_prop)
  · rw [first,SecondVariation.apply_eq]
    exact ((ContinuousLinearMap.apply ℝ ℝ detuning).hasFDerivAt.comp_hasDerivAt L
      (((reg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (x,L)).hasFDerivAt.comp_hasDerivAt
        L (line L))).sub_const _

/-- Use the full detuning interval at a fixed abscissa. Its positive
length is fixed before h,r, even when the response window shrinks. -/
private theorem derivative_from_chord {f : ℝ → ℝ} {a b K₀ K₂ ν : ℝ}
    (width : a < b) (reg : ContDiff ℝ 2 f) (νp : 0 ≤ ν) (K₂p : 0 ≤ K₂)
    (value : ∀ t ∈ Icc a b, |f t| ≤ K₀*ν)
    (curv : ∀ t ∈ Icc a b, |deriv (deriv f) t| ≤ K₂*ν) {L : ℝ} (hL : L ∈ Icc a b) :
    |deriv f L| ≤ (2*K₀/(b-a)+K₂*(b-a))*ν := by
  have span := sub_pos.mpr width
  obtain ⟨t,ht,atT⟩ := exists_deriv_eq_slope f width reg.continuous.continuousOn
    ((reg.differentiable (by decide)).differentiableOn)
  have sec : |deriv f t| ≤ 2*K₀*ν/(b-a) := by
    rw [atT,abs_div,abs_of_pos span]
    apply div_le_div_of_nonneg_right _ span.le
    exact (abs_sub ..).trans ((add_le_add (value b ⟨width.le,le_rfl⟩)
      (value a ⟨le_rfl,width.le⟩)).trans_eq (by ring))
  have reg' := (reg.deriv' : ContDiff ℝ 1 (deriv f)).differentiable one_ne_zero
  have change := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := deriv f)
    (fun u _ => reg' u) curv (show t ∈ Icc a b from ⟨ht.1.le,ht.2.le⟩) hL
  have dist : |L-t| ≤ b-a := abs_le.mpr ⟨by linarith only [hL.1,ht.2],by linarith only [hL.2,ht.1]⟩
  have near := change.trans (mul_le_mul_of_nonneg_left dist (mul_nonneg K₂p νp))
  exact (norm_le_norm_sub_add (deriv f L) (deriv f t)).trans ((add_le_add near sec).trans_eq (by ring))

/-- Size and the two ordinary partial derivatives of the normalized excess,
at fixed physical x and fixed step and radius. -/
def EntranceJet (J : Data ρ) (φ : ℝ → ℝ) (S : Plane → ℝ) (x L ν K : ℝ) : Prop :=
  let f := launchExcess J φ S x
  ContDiff ℝ 2 f ∧ |f L| ≤ K*ν ∧ |deriv f L| ≤ K*ν ∧ |deriv (deriv f) L| ≤ K*ν

theorem jet_from_curvature {K₀ K₂ : ℝ} (valid : U.valid) (reg : ContDiff ℝ 2 S) (x : ℝ)
    (νp : 0 ≤ ν) (K₂p : 0 ≤ K₂)
    (value : ∀ t ∈ Icc U.Llo U.Lhi, |launchExcess J φ S x t| ≤ K₀*ν)
    (curv : ∀ t ∈ Icc U.Llo U.Lhi, |secondVariation S (x,t) detuning detuning| ≤ K₂*ν)
    {L : ℝ} (hL : L ∈ Icc U.Llo U.Lhi) :
    EntranceJet J φ S x L ν (max K₀ (max K₂ (2*K₀/(U.Lhi-U.Llo)+K₂*(U.Lhi-U.Llo)))) := by
  have jet (t) := fixed_x_derivatives (J := J) (φ := φ) reg x t
  have s (t) (ht : t ∈ Icc U.Llo U.Lhi) : |deriv (deriv (launchExcess J φ S x)) t| ≤ K₂*ν := by
    rw [(jet t).2.deriv]
    exact curv t ht
  have first := derivative_from_chord valid.2.1 (jet L).1 νp K₂p value s hL
  refine ⟨(jet L).1,(value L hL).trans (mul_le_mul_of_nonneg_right (le_max_left ..) νp),?_,?_⟩
  · exact first.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) νp)
  · exact (s L hL).trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) νp)

end
end RKPilot.SmallStep.CompactFold.CollarDetuning
