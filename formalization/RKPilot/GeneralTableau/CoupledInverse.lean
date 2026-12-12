module
public import RKPilot.GeneralTableau.CoupledFiber

/-! Global smooth inversion of the actual coupled divided RK collar completion. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Filter Metric Physical
open scoped Topology ContDiff
noncomputable section
variable {ρ Ω : Radii} {G : Set (Data ρ)} {n : ℕ}

private theorem increment_bound {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ} {k b d : ℝ}
    (kp : 0 ≤ k) (bp : 0 ≤ b) (dp : 0 ≤ d) (top : 2*k ≤ 1/2) (bottom : b+d ≤ 1/2)
    (L11 : ∀ v z x, ‖(E v z-z)-(E v x-x)‖ ≤ k*‖z-x‖)
    (L12 : ∀ z v u, ‖E v z-E u z‖ ≤ k*|v-u|)
    (L21 : ∀ v z x, |P z v-P x v| ≤ b*‖z-x‖)
    (normal : ∀ z v u, |(P z v-v)-(P z u-u)| ≤ d*|v-u|) :
    let F := fun s : Plane × ℝ => (E s.2 s.1,P s.1 s.2)
    ∀ s t, ‖(F s-s)-(F t-t)‖ ≤ (1/2:ℝ)*‖s-t‖ := by
  dsimp only
  rintro ⟨z,v⟩ ⟨x,u⟩
  let N := ‖((z,v) : Plane × ℝ)-(x,u)‖
  have zn : ‖z-x‖ ≤ N := norm_fst_le (((z,v) : Plane × ℝ)-(x,u))
  have vn : |v-u| ≤ N := norm_snd_le (((z,v) : Plane × ℝ)-(x,u))
  apply norm_prod_le_iff.mpr
  constructor
  · have a := (L11 v z x).trans (mul_le_mul_of_nonneg_left zn kp)
    have c := (L12 x v u).trans (mul_le_mul_of_nonneg_left vn kp)
    have tri := norm_sub_le_norm_sub_add_norm_sub (E v z-z) (E v x-x) (E u x-x)
    rw [sub_sub_sub_cancel_right] at tri
    change ‖(E v z-z)-(E u x-x)‖ ≤ (1/2:ℝ)*N
    linarith only [tri,a,c,mul_le_mul_of_nonneg_right top (norm_nonneg (((z,v) : Plane × ℝ)-(x,u)))]
  · have a := (L21 v z x).trans (mul_le_mul_of_nonneg_left zn bp)
    have c := (normal x v u).trans (mul_le_mul_of_nonneg_left vn dp)
    have tri := norm_sub_le_norm_sub_add_norm_sub (P z v-v) (P x v-v) (P x u-u)
    simp only [sub_sub_sub_cancel_right,Real.norm_eq_abs] at tri
    change |(P z v-v)-(P x u-u)| ≤ (1/2:ℝ)*N
    linarith only [tri,a,c,mul_le_mul_of_nonneg_right bottom (norm_nonneg (((z,v) : Plane × ℝ)-(x,u)))]

/-- Bijectivity comes from the scalar solve. The original joint derivative
has a Neumann inverse at every source, hence the bijection has smooth inverse. -/
private theorem smooth_coupled_inverse {F : Plane × ℝ → Plane × ℝ}
    (reg : ContDiff ℝ ∞ F) (bij : Function.Bijective F)
    (small : ∀ s t, ‖(F s-s)-(F t-t)‖ ≤ (1/2:ℝ)*‖s-t‖) :
    ∃ D : (Plane × ℝ) ≃ₜ (Plane × ℝ), (∀ s, D s = F s) ∧ ContDiff ℝ ∞ (D.symm : _ → _) := by
  let inc := fun s => F s-s
  have regInc : ContDiff ℝ ∞ inc := reg.sub contDiff_id
  have jac (s) : ∃ L : (Plane × ℝ) ≃L[ℝ] (Plane × ℝ), HasFDerivAt F (L : _ →L[ℝ] _) s := by
    have bd := norm_fderiv_le_of_lip' ℝ (by norm_num : 0 ≤ (1/2:ℝ)) (f := inc)
      (Filter.Eventually.of_forall (fun t => small t s))
    obtain ⟨L,hL,_⟩ := A06.inverse_of_half (-fderiv ℝ inc s) (by simpa using bd)
    refine ⟨L,?_⟩
    rw [hL,sub_neg_eq_add]
    exact ((hasFDerivAt_id s).add (regInc.differentiable (by decide) s).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by change F t = t+(F t-t); abel)
  choose L hL using jac
  have op := isOpenMap_of_hasStrictFDerivAt_equiv fun s => reg.contDiffAt.hasStrictFDerivAt (hL s) (by decide)
  let D := (Equiv.ofBijective F bij).toHomeomorphOfContinuousOpen reg.continuous op
  exact ⟨D,fun _ => rfl,D.contDiff_symm hL reg⟩

/-- Both coordinates, their physical cutoff, the joint inverse, and the
quantitative scalar inverse on each target base. -/
structure coupledChart (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform)
    (w : Wing) (d ν h A κ C : ℝ) (a1 : 1 ≤ A) (χ : Plane → ℝ)
    (E : ℝ → Plane ≃ₜ Plane) (P : Plane → ℝ → ℝ) (D : (Plane × ℝ) ≃ₜ (Plane × ℝ)) : Prop where
  fixed : fixedHeightChart T J φ U w d ν h A κ C χ (normalTaper A a1) E P
  normal_formula : ∀ z, normalCutoffFiber A (1-κ*h) (χ z) a1
    (fun t => dividedHeight φ ν (chartOutput (oriented T w) J φ d ν (w.sign*h) t z)) (P z)
  forward : ∀ z v, D (z,v) = (E v z,P z v)
  smooth : ContDiff ℝ ∞ (D : _ → _)
  inverse_smooth : ContDiff ℝ ∞ (D.symm : _ → _)
  base_height : ∀ z v u, ‖E v z-E u z‖ ≤ C*h*ν*|v-u|
  reduced : reducedFiber E P A (1-κ*h) (C*h*ν) (C*h) (3*h)

private theorem couple_chart {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
    {w : Wing} {d ν h A κ C : ℝ} {χ : Plane → ℝ}
    {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ} (a1 : 1 ≤ A)
    (hp : 0 ≤ h) (kp : 0 ≤ κ) (cp : 0 ≤ C) (νb : ν ∈ Icc 0 1)
    (budget : (C+3)*h ≤ 1/8)
    (base : fixedHeightChart T J φ U w d ν h A κ C χ (normalTaper A a1) E P)
    (formula : ∀ z, normalCutoffFiber A (1-κ*h) (χ z) a1
      (fun t => dividedHeight φ ν (chartOutput (oriented T w) J φ d ν (w.sign*h) t z)) (P z))
    (regE : ContDiff ℝ ∞ (fun s : Plane × ℝ => E s.2 s.1))
    (regP : ContDiff ℝ ∞ (fun s : Plane × ℝ => P s.1 s.2))
    (height : ∀ z v u, ‖E v z-E u z‖ ≤ C*h*ν*|v-u|) :
    ∃ D, coupledChart T J φ U w d ν h A κ C a1 χ E P D := by
  have chp := mul_nonneg cp hp
  have ch : C*h ≤ 1/8 := by linarith only [budget,hp]
  have h3 : 3*h ≤ 1/8 := by linarith only [budget,chp]
  have kh := (mul_le_of_le_one_right chp νb.2).trans ch
  have k0 := mul_nonneg chp νb.1
  have margin : 1/2 ≤ 1-3*h-2*(C*h)*(C*h*ν) := by
    linarith only [h3,mul_le_mul ch kh k0 (by norm_num)]
  have mpos : 0 < 1-κ*h := by
    have range := (base.normal.2.2.2 (0:Plane)).2.1 0
    linarith only [h3,range.1,range.2]
  have inc (z : Plane) := normal_increment_secant ((base.normal.2.2.2 z).1.differentiable (by decide))
    (base.normal.2.2.2 z).2.1 hp kp
  have reduced := invert_reduced_normal k0 (by linarith only [kh]) chp margin a1 mpos
    base.inverse_bound height base.normal_secant inc regP.continuous (by
      intro t ht
      have zero := (normalTaper A a1).zero_of_le_dist (by simpa [normalTaper,Real.dist_eq] using ht)
      refine ⟨fun z => by rw [base.cutoff]; simp [zero],fun z => ?_⟩
      have slope := (formula z).2.2 t
      rw [zero,zero_mul,add_zero] at slope
      rw [← slope]; exact ((base.normal.2.2.2 z).1.differentiable (by decide) t).hasDerivAt)
  have small := increment_bound k0 chp (by positivity : 0 ≤ 3*h)
    (by linarith only [kh]) (by linarith only [budget]) base.base_secant height base.normal_secant inc
  obtain ⟨D,eq,invReg⟩ := smooth_coupled_inverse (regE.prodMk regP) reduced.bijective small
  have fw : (D : _ → _) = fun s : Plane × ℝ => (E s.2 s.1,P s.1 s.2) := funext eq
  exact ⟨D,base,formula,fun z v => eq (z,v),fw ▸ regE.prodMk regP,invReg,height,reduced⟩

/-- The full coupled collar diffeomorphism for the frozen class. Only the
common upper step face is reduced for inversion; radius and step vary independently. -/
theorem uniform_coupled_inverse (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (F : Family) (CW A₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ κ > (0:ℝ), ∃ C₀ > (0:ℝ), ∃ C > (0:ℝ),
      ∃ A : ℝ, ∃ ap : max 1 A₀ < A, ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ),
      ∃ χ : Wing → Plane → ℝ, ∃ K > (0:ℝ),
      U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ w, ChartCutoff U w (χ w) K) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Icc 0 H, ∀ w,
        (C+3)*h ≤ 1/8 ∧ C*h*r^2 ≤ 1/8 ∧
        (∀ z ∈ chartRectangle U, ∀ v, |v| ≤ A+1 →
          baseCell (F.atParam θ) J (φ J) d (r^2) h v C₀ w z ∧
          jointCell (oriented (F.atParam θ) w) J (φ J) d (r^2) (w.sign*h) z v (C₀*h*r^2)) ∧
        ∃ E P D, coupledChart (F.atParam θ) J (φ J) U w d (r^2) h A κ C
          ((le_max_left 1 A₀).trans ap.le) (χ w) E P D := by
  obtain ⟨R,rp,H,hp,κ,kp,Cn,_,A,ap,U,φ,valid,h4,ke,d8,ka,crit,_,win,dom,
    ⟨d,K,η,B,W,geo⟩,normal⟩ := uniform_normal_contraction_with_bounds hΩ hn F CW A₀
  have a1 := (le_max_left 1 A₀).trans ap.le
  obtain ⟨C₀,cp,cells⟩ := uniform_joint_base_cells hΩ hn geo valid d8 a1
  obtain ⟨Kχ,χp,χ,cut⟩ := uniform_chart_cutoff valid
  obtain ⟨Z,z1,zb⟩ := normal_taper_bound a1
  let C := 1+C₀*(Kχ+1)+(1+Z*(A+1))*((C₀+κ*(A+1))*Kχ+C₀)+(Z+1)*C₀
  have hb₁ : 0 ≤ C₀*(Kχ+1) := by positivity
  have hb₂ : 0 ≤ (1+Z*(A+1))*((C₀+κ*(A+1))*Kχ+C₀) := by positivity
  have hb₃ : 0 ≤ (Z+1)*C₀ := by positivity
  have Cp : 0 < C := by dsimp [C]; linarith only [hb₁,hb₂,hb₃]
  let H' := min H (1/(8*(C+3)))
  have hp' : 0 < H' := lt_min hp (by positivity)
  refine ⟨R,rp,H',hp',κ,kp,C₀,cp,C,Cp,A,ap,U,φ,d,geo.field.radius_pos,χ,Kχ,χp,
    valid,geo.region,crit,cut,win,dom,?_⟩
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
  exact ⟨budget,kh,onBox,E,P,D,chart⟩

end
end RKPilot.SmallStep.CompactFold
