module
public import RKPilot.GeneralTableau.PositionSecond
public import RKPilot.GeneralTableau.GraphSecondEquation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The full Hessian on the original invariant strip, including the base cutoff. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter Physical
open scoped Topology ContDiff
noncomputable section
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem second_norm_eq (f : E → Y) (s : E) :
    ‖iteratedFDeriv ℝ 2 f s‖ = ‖fderiv ℝ (fderiv ℝ f) s‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]

theorem SecondVariation.norm_bound {f : E → Y} {s : E} {k : ℝ}
    (h : ‖iteratedFDeriv ℝ 2 f s‖ ≤ k) (a b : E) :
    ‖secondVariation f s a b‖ ≤ k*‖a‖*‖b‖ := by
  rw [second_norm_eq] at h
  rw [apply_eq]
  exact ((fderiv ℝ (fderiv ℝ f) s) a).le_of_opNorm_le
    ((fderiv ℝ (fderiv ℝ f) s).le_of_opNorm_le h a) b

theorem SecondVariation.norm_of_unit {f : E → Y} {s : E} {k : ℝ} (kp : 0 ≤ k)
    (bd : ∀ a b : E, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖secondVariation f s a b‖ ≤ k) :
    ‖iteratedFDeriv ℝ 2 f s‖ ≤ k := by
  rw [second_norm_eq]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm kp
  intro a ha
  apply ContinuousLinearMap.opNorm_le_of_unit_norm kp
  intro b hb
  exact (SecondVariation.apply_eq f s a b) ▸ bd a b ha.le hb.le

private theorem complete_columns {f : Plane × ℝ → ℝ} {s : Plane × ℝ} {k l : ℝ}
    (reg : ContDiffAt ℝ 2 f s) (kp : 0 ≤ k) (lp : 0 ≤ l)
    (xx : |secondVariation f s positionAxis positionAxis| ≤ k)
    (other : ∀ a b : Plane × ℝ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → b.1.1 = 0 →
      |secondVariation f s a b| ≤ l) : ‖iteratedFDeriv ℝ 2 f s‖ ≤ k+2*l := by
  let B := fderiv ℝ (fderiv ℝ f) s
  let u := positionAxis
  let t := fun a : Plane × ℝ => (((0,a.1.2),a.2):Plane × ℝ)
  have dec (a : Plane × ℝ) : a = a.1.1 • u+t a := by ext <;> simp [u,positionAxis,t]
  have rest (a : Plane × ℝ) (ha : ‖a‖ ≤ 1) : ‖t a‖ ≤ 1 := norm_prod_le_iff.mpr
    ⟨norm_prod_le_iff.mpr ⟨by simp [t],(norm_snd_le a.1).trans ((norm_fst_le a).trans ha)⟩,(norm_snd_le a).trans ha⟩
  have sym := reg.isSymmSndFDerivAt (by simp)
  have un : ‖u‖ ≤ 1 := by norm_num [u,positionAxis,Prod.norm_def]
  apply SecondVariation.norm_of_unit (by positivity)
  intro a b ha hb
  have aa := (norm_fst_le a.1).trans ((norm_fst_le a).trans ha)
  have bb := (norm_fst_le b.1).trans ((norm_fst_le b).trans hb)
  simp only [SecondVariation.apply_eq] at other xx ⊢
  change |B a b| ≤ _
  have eq : B a b = b.1.1*(a.1.1*(B u u)+B u (t a))+B a (t b) := by
    calc
      _ = B a (b.1.1 • u+t b) := congrArg _ (dec b)
      _ = b.1.1*(B (a.1.1 • u+t a) u)+B a (t b) := by rw [← dec a,map_add,map_smul,smul_eq_mul]
      _ = _ := by rw [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,sym (t a) u]
  rw [eq]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  have ba : |a.1.1*(B u u)+B u (t a)| ≤ k+l := (abs_add_le (a.1.1*(B u u)) (B u (t a))).trans (add_le_add
    (by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) aa).trans xx)
    (other u (t a) un (rest a ha) rfl))
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) bb).trans ba)
    (other a (t b) ha (rest b hb) rfl)).trans_eq (by ring)

/-- The three bounds on an increment are taken before multiplication by χ. -/
def bufferedIncrement (U : Uniform) (A : ℝ) (f : Plane × ℝ → ℝ) (k : ℝ) : Prop :=
  ∀ z ∈ chartRectangle U, ∀ v, |v| ≤ A+1 → ContDiffAt ℝ 2 f (z,v) ∧
    |f (z,v)| ≤ k ∧ ‖fderiv ℝ (fun u => f (u,v)) z‖ ≤ k ∧ ‖iteratedFDeriv ℝ 2 f (z,v)‖ ≤ k

private theorem buffered_gradient {U : Uniform} {A k : ℝ} {f : Plane × ℝ → ℝ}
    (buf : bufferedIncrement U A f k) (kp : 0 ≤ k) {z : Plane} (hz : z ∈ chartRectangle U)
    {v : ℝ} (hv : |v| ≤ A) {a : Plane × ℝ} (ha : ‖a‖ ≤ 1) :
    |fderiv ℝ f (z,v) a| ≤ 4*k := by
  let g := fun t => f (z,t)
  let I := Icc v (v+1)
  have inside {t} (ht : t ∈ I) : |t| ≤ A+1 := abs_le.mpr
    ⟨by linarith [(abs_le.mp hv).1,ht.1],by linarith [(abs_le.mp hv).2,ht.2]⟩
  have gr (t) (ht : t ∈ I) : ContDiffAt ℝ 2 g t := (buf z hz t (inside ht)).1.comp t
    (contDiffAt_const.prodMk contDiffAt_id)
  have sv (t) (ht : t ∈ I) : |deriv (deriv g) t| ≤ k := by
    let i := fun u : ℝ => (z,u)
    let L := ContinuousLinearMap.inr ℝ Plane ℝ
    have affine : i = fun u => (z,0)+L u := by ext <;> simp [i,L]
    have d : fderiv ℝ i t = L := (hasFDerivAt_prodMk_right (𝕜 := ℝ) z t).fderiv
    have tr := SecondVariation.comp (g := i) (buf z hz t (inside ht)).1
      (contDiffAt_const.prodMk contDiffAt_id) 1 1
    rw [d,show secondVariation i t 1 1 = 0 from affine ▸ SecondVariation.affine L _ _ _ _,map_zero,zero_add] at tr
    have bd := SecondVariation.norm_bound (buf z hz t (inside ht)).2.2.2 (L 1) (L 1)
    have e : secondVariation g t 1 1 = deriv (deriv g) t := by
      unfold secondVariation
      simp [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,Fin.prod_univ_two,iteratedDeriv_succ]
    change secondVariation g t 1 1 = _ at tr
    rw [← e,tr]
    simpa [L,Prod.norm_def] using bd
  have lo : v ∈ I := ⟨le_rfl,by linarith⟩
  have hi : v+1 ∈ I := ⟨by linarith,le_rfl⟩
  obtain ⟨y,hy,sl⟩ := exists_deriv_eq_slope g (show v < v+1 by linarith)
    (fun t ht => (gr _ ht).continuousAt.continuousWithinAt)
    (fun t ht => ((gr _ ⟨ht.1.le,ht.2.le⟩).differentiableAt (by decide)).differentiableWithinAt)
  have yi : y ∈ I := ⟨hy.1.le,hy.2.le⟩
  have dy : |deriv g y| ≤ 2*k := by
    rw [sl,show v+1-v = 1 by ring,div_one]
    exact (abs_sub ..).trans (by linarith only [(buf z hz _ (inside hi)).2.1,(buf z hz _ (inside lo)).2.1])
  have mv := (convex_Icc v (v+1)).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (f := deriv g) (fun t ht => (((gr t ht).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1:ℝ)))).differentiableAt one_ne_zero)
    (fun t ht => sv t ht) yi lo
  have dv : |deriv g v| ≤ 3*k := by
    have yl : |v-y| ≤ 1 := by rw [abs_of_nonpos (by linarith only [hy.1])]; linarith only [hy.2]
    have tri := norm_le_norm_sub_add (deriv g v) (deriv g y)
    simp only [Real.norm_eq_abs] at mv tri
    linarith only [mv.trans (mul_le_of_le_one_right kp yl),tri,dy]
  have fd := ((buf z hz v (inside lo)).1.differentiableAt (by decide)).hasFDerivAt
  let D := fderiv ℝ f (z,v)
  have base := fd.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z v)
  have vert := fd.comp_hasDerivAt v ((hasDerivAt_const v z).prodMk (hasDerivAt_id v))
  have vb : D (0,1) = deriv g v := vert.deriv.symm
  have a' := (norm_snd_le a).trans ha
  have b' := (norm_fst_le a).trans ha
  have vcol : |D (0,a.2)| ≤ 3*k := by
    rw [show ((0,a.2):Plane × ℝ) = a.2 • ((0,1):Plane × ℝ) by simp,map_smul,smul_eq_mul,vb,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) a').trans dv
  have bcol := (fderiv ℝ (fun u => f (u,v)) z).le_of_opNorm_le (buf z hz v (inside lo)).2.2.1 a.1
  rw [show fderiv ℝ (fun u => f (u,v)) z = _ from base.fderiv] at bcol
  change |D a| ≤ _
  rw [show D a = D (a.1,0)+D (0,a.2) by rw [← map_add]; simp]
  change |D (a.1,0)| ≤ k*‖a.1‖ at bcol
  exact (abs_add_le ..).trans (by linarith only [bcol.trans (mul_le_of_le_one_right kp b'),vcol])

private theorem second_mul {f g : E → ℝ} {s : E} (fr : ContDiffAt ℝ 2 f s)
    (gr : ContDiffAt ℝ 2 g s) (a b : E) :
    secondVariation (fun x => f x*g x) s a b =
      f s*secondVariation g s a b + fderiv ℝ f s a*fderiv ℝ g s b +
      g s*secondVariation f s a b + fderiv ℝ g s a*fderiv ℝ f s b := by
  have df := (fr.differentiableAt (by decide)).hasFDerivAt
  have dg := (gr.differentiableAt (by decide)).hasFDerivAt
  have ddf := ((fr.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have ddg := ((gr.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have near : fderiv ℝ (fun x => f x*g x) =ᶠ[𝓝 s] fun x =>
      f x • fderiv ℝ g x+g x • fderiv ℝ f x := by
    filter_upwards [fr.eventually (by decide),gr.eventually (by decide)] with x fx gx
    exact fderiv_fun_mul (fx.differentiableAt (by decide)) (gx.differentiableAt (by decide))
  simp only [SecondVariation.apply_eq]
  rw [near.fderiv_eq,show fderiv ℝ (fun x => f x • fderiv ℝ g x+g x • fderiv ℝ f x) s = _
    from ((df.smul ddg).add (dg.smul ddf)).fderiv]
  simp [smul_eq_mul]
  ring

/-- This budget is taken for the two fixed base cutoffs before any RK member,
radius or step is selected. -/
theorem cutoff_second_budget {U : Uniform} {A K : ℝ} {χ : Wing → Plane → ℝ}
    (cut : ∀ w, ChartCutoff U w (χ w) K) :
    ∃ Z ≥ (1:ℝ), ∀ w z, z ∈ chartRectangle U → ∀ v, |v| ≤ A →
      let g := fun s : Plane × ℝ => χ w s.1
      ‖fderiv ℝ g (z,v)‖ ≤ Z ∧ ‖iteratedFDeriv ℝ 2 g (z,v)‖ ≤ Z := by
  let B := chartRectangle U ×ˢ Icc (-A) A
  have compact : IsCompact B := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have one (w : Wing) : ∃ k : ℝ, ∀ s ∈ B,
      ‖fderiv ℝ (fun t : Plane × ℝ => χ w t.1) s‖ ≤ k ∧ ‖iteratedFDeriv ℝ 2 (fun t : Plane × ℝ => χ w t.1) s‖ ≤ k := by
    have reg := (cut w).smooth.comp (contDiff_fst (F := ℝ))
    obtain ⟨k₁,b₁⟩ := compact.bddAbove_image (reg.continuous_fderiv (by decide)).norm.continuousOn
    obtain ⟨k₂,b₂⟩ := compact.bddAbove_image (reg.continuous_iteratedFDeriv (m := 2) (by simp)).norm.continuousOn
    exact ⟨max k₁ k₂,fun s hs => ⟨(b₁ (mem_image_of_mem _ hs)).trans (le_max_left ..),
      (b₂ (mem_image_of_mem _ hs)).trans (le_max_right ..)⟩⟩
  choose k hk using one
  let Z := max 1 (max (k .attracting) (k .repelling))
  refine ⟨Z,le_max_left ..,?_⟩
  intro w z hz v hv
  have bound : k w ≤ Z := by cases w <;> exact (by first | exact (le_max_left ..).trans (le_max_right ..)
                                                         | exact (le_max_right ..).trans (le_max_right ..))
  exact ⟨((hk w (z,v) ⟨hz,abs_le.mp hv⟩).1).trans bound,((hk w (z,v) ⟨hz,abs_le.mp hv⟩).2).trans bound⟩

private theorem cutoff_product_second {U : Uniform} {w : Wing} {χ : Plane → ℝ} {K A k Z : ℝ}
    {f : Plane × ℝ → ℝ} (cut : ChartCutoff U w χ K) (buf : bufferedIncrement U A f k)
    (kp : 0 ≤ k) (zp : 0 ≤ Z) (cb : ∀ z ∈ chartRectangle U, ∀ v, |v| ≤ A →
      let g := fun s : Plane × ℝ => χ s.1
      ‖fderiv ℝ g (z,v)‖ ≤ Z ∧ ‖iteratedFDeriv ℝ 2 g (z,v)‖ ≤ Z)
    (z : Plane) (v : ℝ) (hv : |v| ≤ A) :
    ‖iteratedFDeriv ℝ 2 (fun s : Plane × ℝ => χ s.1*f s) (z,v)‖ ≤ (1+9*Z)*k := by
  let g := fun s : Plane × ℝ => χ s.1
  have pos : 0 ≤ (1+9*Z)*k := by positivity
  by_cases hz : z ∈ chartRectangle U
  · obtain ⟨fr,sz,_,f₂⟩ := buf z hz v (by linarith)
    have reg : ContDiff ℝ 2 g := ((cut.smooth.comp contDiff_fst).of_le (by simp))
    obtain ⟨g₁,g₂⟩ := cb _ hz _ hv
    have gr := cut.range z
    apply SecondVariation.norm_of_unit pos
    intro a b ha hb
    have second {f : Plane × ℝ → ℝ} {m : ℝ} (mp : 0 ≤ m) (cap : ‖iteratedFDeriv ℝ 2 f (z,v)‖ ≤ m) :
        |secondVariation f (z,v) a b| ≤ m := (SecondVariation.norm_bound cap a b).trans
      ((mul_le_of_le_one_right (mul_nonneg mp (norm_nonneg _)) hb).trans (mul_le_of_le_one_right mp ha))
    have dχ (u : Plane × ℝ) (hu : ‖u‖ ≤ 1) : |fderiv ℝ g (z,v) u| ≤ Z :=
      ((fderiv ℝ g (z,v)).le_of_opNorm_le g₁ _).trans (mul_le_of_le_one_right zp hu)
    rw [second_mul (f := g) reg.contDiffAt fr]
    rw [Real.norm_eq_abs]
    apply (abs_add_le ..).trans
    apply (add_le_add ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)) le_rfl).trans
    simp only [abs_mul]
    have gsz : |g (z,v)| ≤ 1 := (abs_of_nonneg gr.1).le.trans gr.2
    exact (add_le_add (add_le_add (add_le_add (mul_le_mul gsz (second kp f₂) (abs_nonneg _) zero_le_one)
      (mul_le_mul (dχ a ha) (buffered_gradient buf kp hz hv hb) (abs_nonneg _) zp))
      (mul_le_mul sz (second zp g₂) (abs_nonneg _) kp))
      (mul_le_mul (buffered_gradient buf kp hz hv ha) (dχ b hb) (abs_nonneg _) (by positivity))).trans_eq (by ring)
  · have closed : IsClosed (chartRectangle U) := isClosed_Icc.prod isClosed_Icc
    have zero : (fun s : Plane × ℝ => χ s.1*f s) =ᶠ[𝓝 (z,v)] fun _ => (0:ℝ) := by
      filter_upwards [(closed.isOpen_compl.preimage continuous_fst).mem_nhds (x := (z,v)) hz] with t ht
      suffices χ t.1 = 0 by rw [this,zero_mul]
      by_contra hn
      obtain ⟨hx,hl⟩ := cut.support _ hn
      exact ht ⟨abs_le.mp hx.1,hl⟩
    apply SecondVariation.norm_of_unit pos
    intro a b _ _
    rw [SecondVariation.congr zero]
    simpa [SecondVariation.apply_eq] using pos


private theorem sub_linear_second {f : E → ℝ} (L : E →L[ℝ] ℝ) {s : E} (reg : ContDiffAt ℝ 2 f s)
    {k : ℝ} (cap : ‖iteratedFDeriv ℝ 2 f s‖ ≤ k) :
    ‖iteratedFDeriv ℝ 2 (fun t => f t-L t) s‖ ≤ k := by
  have kp := (norm_nonneg _).trans cap
  apply SecondVariation.norm_of_unit kp
  intro a b ha hb
  rw [SecondVariation.sub reg L.contDiff.contDiffAt,SecondVariation.linear,sub_zero]
  exact (SecondVariation.norm_bound cap a b).trans
    ((mul_le_of_le_one_right (mul_nonneg kp (norm_nonneg _)) hb).trans (mul_le_of_le_one_right kp ha))

variable {ρ Ω : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform} {φ : Data ρ → ℝ → ℝ}
variable {R H A d K η B W κ : ℝ}

/-- All raw Hessian entries on the whole buffer, for the two increments which
are actually multiplied by the base cutoff on the invariant strip. -/
theorem uniform_buffered_increments (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G)
    (geo : CollarChartBounds Ω G F U φ R H A d K η B W)
    (valid : U.valid) (d8 : U.δ ≤ 1/8) (a1 : 1 ≤ A) (kp : 0 ≤ κ) :
    ∃ C > (0:ℝ), ∀ J ∈ G, ∀ (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Icc 0 H, ∀ w,
      let p := fun s : Plane × ℝ => chartOutput (oriented (F.atParam θ) w) J (φ J) d (r^2) (w.sign*h) s.2 s.1
      bufferedIncrement U A (fun s => (p s).1-s.1.1) (C*h*r^2) ∧
      bufferedIncrement U A (fun s => dividedHeight (φ J) (r^2) (p s)-(1-κ*h)*s.2) (C*h) := by
  obtain ⟨C₀,cp,cells⟩ := uniform_joint_base_cells hΩ hn geo valid d8 a1
  obtain ⟨C₁,c₁p,position⟩ := uniform_divided_position_second hΩ hn geo valid d8 a1
  obtain ⟨C₂,c₂p,transverse⟩ := uniform_divided_transverse_second hΩ hn geo valid d8
  let C := 1+C₀+κ*(A+1)+C₁+4*C₂
  have ka : 0 ≤ κ*(A+1) := by positivity
  have cpos : 0 < C := by dsimp [C]; positivity
  have c₀ : C₀ ≤ C := by dsimp [C]; linarith
  have cg : C₁+4*C₂ ≤ C := by dsimp [C]; linarith
  refine ⟨C,cpos,?_⟩
  intro J hJ θ r hr h hh w
  have hp := hh.1
  let ν := r^2
  have vp : 0 ≤ ν := sq_nonneg r
  have ν1 := (geo.radii r hr).1
  let p := fun s : Plane × ℝ => chartOutput (oriented (F.atParam θ) w) J (φ J) d ν (w.sign*h) s.2 s.1
  let X := fun s => (p s).1
  let N := fun s => dividedHeight (φ J) ν (p s)
  let coord := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ)
  let normal := (1-κ*h) • ContinuousLinearMap.snd ℝ Plane ℝ
  have localJets (z) (hz : z ∈ chartRectangle U) (v) (hv : |v| ≤ A+1) :
      ‖iteratedFDeriv ℝ 2 X (z,v)‖ ≤ C*h*ν ∧ ‖iteratedFDeriv ℝ 2 N (z,v)‖ ≤ C*h := by
    obtain ⟨xx,nn⟩ := position J hJ θ r hr h hh w z hz v hv
    have j := (transverse J hJ θ r hr h hh w z hz v hv).2
    have bound {a : Plane × ℝ} (ha : ‖a‖ ≤ 1) : |a.1.1|+ν ≤ 2 := by
      have ax : |a.1.1| ≤ 1 := (norm_fst_le a.1).trans ((norm_fst_le a).trans ha)
      linarith
    have bx := complete_columns (f := X) j.base_regular (by positivity) (l := (C₂*h*ν)*2) (by positivity) xx
      (fun a b ha hb e => ((j.bounds a b ha hb e).1).trans (mul_le_mul_of_nonneg_left (bound ha) (by positivity)))
    have bn := complete_columns (f := N) j.normal_regular (by positivity) (l := (C₂*h)*2) (by positivity) nn
      (fun a b ha hb e => ((j.bounds a b ha hb e).2).trans (mul_le_mul_of_nonneg_left (bound ha) (by positivity)))
    constructor
    · apply bx.trans
      linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cg hp) vp,show ν = r^2 from rfl]
    · apply bn.trans
      linarith only [mul_le_mul_of_nonneg_right cg hp]
  constructor <;> intro z hz v hv
  · obtain ⟨cell,j⟩ := cells J hJ θ r hr h hh w z (abs_le.mpr hz.1) hz.2 v hv
    have xr : ContDiffAt ℝ 2 X (z,v) := j.endpoint.fst.of_le (by simp)
    have grow := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c₀ hp) vp
    exact ⟨xr.sub coord.contDiff.contDiffAt,cell.travel.trans grow,cell.L11.trans grow,
      sub_linear_second coord xr (localJets z hz v hv).1⟩
  · obtain ⟨cell,j⟩ := cells J hJ θ r hr h hh w z (abs_le.mpr hz.1) hz.2 v hv
    have nr : ContDiffAt ℝ 2 N (z,v) := j.height.of_le (by simp)
    have sz : |N (z,v)-(1-κ*h)*v| ≤ C*h := by
      rw [show N (z,v)-(1-κ*h)*v = (N (z,v)-v)+(κ*h)*v by ring]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_of_nonneg (mul_nonneg kp hp)]
      have cu : C₀+κ*(A+1) ≤ C := by dsimp [C]; linarith
      linarith only [cell.height_travel,mul_le_mul_of_nonneg_left hv (mul_nonneg kp hp),
        mul_le_mul_of_nonneg_right cu hp,show κ*h*(A+1) = κ*(A+1)*h by ring]
    refine ⟨nr.sub normal.contDiff.contDiffAt,sz,?_,sub_linear_second normal nr (localJets z hz v hv).2⟩
    change ‖fderiv ℝ (fun u => N (u,v)-(1-κ*h)*v) z‖ ≤ _
    rw [fderiv_sub_const]
    exact cell.L21.trans (mul_le_mul_of_nonneg_right c₀ hp)

/-- The Hessians of the completed base and normal maps on the whole strip.
The normal derivative taper equals one on an open neighbourhood of this strip. -/
def stripSecond (T : Plane × ℝ → Plane) (V : Plane × ℝ → ℝ) (A ν h C : ℝ) : Prop :=
  ∀ z v, |v| ≤ A → ‖iteratedFDeriv ℝ 2 T (z,v)‖ ≤ C*h*ν ∧ ‖iteratedFDeriv ℝ 2 V (z,v)‖ ≤ C*h

theorem coupledChart.strip_second {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
    {w : Wing} {d ν h A κ C K M Z : ℝ} {a1 : 1 ≤ A} {χ : Plane → ℝ} {E P D}
    (c : coupledChart T J φ U w d ν h A κ C a1 χ E P D) (cut : ChartCutoff U w χ K)
    (mp : 0 ≤ M) (hp : 0 ≤ h) (vp : 0 ≤ ν) (zp : 0 ≤ Z)
    (cb : ∀ z ∈ chartRectangle U, ∀ v, |v| ≤ A →
      let g := fun s : Plane × ℝ => χ s.1
      ‖fderiv ℝ g (z,v)‖ ≤ Z ∧ ‖iteratedFDeriv ℝ 2 g (z,v)‖ ≤ Z)
    (raw : let p := fun s : Plane × ℝ => chartOutput (oriented T w) J φ d ν (w.sign*h) s.2 s.1
      bufferedIncrement U A (fun s => (p s).1-s.1.1) (M*h*ν) ∧
      bufferedIncrement U A (fun s => dividedHeight φ ν (p s)-(1-κ*h)*s.2) (M*h)) :
    stripSecond (fun s => E s.2 s.1) (fun s => P s.1 s.2) A ν h ((1+9*Z)*M) := by
  let p := fun s : Plane × ℝ => chartOutput (oriented T w) J φ d ν (w.sign*h) s.2 s.1
  let X := fun s => χ s.1*((p s).1-s.1.1)
  let N := fun s => χ s.1*(dividedHeight φ ν (p s)-(1-κ*h)*s.2)
  let m := (1-κ*h) • ContinuousLinearMap.snd ℝ Plane ℝ
  let base := ContinuousLinearMap.fst ℝ Plane ℝ
  intro z v hv
  have ns := cutoff_product_second cut raw.2 (mul_nonneg mp hp) zp cb z v hv
  have xs := cutoff_product_second cut raw.1 (mul_nonneg (mul_nonneg mp hp) vp) zp cb z v hv
  have near : ∀ᶠ t : Plane × ℝ in 𝓝 (z,v), |t.2| < A+1/4 :=
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds (by change |v| < A+1/4; linarith)
  have ne : (fun t : Plane × ℝ => P t.1 t.2) =ᶠ[𝓝 (z,v)] fun t => m t+N t :=
    near.mono fun t ht => (c.normal_formula t.1).1 _ ht.le
  have be : (fun t : Plane × ℝ => E t.2 t.1) =ᶠ[𝓝 (z,v)] fun t => base t+(X t,(0:ℝ)) := by
    filter_upwards [near] with t ht
    have one := (normalTaper A a1).one_of_mem_closedBall (x := t.2)
      (by simpa [normalTaper,Real.dist_eq] using ht.le)
    rw [c.fixed.cutoff,one,one_mul]
    exact Prod.ext rfl (add_zero _).symm
  have regular (f : Plane × ℝ → ℝ) {k} (bf : bufferedIncrement U A f k) :
      ContDiffAt ℝ 2 (fun t : Plane × ℝ => χ t.1*f t) (z,v) := by
    by_cases hz : z ∈ chartRectangle U
    · exact (cut.smooth.comp contDiff_fst).contDiffAt.of_le (by simp) |>.mul (bf _ hz _ (by linarith)).1
    · have closed : IsClosed (chartRectangle U) := isClosed_Icc.prod isClosed_Icc
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [(closed.isOpen_compl.preimage continuous_fst).mem_nhds (x := (z,v)) hz] with t ht
      suffices χ t.1 = 0 by rw [this,zero_mul]
      by_contra hn
      obtain ⟨hx,hl⟩ := cut.support _ hn
      exact ht ⟨abs_le.mp hx.1,hl⟩
  have xr : ContDiffAt ℝ 2 X (z,v) := regular _ raw.1
  have nr : ContDiffAt ℝ 2 N (z,v) := regular _ raw.2
  have unit {f : Plane × ℝ → ℝ} {k : ℝ} (cap : ‖iteratedFDeriv ℝ 2 f (z,v)‖ ≤ k)
      {a b : Plane × ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : |secondVariation f (z,v) a b| ≤ k := by
    have k0 := (norm_nonneg _).trans cap
    exact (SecondVariation.norm_bound cap a b).trans
      ((mul_le_of_le_one_right (mul_nonneg k0 (norm_nonneg _)) hb).trans (mul_le_of_le_one_right k0 ha))
  constructor <;> apply SecondVariation.norm_of_unit (by positivity) <;> intro a b ha hb
  · rw [SecondVariation.congr be,SecondVariation.add base.contDiff.contDiffAt (xr.prodMk contDiffAt_const),
      SecondVariation.linear,zero_add,SecondVariation.prod xr contDiffAt_const]
    apply norm_prod_le_iff.mpr
    exact ⟨(unit xs ha hb).trans_eq (by ring),by simp [SecondVariation.apply_eq]; positivity⟩
  · rw [SecondVariation.congr ne,SecondVariation.add m.contDiff.contDiffAt nr,SecondVariation.linear,zero_add]
    exact (unit ns ha hb).trans_eq (by ring)

end
end RKPilot.SmallStep.CompactFold
