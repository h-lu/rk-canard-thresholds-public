module
public import RKPilot.StatementA
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Uniform real neighbourhoods for the analytic data of Definition 3.1. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)}

def coords (p : Plane) (ε lam : ℝ) : C4 := ![(p.1 : ℂ), (p.2 : ℂ), (ε : ℂ), (lam : ℂ)]

/-- Complex extensions of the regular fast part f+y and the slow rate g. -/
private def rates (J : Data ρ) (z : C4) : ℂ × ℂ :=
  let a := J.1
  (z 0^2 + a 0*z 0^3 + a 1*z 0*z 1 + a 2*z 0*z 2 + a 3*z 0*z 3 + extend J.2.1 z,
   z 0-z 3+a 4*z 0^2+a 5*z 1+a 6*z 2+extend J.2.2 z)

private theorem rates_real (J : Data ρ) (p : Plane) (ε lam : ℝ) :
    parts J ε lam p =
      (((rates J (coords p ε lam)).1).re-p.2, ((rates J (coords p ε lam)).2).re) := by
  ext <;> simp [rates, parts, coords, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.mul_im, pow_succ]
  ring

private theorem rates_analytic (hn : normalized G) {J : Data ρ} (hJ : J ∈ G)
    {z : C4} (hz : z ∈ disc ρ) : AnalyticAt ℂ (rates J) z := by
  have hf := ((hn.2.2.2 J hJ).1.1 z hz)
  have hg := ((hn.2.2.2 J hJ).2.1 z hz)
  have hf' := hf.contDiffAt (n := ω)
  have hg' := hg.contDiffAt (n := ω)
  unfold rates
  apply ContDiffAt.analyticAt
  fun_prop

theorem vector_analytic (hn : normalized G) {J : Data ρ} (hJ : J ∈ G)
    {p : Plane} {ε lam : ℝ} (hz : coords p ε lam ∈ disc ρ) :
    ContDiffAt ℝ ω (vector J ε lam) p := by
  have dc : ContDiffAt ℝ ω (fun z : Plane => coords z ε lam) p := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp p contDiffAt_fst
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp p contDiffAt_snd
    · exact contDiffAt_const
    · exact contDiffAt_const
  have cr : AnalyticAt ℝ (rates J) (coords p ε lam) := (rates_analytic hn hJ hz).restrictScalars
  have reg : ContDiffAt ℝ ω (fun z : Plane => rates J (coords z ε lam)) p := by
    simpa only [Function.comp_def] using (cr.contDiffAt (n := ω)).comp p dc
  have eq : vector J ε lam = fun z : Plane =>
      ((rates J (coords z ε lam)).1.re-z.2, ε*(rates J (coords z ε lam)).2.re) := by
    funext z
    simp [vector,rates_real]
  rw [eq]
  exact ((Complex.reCLM.contDiff.contDiffAt.comp p reg.fst).sub contDiffAt_snd).prodMk
    (contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp p reg.snd))

private theorem zero_remainder {R : disc ρ →ᵇ ℂ} {k : ℕ} (hk : 0 < k) (hR : remainder R k) :
    extend R 0 = 0 := by
  simpa [iteratedDeriv_zero, Pi.zero_def] using hR.2.2 (0 : C4) 0 hk

/-- A direction supported on the three weight-two coordinates has zero
ordinary first derivative in f+y at the origin. -/
private theorem transverse_zero (hn : normalized G) {J : Data ρ} (hJ : J ∈ G)
    (h0 : (0 : C4) ∈ disc ρ) (vertical : C4) (hv : vertical 0 = 0) :
    fderiv ℂ (fun z => (rates J z).1) 0 vertical = 0 := by
  let f := fun t : ℂ => (rates J (t • vertical)).1
  have first : AnalyticAt ℂ (fun z => (rates J z).1) 0 :=
    analyticAt_fst.comp (rates_analytic hn hJ h0)
  have df := first.differentiableAt
  have line : HasDerivAt (fun t : ℂ => t • vertical) vertical 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const vertical
  have d : deriv f 0 = fderiv ℂ (fun z => (rates J z).1) 0 vertical := by
    simpa [f, Function.comp_def] using ((show DifferentiableAt ℂ (fun z => (rates J z).1) ((0 : ℂ) • vertical)
      by simpa using df).hasFDerivAt.comp_hasDerivAt 0 line).deriv
  have ha : AnalyticAt ℂ f 0 := by
    have dl : ContDiffAt ℂ ω (fun t : ℂ => t • vertical) 0 := by fun_prop
    exact (show AnalyticAt ℂ (fun z => (rates J z).1) ((0 : ℂ) • vertical) by simpa using first).comp (f := fun t : ℂ => t • vertical) dl.analyticAt
  have curve (t : ℂ) :
      (fun i => t^(if i = 0 then 1 else 2 : ℕ)*vertical i) = t^2 • vertical := by
    funext i
    by_cases hi : i = 0 <;> simp [hi,hv]
  have iden : (fun t : ℂ => extend J.2.1 (fun i => t^(if i = 0 then 1 else 2 : ℕ)*vertical i)) =
      f ∘ (fun t : ℂ => t^2) := by
    funext t
    rw [curve]
    simp [f, rates, hv]
  have hj := (hn.2.2.2 J hJ).1.2.2 vertical 2 (by decide)
  rw [iden, iteratedDeriv_comp_two (by simpa using (ha.contDiffAt (n := 2))) (by fun_prop)] at hj
  simp [deriv_fun_pow, Nat.descFactorial] at hj
  simpa [d] using hj

private theorem disc_open (Ω : Radii) : IsOpen (disc Ω) := by
  rw [show disc Ω = ⋂ i, {v : C4 | ‖v i‖ < Ω i} by ext; simp [disc]]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

private theorem complex_box (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ closedBall (0 : C4) (4*a) ⊆ disc Ω := by
  have h0 : (0 : C4) ∈ disc Ω := fun i => by simpa using (hΩ i).1
  obtain ⟨d,hd,inc⟩ := Metric.mem_nhds_iff.mp ((disc_open Ω).mem_nhds h0)
  refine ⟨min 1 (d/8), lt_min zero_lt_one (by positivity), min_le_left .., ?_⟩
  exact (closedBall_subset_ball (by linarith [min_le_right (1:ℝ) (d/8)])).trans inc

private theorem rates_bounded (hn : normalized G) {a : ℝ} (inc : closedBall (0 : C4) a ⊆ disc ρ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ J ∈ G, ∀ z ∈ closedBall (0 : C4) a, ‖rates J z‖ ≤ M := by
  let D := G ×ˢ closedBall (0 : C4) a
  have e (proj : Data ρ → (disc ρ →ᵇ ℂ)) (hc : Continuous proj) :
      ContinuousOn (fun p : Data ρ × C4 => extend (proj p.1) p.2) D := by
    rw [continuousOn_iff_continuous_domRestrict]
    have ev : Continuous (fun p : D => (proj p.val.1) (⟨p.val.2,inc p.property.2⟩ : disc ρ)) := by
      fun_prop
    apply ev.congr
    intro p
    simp [extend, inc p.property.2]
  have e₁ := e (fun J => J.2.1) (by fun_prop)
  have e₂ := e (fun J => J.2.2) (by fun_prop)
  have co (i : Fin 7) : ContinuousOn (fun p : Data ρ × C4 => (p.1.1 i : ℂ)) D :=
    (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn
  have val (i : Fin 4) : ContinuousOn (fun p : Data ρ × C4 => p.2 i) D := (by fun_prop : Continuous _).continuousOn
  have cont : ContinuousOn (fun p : Data ρ × C4 => ‖rates p.1 p.2‖) D := by
    dsimp only [rates]
    fun_prop (disch := first | apply co | apply val | assumption)
  obtain ⟨b,hb⟩ := (hn.2.1.prod (isCompact_closedBall _ a)).bddAbove_image cont
  exact ⟨max 1 b,le_max_left ..,fun J hJ z hz =>
    (hb (mem_image_of_mem _ (show (J,z) ∈ D from ⟨hJ,hz⟩))).trans (le_max_right ..)⟩

theorem coords_le {p : Plane} {ε lam d : ℝ} (hp : ‖p‖ ≤ d) (he : |ε| ≤ d) (hl : |lam| ≤ d) :
    ‖coords p ε lam‖ ≤ d := by
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg p).trans hp)).2
  intro i
  obtain ⟨hx,hy⟩ := norm_prod_le_iff.mp hp
  fin_cases i
  · simpa [coords] using hx
  · simpa [coords] using hy
  · simpa [coords] using he
  · simpa [coords] using hl

theorem coords_sub (p q : Plane) (ε η lam μ : ℝ) :
    coords p ε lam - coords q η μ = coords (p-q) (ε-η) (lam-μ) := by
  ext i
  fin_cases i <;> simp [coords]

private theorem schwarz_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : C4 → E} {a M : ℝ} (ha : 0 < a)
    (hf : ∀ z : C4, ‖z‖ ≤ 2*a → DifferentiableAt ℂ f z)
    (hm : ∀ z : C4, ‖z‖ ≤ 2*a → ‖f z‖ ≤ M) {z : C4} (hz : ‖z‖ ≤ a) :
    ‖fderiv ℂ f z‖ ≤ 2*M/a := by
  have inside {u : C4} (hu : u ∈ ball z a) : ‖u‖ ≤ 2*a := by
    rw [mem_ball, dist_eq_norm] at hu
    linarith [norm_le_norm_sub_add u z]
  apply Complex.norm_fderiv_le_div_of_mapsTo_ball (fun u hu => (hf u (inside hu)).differentiableWithinAt) _ ha
  intro u hu
  rw [mem_closedBall, dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [hm u (inside hu), hm z (by linarith)])

private theorem norm_on_disc {a : ℝ} (inc : closedBall (0 : C4) a ⊆ disc ρ)
    {z : C4} (hz : ‖z‖ ≤ a) : z ∈ disc ρ := inc (by simpa using hz)

/-- The same box controls all four physical arguments. The last bound gives
a contraction for the unperturbed critical-height equation. -/
structure FieldBox (Ω ρ : Radii) (G : Set (Data ρ)) (d K η : ℝ) : Prop where
  radius_pos : 0 < d
  radius_le_one : d ≤ 1
  bound_one : 1 ≤ K
  contained : ∀ z : C4, ‖z‖ ≤ d → z ∈ disc Ω
  bounded : ∀ J ∈ G, ∀ p ε lam, ‖coords p ε lam‖ ≤ d → ‖parts J ε lam p‖ ≤ K
  lipschitz : ∀ J ∈ G, ∀ p q ε η lam μ, ‖coords p ε lam‖ ≤ d → ‖coords q η μ‖ ≤ d →
    ‖parts J ε lam p - parts J η μ q‖ ≤ K*‖coords p ε lam - coords q η μ‖
  origin : ∀ J ∈ G, (parts J 0 0 (0,0)).1 = 0
  transverse : ∀ J ∈ G, ∀ p q ε e lam l, p.1 = q.1 →
    ‖coords p ε lam‖ ≤ d → ‖coords q e l‖ ≤ d →
    |(p.2+(parts J ε lam p).1) - (q.2+(parts J e l q).1)| ≤ η*‖coords p ε lam-coords q e l‖

theorem field_box (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) {η : ℝ} (hη : 0 < η) :
    ∃ d K, FieldBox Ω ρ G d K η := by
  obtain ⟨a,ha,ha1,inc⟩ := complex_box hΩ
  have inc' : closedBall (0 : C4) (4*a) ⊆ disc ρ :=
    fun z hz i => (inc hz i).trans (hΩ i).2
  obtain ⟨M,hM,hbound⟩ := rates_bounded hn inc'
  let P := 2*M/(2*a)
  have hP : 0 < P := by dsimp [P]; positivity
  let d := min a (η*a/P)
  have hd : 0 < d := lt_min ha (by positivity)
  have hda : d ≤ a := min_le_left ..
  have dsmall : P*d/a ≤ η := by
    have h := (le_div_iff₀ hP).mp (min_le_right a (η*a/P))
    apply (div_le_iff₀ ha).2
    linarith
  have an {J : Data ρ} (hJ : J ∈ G) {z : C4} (hz : ‖z‖ ≤ 4*a) :=
    rates_analytic hn hJ (norm_on_disc inc' hz)
  have bound {J : Data ρ} (hJ : J ∈ G) {z : C4} (hz : ‖z‖ ≤ 4*a) :
      ‖rates J z‖ ≤ M := hbound J hJ z (by simpa using hz)
  have slope {J : Data ρ} (hJ : J ∈ G) {z : C4} (hz : ‖z‖ ≤ 2*a) :
      ‖fderiv ℂ (rates J) z‖ ≤ P :=
    schwarz_derivative (by positivity) (fun u hu => (an hJ (by linarith)).differentiableAt)
      (fun u hu => bound hJ (by linarith)) hz
  let K := M+P+2
  have hK : 1 ≤ K := by dsimp [K]; linarith
  refine ⟨d,K,⟨hd,hda.trans ha1,hK, fun z hz => norm_on_disc inc (by linarith), ?_, ?_, ?_, ?_⟩⟩
  · intro J hJ p ε lam hz
    let z := coords p ε lam
    have h := bound hJ (z := z) (by dsimp [z]; linarith)
    have hy : |p.2| ≤ d := by simpa [z,coords] using (norm_le_pi_norm z 1).trans hz
    rw [rates_real]
    apply norm_prod_le_iff.mpr
    constructor
    · have hr := (Complex.abs_re_le_norm (rates J z).1).trans ((norm_fst_le _).trans h)
      change |(rates J z).1.re-p.2| ≤ K
      exact (abs_sub ..).trans (by dsimp [K]; linarith)
    · exact ((Complex.abs_re_le_norm _).trans ((norm_snd_le _).trans h)).trans (by dsimp [K]; linarith)
  · intro J hJ p q ε η lam μ hp hq
    let z := coords p ε lam
    let w := coords q η μ
    have hwz : ‖rates J z - rates J w‖ ≤ P*‖z-w‖ :=
      (convex_closedBall (0:C4) d).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
        (fun u hu => (an hJ (by rw [mem_closedBall,dist_zero_right] at hu; linarith)).differentiableAt)
        (fun u hu => slope hJ (by rw [mem_closedBall,dist_zero_right] at hu; linarith))
        (by simpa using hq) (by simpa using hp)
    have dy : |p.2-q.2| ≤ ‖z-w‖ := by
      simpa [z,w,coords, ← Complex.ofReal_sub] using norm_le_pi_norm (z-w) 1
    have re (v : ℂ) := Complex.abs_re_le_norm v
    rw [rates_real, rates_real]
    apply norm_prod_le_iff.mpr
    constructor
    · change |((rates J z).1.re-p.2)-((rates J w).1.re-q.2)| ≤ _
      rw [show ((rates J z).1.re-p.2)-((rates J w).1.re-q.2) =
        ((rates J z).1-(rates J w).1).re-(p.2-q.2) by simp only [Complex.sub_re]; ring]
      apply (abs_sub ..).trans
      exact (add_le_add ((re _).trans ((norm_fst_le _).trans hwz)) dy).trans (by dsimp [K]; nlinarith [norm_nonneg (z-w), mul_nonneg (by linarith : 0 ≤ M) (norm_nonneg (z-w))])
    · change |(rates J z).2.re-(rates J w).2.re| ≤ _
      rw [← Complex.sub_re]
      exact ((re _).trans ((norm_snd_le _).trans hwz)).trans (by dsimp [K]; gcongr; linarith)
  · intro J hJ
    have eq : coords (0,0) 0 0 = 0 := by ext i; fin_cases i <;> simp [coords]
    rw [rates_real,eq]
    simp [rates, zero_remainder (by decide) (hn.2.2.2 J hJ).1]
  · intro J hJ p q ε e lam l hx hp hq
    let f := fun z : C4 => (rates J z).1
    let D := fderiv ℂ f
    have analytic {z : C4} (hz : ‖z‖ ≤ 4*a) : AnalyticAt ℂ f z := analyticAt_fst.comp (an hJ hz)
    have Db {z : C4} (hz : ‖z‖ ≤ 2*a) : ‖D z‖ ≤ P :=
      schwarz_derivative (by positivity) (fun u hu => (analytic (by linarith)).differentiableAt)
        (fun u hu => (norm_fst_le (rates J u)).trans (bound hJ (by linarith))) hz
    have Dv {z : C4} (hz : ‖z‖ ≤ d) (v : C4) (hv : v 0 = 0) : ‖D z v‖ ≤ η*‖v‖ := by
      have D0 : D 0 v = 0 := transverse_zero hn hJ (norm_on_disc inc' (by simp; linarith)) v hv
      have e := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := D) (c := 0) (R₁ := 2*a) (R₂ := 2*P)
        (fun u hu => (analytic (by rw [mem_ball, dist_zero_right] at hu; linarith)).fderiv.differentiableAt.differentiableWithinAt)
        (fun u hu => by rw [mem_ball, dist_zero_right] at hu; rw [mem_closedBall, dist_eq_norm]
                        exact (norm_sub_le _ _).trans (by linarith [Db hu.le, Db (z := 0) (by simp; linarith)]))
        (z := z) (by rw [mem_ball,dist_zero_right]; linarith)
      rw [dist_eq_norm,dist_zero_right] at e
      have applyD := (D z - D 0).le_opNorm v
      rw [sub_apply,D0,sub_zero] at applyD
      apply applyD.trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
      calc
        _ ≤ (2*P/(2*a))*d := e.trans (by gcongr)
        _ = P*d/a := by ring
        _ ≤ _ := dsmall
    let u := coords p ε lam
    let w := coords q e l
    let line := fun t : ℝ => w + t • (u-w)
    have line_le {t : ℝ} (ht : t ∈ Icc 0 1) : ‖line t‖ ≤ d := by
      simpa [line] using (convex_closedBall (0:C4) d).add_smul_sub_mem
        (x := w) (y := u) (by simpa using hq) (by simpa using hp) ht
    have dl (t : ℝ) : HasDerivAt line (u-w) t := by
      simpa [line] using ((hasDerivAt_id t).smul_const (u-w)).const_add w
    have diff (t : ℝ) (ht : t ∈ Icc 0 1) :
        HasDerivAt (f ∘ line) (D (line t) (u-w)) t :=
      ((analytic (by linarith [line_le ht])).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (dl t)
    have lip := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun t ht => (diff t ht).differentiableAt)
      (fun t ht => (diff t ht).deriv ▸ Dv (line_le ht) (u-w) (by simp [u,w,coords,hx]))
      (x := (0:ℝ)) (y := 1) (by simp) (by simp)
    have sec : ‖f u-f w‖ ≤ η*‖u-w‖ := by simpa [line, Function.comp_def] using lip
    rw [rates_real,rates_real]
    simpa [f,u,w,Complex.sub_re] using (Complex.abs_re_le_norm _).trans sec

end
end RKPilot.SmallStep.CompactFold
