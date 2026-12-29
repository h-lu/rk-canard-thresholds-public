module
public import RKPilot.GeneralTableau.BaseChart
public import RKPilot.GeneralTableau.BaseNormalCutoff

/-! The global fixed-height base diffeomorphism of Lemma S2.1. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Filter Physical
open scoped Topology ContDiff
noncomputable section
variable {ρ Ω : Radii} {G : Set (Data ρ)} {n : ℕ}

/-- A completed base and its companion normal row. Both coordinates agree
with one physical endpoint on the full open plateau of the normal completion. -/
structure fixedHeightChart (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform)
    (w : Wing) (d ν h A κ C : ℝ) (χ : Plane → ℝ) (ζ : ℝ → ℝ)
    (E : ℝ → Plane ≃ₜ Plane) (P : Plane → ℝ → ℝ) : Prop where
  normal : normalProperties U φ J T ν h A κ w P
  cutoff : ∀ v z, E v z = (z.1+ζ v*(χ z*((chartOutput (oriented T w) J φ d ν (w.sign*h) v z).1-z.1)),z.2)
  smooth : ∀ v, ContDiff ℝ ∞ (E v : Plane → Plane) ∧ ContDiff ℝ ∞ ((E v).symm : Plane → Plane)
  inverse_parameter : ∀ v z, ((E v).symm z).2 = z.2
  inverse_bound : ∀ v z y, (1-C*h*ν)*‖(E v).symm z-(E v).symm y‖ ≤ ‖z-y‖
  base_secant : ∀ v z y, ‖(E v z-z)-(E v y-y)‖ ≤ C*h*ν*‖z-y‖
  normal_secant : ∀ v z y, |P z v-P y v| ≤ C*h*‖z-y‖
  normal_strip_jet : ∀ v, |v| ≤ A+1/4 → ContDiff ℝ ∞ (fun z => P z v) ∧
    ∀ z, ‖fderiv ℝ (fun y => P y v) z‖ ≤ C*h
  agreement : ∀ z ∈ normalBase U w, ∀ v, |v| ≤ A+1/4 →
    ∃ p, (∀ b, branch (oriented T w) (vector J ν (ν*z.2)) U.stageRegion w.sign h (chartInput φ ν v z) b ↔ b = p) ∧
      E v z = (p.1,z.2) ∧ P z v = dividedHeight φ ν p

/-- Keep the derivative taper of the same normal witness for joint state inversion. -/
theorem complete_base_chart_with_formula {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
    {d ν h A κ K Z C₀ C Cn : ℝ} (a1 : 1 ≤ A) (hp : 0 ≤ h) (νp : 0 ≤ ν)
    (kp : 0 ≤ κ) (Kp : 0 ≤ K) (Zp : 0 ≤ Z) (cp : 0 ≤ C₀) (Cp : 0 ≤ C)
    {χ : Plane → ℝ} (cut : ChartCutoff U w χ K) (region : U.stageRegion = ball 0 d)
    (taperBound : ∀ t, |t| ≤ A+1 → |deriv (normalTaper A a1) t| ≤ Z)
    (hb : C₀*(K+1) ≤ C) (hb' : (1+Z*(A+1))*((C₀+κ*(A+1))*K+C₀) ≤ C)
    (gap : C*h*ν ≤ 1/2) (hh : h ≤ 1/4) (κ3 : κ ≤ 3) (inward : 1 ≤ κ*A)
    (cells : ∀ (z : Plane), |z.1| ≤ 5*U.δ/2 → z.2 ∈ Icc (U.Llo-1) (U.Lhi+1) →
      ∀ v, |v| ≤ A+1 → baseCell T J φ d ν h v C₀ w z)
    (nc : ∀ x, nearCollar U.δ w x → ∀ L ∈ Icc (U.Llo-1) (U.Lhi+1),
      normalCell T J φ U.stageRegion ν L h x A κ Cn w) :
    ∃ E P, fixedHeightChart T J φ U w d ν h A κ C χ (normalTaper A a1) E P ∧
      ∀ z, normalCutoffFiber A (1-κ*h) (χ z) a1
        (fun t => dividedHeight φ ν (chartOutput (oriented T w) J φ d ν (w.sign*h) t z)) (P z) := by
  let ζ := normalTaper A a1
  let p := fun v => chartOutput (oriented T w) J φ d ν (w.sign*h) v
  let N := fun z v => dividedHeight φ ν (p v z)
  let inc := fun v (z : Plane) => ζ v*(χ z*((p v z).1-z.1))
  let hi := 1-κ*h
  let g := fun t z => χ z*(N z t-hi*t)
  let L := (C₀+κ*(A+1))*K+C₀
  have Lp : 0 ≤ L := by dsimp [L]; positivity
  have Lc : L ≤ C := (le_mul_of_one_le_left Lp (by nlinarith only [mul_nonneg Zp (by linarith : 0 ≤ A+1)] :
    1 ≤ 1+Z*(A+1))).trans hb'
  have plateau (v : ℝ) (hv : |v| ≤ A+1/4) : ζ v = 1 :=
    ζ.one_of_mem_closedBall (by simpa [ζ,normalTaper,Real.dist_eq] using hv)
  have localCell (v : ℝ) (hv : |v| ≤ A+1) (z : Plane) (hz : z ∈ chartRectangle U) :=
    cells z (abs_le.mpr hz.1) hz.2 v hv
  have raw (v : ℝ) (hv : |v| ≤ A+1) :
      ContDiff ℝ ∞ (g v) ∧ ∀ z, ‖fderiv ℝ (g v) z‖ ≤ L*h := by
    obtain ⟨reg,bd⟩ := chart_cutoff_product (f := fun z => N z v-hi*v) cut Kp
      (b := (C₀+κ*(A+1))*h) (by positivity) (l := C₀*h) (by positivity) (by
        intro z hz
        have cell := localCell v hv z hz
        have nr : ContDiffAt ℝ ω (fun u => N u v) z := cell.height_regular
        refine ⟨(nr.sub contDiffAt_const).of_le (by simp),?_,?_⟩
        · rw [show N z v-hi*v = (N z v-v)+(κ*h)*v by dsimp [hi]; ring]
          apply (abs_add_le ..).trans
          rw [abs_mul,abs_of_nonneg (mul_nonneg kp hp)]
          have b : |N z v-v| ≤ C₀*h := cell.height_travel
          linarith only [b,mul_le_mul_of_nonneg_left hv (mul_nonneg kp hp)]
        · simpa only [fderiv_sub_const] using cell.L21)
    exact ⟨reg,fun z => (bd z).trans_eq (by dsimp [L]; ring)⟩
  obtain ⟨P,normal,formula⟩ := complete_normal_cutoff w a1 ⟨hp,hh⟩ κ3 inward nc χ cut.range
    cut.support cut.open_base cut.collar_base cut.plateau N (by
      intro z hz v hv b step
      obtain ⟨x,L⟩ := cut.support z hz
      rw [region] at step
      exact congrArg (dividedHeight φ ν) (((cells z x.1 L v hv).physical b).mp step).symm)
  have ext (v : ℝ) : ContDiff ℝ ∞ (inc v) ∧ ∀ z, ‖fderiv ℝ (inc v) z‖ ≤ C*h*ν := by
    by_cases hv : |v| ≤ A+1
    · obtain ⟨reg,bd⟩ := chart_cutoff_product (f := fun z => (p v z).1-z.1) cut Kp
        (b := C₀*h*ν) (by positivity) (l := C₀*h*ν) (by positivity) (by
          intro z hz
          have cell := localCell v hv z hz
          exact ⟨(cell.output_regular.fst.sub contDiffAt_fst).of_le (by simp),cell.travel,cell.L11⟩)
      refine ⟨contDiff_const.mul reg,fun z => ?_⟩
      have df := ((reg.differentiable (by decide) z).hasFDerivAt.const_smul (ζ v)).fderiv
      rw [show fderiv ℝ (inc v) z = _ from df,norm_smul,Real.norm_eq_abs,abs_of_nonneg (ζ.nonneg' v)]
      have b := mul_le_mul (show ζ v ≤ 1 from ζ.le_one) (bd z) (norm_nonneg _) zero_le_one
      linarith only [b,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hp) νp]
    · have zero : ζ v = 0 := ζ.zero_of_le_dist (by
        simp only [ζ,normalTaper,Real.dist_eq,sub_zero]; push Not at hv; linarith)
      have eq : inc v = fun _ => 0 := by funext z; simp [inc,zero]
      rw [eq]; exact ⟨contDiff_const,fun z => by simpa using (show 0 ≤ C*h*ν by positivity)⟩
  have invert (v : ℝ) := invert_horizontal (by positivity : 0 ≤ C*h*ν) gap (ext v).1 (ext v).2
  choose E forward smooth inverse param invBound using invert
  refine ⟨E,P,?_,formula⟩
  refine ⟨normal,forward,fun v => ⟨smooth v,inverse v⟩,param,invBound,?_,?_,?_,?_⟩
  · intro v z y
    have b := (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun u _ => (ext v).1.differentiable (by decide) u) (fun u _ => (ext v).2 u) (mem_univ y) (mem_univ z)
    rw [forward,forward]
    simpa [Prod.norm_def] using b
  · have fb := normal_cutoff_secant a1 Zp (mul_nonneg Lp hp) taperBound
      (fun z => (normal.2.2.2 z).1.differentiable (by decide)) formula (by
        intro t ht z y
        exact (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
          (fun u _ => (raw t ht).1.differentiable (by decide) u) (fun u _ => (raw t ht).2 u)
          (mem_univ y) (mem_univ z))
    intro v z y
    exact (fb v z y).trans (mul_le_mul_of_nonneg_right (by
      change (1+Z*(A+1))*(L*h) ≤ C*h; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb' hp) (norm_nonneg _))
  · intro t ht
    have eq : (fun z => P z t) = fun z => hi*t+g t z := funext fun z => (formula z).1 t ht
    rw [eq]
    obtain ⟨reg,db⟩ := raw t (by linarith)
    refine ⟨contDiff_const.add reg,fun z => ?_⟩
    simpa only [fderiv_const_add] using (db z).trans (mul_le_mul_of_nonneg_right Lc hp)
  · intro z hz v hv
    have one := cut.plateau z hz
    obtain ⟨x,l⟩ := cut.support z (one ▸ one_ne_zero)
    have cell := cells z x.1 l v (by linarith)
    refine ⟨p v z,region ▸ cell.physical,?_,?_⟩
    · rw [forward]; simp [inc,one,plateau v hv]
    · have b := (formula z).1 v hv
      simpa [one,N] using b

/-- Independent closed upper faces for the radius and step. The base inverse
acts at every real height and every target in the whole base plane. The
critical graph, strip and cutoff functions precede all numerical parameters. -/
theorem uniform_fixed_height_base (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (F : Family) (CW A₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ κ > (0:ℝ), ∃ C₀ > (0:ℝ), ∃ C > (0:ℝ),
      ∃ A > max 1 A₀, ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ),
      ∃ χ : Wing → Plane → ℝ, ∃ ζ : ℝ → ℝ, ∃ K > (0:ℝ),
      U.valid ∧ U.stageRegion = ball 0 d ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ w, ChartCutoff U w (χ w) K) ∧ ContDiff ℝ ∞ ζ ∧
      (∀ v, |v| ≤ A+1/4 → ζ v = 1) ∧ (∀ v, A+1/2 ≤ |v| → ζ v = 0) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Icc 0 H, ∀ w,
        C*h*r^2 ≤ 1/2 ∧
        (∀ z : Plane, |z.1| ≤ 5*U.δ/2 → z.2 ∈ Icc (U.Llo-1) (U.Lhi+1) → ∀ v, |v| ≤ A+1 →
          baseCell (F.atParam θ) J (φ J) d (r^2) h v C₀ w z) ∧
        ∃ E P, fixedHeightChart (F.atParam θ) J (φ J) U w d (r^2) h A κ C (χ w) ζ E P := by
  obtain ⟨R,rp,H,hp,κ,kp,Cn,_,A,ap,U,φ,valid,h4,ke,d8,ka,crit,_,win,dom,
    ⟨d,K,η,B,W,geo⟩,normal⟩ := uniform_normal_contraction_with_bounds hΩ hn F CW A₀
  have a1 := (le_max_left 1 A₀).trans ap.le
  obtain ⟨C₀,cp,cells⟩ := uniform_base_cells hΩ hn geo valid d8 a1
  obtain ⟨Kχ,χp,χ,cut⟩ := uniform_chart_cutoff valid
  obtain ⟨Z,z1,zb⟩ := normal_taper_bound a1
  let C := 1+C₀*(Kχ+1)+(1+Z*(A+1))*((C₀+κ*(A+1))*Kχ+C₀)
  have cpos : 0 < C := by dsimp [C]; positivity
  have hb : C₀*(Kχ+1) ≤ C := by dsimp [C]; linarith only [show
    0 ≤ (1+Z*(A+1))*((C₀+κ*(A+1))*Kχ+C₀) by positivity]
  have hb' : (1+Z*(A+1))*((C₀+κ*(A+1))*Kχ+C₀) ≤ C := by
    dsimp [C]; linarith only [show 0 ≤ C₀*(Kχ+1) by positivity]
  let H' := min H (1/(2*C))
  have H'p : 0 < H' := lt_min hp (by positivity)
  let ζ := normalTaper A a1
  refine ⟨R,rp,H',H'p,κ,kp,C₀,cp,C,cpos,A,ap,U,φ,d,geo.field.radius_pos,χ,ζ,Kχ,χp,
    valid,geo.region,crit,cut,ζ.contDiff,?_,?_,win,dom,?_⟩
  · intro v hv; exact ζ.one_of_mem_closedBall (by simpa [ζ,normalTaper,Real.dist_eq] using hv)
  · intro v hv; exact ζ.zero_of_le_dist (by simpa [ζ,normalTaper,Real.dist_eq] using hv)
  · intro J hJ θ r hr h hh w
    have hH := hh.2.trans (min_le_left .. : H' ≤ H)
    have cells' := cells J hJ θ r hr h ⟨hh.1,hH⟩ w
    have gap : C*h*r^2 ≤ 1/2 := by
      have b := (le_div_iff₀ (by positivity : 0 < 2*C)).mp (hh.2.trans (min_le_right .. : H' ≤ 1/(2*C)))
      exact (mul_le_of_le_one_right (mul_nonneg cpos.le hh.1) (geo.radii r hr).1).trans (by linarith)
    obtain ⟨E,P,b,_⟩ := complete_base_chart_with_formula a1 hh.1 (sq_nonneg r) kp.le χp.le (by linarith) cp.le
      cpos.le (cut w) geo.region zb hb hb' gap (hH.trans h4) (by linarith) ka cells'
      (normal J hJ θ r hr h ⟨hh.1,hH⟩ w)
    exact ⟨gap,cells',E,P,b⟩

end
end RKPilot.SmallStep.CompactFold
