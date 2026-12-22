module
public import RKPilot.GeneralTableau.BridgeDetuningStages
import all RKPilot.GeneralTableau.OverlapOrbit

/-! Fixed-source detuning forcing of one centered physical step. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Metric Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ ψ : ℝ → ℝ} {U : Uniform} {w : Wing}

/-- The L coefficient of the reference height at a fixed physical x. -/
def referenceSlope (J : Data ρ) (φ : ℝ → ℝ) (x : ℝ) :=
  collarGamma J φ (x,1)-collarGamma J φ (x,0)

theorem reference_affine (J : Data ρ) (φ : ℝ → ℝ) (x l : ℝ) :
    collarGamma J φ (x,l) = collarGamma J φ (x,0)+l*referenceSlope J φ x := by
  unfold referenceSlope collarGamma
  dsimp only
  ring

/-- The horizontal displacement divided by ν and the divided normal
increment, at fixed physical x and fixed incoming excess W. -/
def centeredIncrement (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (w : Wing) (d ν h x W l : ℝ) : Plane :=
  let v := collarGamma J φ (x,l)+W
  let p := rawOutput T J φ w d ν h ((x,l),v)
  ((p.1-x)/ν,dividedHeight φ ν p-v)

private theorem chord_bound {f : ℝ → ℝ} {lo hi t m V B : ℝ} (width : lo < hi) (ht : t ∈ Icc lo hi)
    (B₀ : 0 ≤ B) (value : ∀ l ∈ Icc lo hi, |f l-m| ≤ V)
    (rate : ℝ → ℝ) (first : ∀ l ∈ Icc lo hi, HasDerivAt f (rate l) l)
    (sec : ∀ l ∈ Icc lo hi, ∃ v, HasDerivAt rate v l ∧ |v| ≤ B) :
    |deriv f t| ≤ 2*V/(hi-lo)+B*(hi-lo) := by
  obtain ⟨l,hl,eq⟩ := exists_deriv_eq_slope f width (fun u hu => (first u hu).continuousAt.continuousWithinAt)
    (fun u hu => (first u ⟨hu.1.le,hu.2.le⟩).differentiableAt.differentiableWithinAt)
  have hl' : l ∈ Icc lo hi := ⟨hl.1.le,hl.2.le⟩
  have diff := (convex_Icc lo hi).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := rate)
    (fun u hu => (sec u hu).choose_spec.1.differentiableAt)
    (fun u hu => (sec u hu).choose_spec.1.deriv ▸ (sec u hu).choose_spec.2) hl' ht
  have dist : |t-l| ≤ hi-lo := abs_le.mpr ⟨by linarith only [ht.1,hl.2],by linarith only [ht.2,hl.1]⟩
  have sc : |rate l| ≤ 2*V/(hi-lo) := by
    rw [← (first l hl').deriv,eq,abs_div,abs_of_pos (sub_pos.mpr width)]
    apply div_le_div_of_nonneg_right _ (sub_pos.mpr width).le
    linarith only [abs_sub_le (f hi) m (f lo),value hi ⟨width.le,le_rfl⟩,value lo ⟨le_rfl,width.le⟩,
      abs_sub_comm m (f lo)]
  rw [(first t ht).deriv]
  apply (norm_le_norm_sub_add (rate t) (rate l)).trans
  change |rate t-rate l| ≤ B*|t-l| at diff
  change |rate t-rate l|+|rate l| ≤ _
  linarith only [diff,sc,mul_le_mul_of_nonneg_left dist B₀]

/-- The chord is taken across the entire fixed detuning interval. Its
frozen horizontal and normal rates are both independent of L. -/
theorem raw_centered_forcing {a r h A E M W L u : ℝ}
    (raw : RawJets T J ψ U w a r h A E) (ref : InnerReference.Bounds J ψ U.δ M)
    (width : U.Llo < U.Lhi) (rp : 0 < r) (hp : 0 < h) (ep : 0 ≤ E) (mp : 0 ≤ M)
    (hu : u ∈ Ioc 0 U.δ) (hL : L ∈ Icc U.Llo U.Lhi)
    (budget : ∀ l ∈ Icc U.Llo U.Lhi, |collarGamma J ψ (outward w*u,l)+W| ≤ A+1) :
    let inc := centeredIncrement T J ψ w a (r^2) h (outward w*u) W
    let Δ := U.Lhi-U.Llo
    let B := 2*(E*h*(r^2+6*h*u*|W|))/Δ + E*h*r^2*(1+3*M)^2*Δ
    DifferentiableAt ℝ inc L ∧ |deriv (fun l => (inc l).1) L| ≤ B ∧ |deriv (fun l => (inc l).2) L| ≤ B := by
  let x := outward w*u
  let I := Icc U.Llo U.Lhi
  let α := referenceSlope J ψ x
  let v := fun l => collarGamma J ψ (x,l)+W
  let s := fun l => ((x,l),v l)
  let b : Plane × ℝ := ((0,1),α)
  let X := fun z => (rawOutput T J ψ w a (r^2) h z).1
  let V := fun z => dividedHeight ψ (r^2) (rawOutput T J ψ w a (r^2) h z)
  let inc := centeredIncrement T J ψ w a (r^2) h x W
  let dx := fun l => fderiv ℝ X (s l) b/r^2
  let dv := fun l => fderiv ℝ V (s l) b-α
  have ax : |x| = u := by simp [x,abs_mul,sign_abs,abs_of_pos hu.1]
  have hx := ax.trans_le hu.2
  have xn : x ≠ 0 := fun h => by rw [h,abs_zero] at ax; linarith only [ax,hu.1]
  have ds (l) : HasDerivAt s b l := by
    have eq : v = fun t => collarGamma J ψ (x,0)+t*α+W :=
      funext fun t => congrArg (· + W) (reference_affine J ψ x t)
    exact ((hasDerivAt_const l x).prodMk (hasDerivAt_id' l)).prodMk (eq ▸
      ((((hasDerivAt_id' l).mul_const α).const_add (collarGamma J ψ (x,0))).add_const W) |>.congr_deriv (by simp))
  have rect {l} (hl : l ∈ I) : (x,l) ∈ chartRectangle U := ⟨abs_le.mp (hx.trans
    (by linarith only [hu.1,hu.2])),⟨by change U.Llo-1 ≤ l; linarith only [hl.1],
      by change l ≤ U.Lhi+1; linarith only [hl.2]⟩⟩
  have rawJ (l) (hl : l ∈ I) := raw.transverse (x,l) (rect hl) (v l) (budget l hl)
  have xD (l) (hl : l ∈ I) : HasDerivAt (fun i => (inc i).1) (dx l) l := by
    have reg : ContDiffAt ℝ 2 X (s l) := (rawJ l hl).base_regular
    exact (((reg.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt l (ds l)).sub_const x).div_const (r^2)
  have vD (l) (hl : l ∈ I) : HasDerivAt (fun i => (inc i).2) (dv l) l := by
    have reg : ContDiffAt ℝ 2 V (s l) := (rawJ l hl).normal_regular
    exact ((reg.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt l (ds l)).sub
      ((ContinuousLinearMap.snd ℝ Plane ℝ).hasFDerivAt.comp_hasDerivAt l (ds l))
  have rate_eq (l) : imbalance J ψ (x,l) (v l) = imbalance J ψ (x,0) (v 0) := by
    dsimp only [imbalance,leadingRate,v]; rw [ref.fast x l W hx xn,ref.fast x 0 W hx xn]
  let m := imbalance J ψ (x,0) (v 0)
  have damp : |m| ≤ 6*u*|W| := by
    obtain ⟨k,hk,rate⟩ := normal_rate ref w 0 hu
    have val := congrArg abs (rate (v 0))
    change |w.sign*m| = |-(k*u)*(v 0-collarGamma J ψ (x,0))| at val
    have sg : |w.sign| = 1 := by cases w <;> norm_num [Wing.sign]
    simp only [v,add_sub_cancel_left,abs_mul,sg,one_mul,abs_neg,
      abs_of_nonneg (show 0 ≤ k by linarith only [hk.1]),abs_of_pos hu.1] at val
    exact val.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk.2 hu.1.le) (abs_nonneg _))
  let cost := E*h*(r^2+6*h*u*|W|)
  have val (l) (hl : l ∈ I) :
      |(inc l).1-w.sign*h*criticalFast J ψ (x,0) (v 0)| ≤ cost ∧
      |(inc l).2-w.sign*h*m| ≤ cost := by
    have fr := raw.step (x,l) hx hl (v l) (budget l hl)
    have time : |w.sign*h| = h := by cases w <;> simp [Wing.sign,abs_of_pos hp]
    have nz : w.sign ≠ 0 := by cases w <;> norm_num [Wing.sign]
    have speed : criticalFast J ψ (x,l) (v l) = criticalFast J ψ (x,0) (v 0) :=
      (ref.fast x l W hx xn).trans (ref.fast x 0 W hx xn).symm
    have vc : E*h*(r^2+h*|m|) ≤ cost := by
      dsimp only [cost]; nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left damp hp.le) (mul_nonneg ep hp.le)]
    have fx := fr.fast
    change |(X (s l)-x)/(w.sign*h*r^2)-criticalFast J ψ (x,l) (v l)| ≤ _ at fx
    rw [rate_eq l,speed] at fx
    constructor
    · change |(X (s l)-x)/r^2-w.sign*h*criticalFast J ψ (x,0) (v 0)| ≤ _
      rw [show (X (s l)-x)/r^2-w.sign*h*criticalFast J ψ (x,0) (v 0) =
        (w.sign*h)*((X (s l)-x)/(w.sign*h*r^2)-criticalFast J ψ (x,0) (v 0)) by
        field_simp [nz,hp.ne',rp.ne'],abs_mul,time]
      exact (mul_le_mul_of_nonneg_left fx hp.le).trans (by linarith only [vc] : _ ≤ cost)
    · have bnd := fr.normal
      rw [rate_eq l] at bnd
      exact bnd.trans vc
  let P := 1+3*M
  have pp : 0 < P := by dsimp [P]; positivity
  have ab : |α| ≤ 3*M := by
    have h1 := ref.height x 1 hx xn; have h0 := ref.height x 0 hx xn
    norm_num at h1 h0
    exact (abs_sub ..).trans (by linarith only [h1,h0])
  let b₀ := P⁻¹ • b
  have bn : ‖b₀‖ ≤ 1 := by
    rw [show ‖b₀‖ = |P⁻¹| *‖b‖ from norm_smul ..,abs_of_pos (inv_pos.mpr pp),← div_eq_inv_mul,div_le_one pp]
    exact norm_prod_le_iff.mpr ⟨by change ‖((0,1):Plane)‖ ≤ _; norm_num [Prod.norm_def,P]; linarith,
      ab.trans (by dsimp [P]; linarith)⟩
  have b₁ : b₀.1.1 = 0 := by change P⁻¹*0 = 0; ring
  have restore : b = P • b₀ := by simp [b₀,smul_smul,pp.ne']
  have scale (g : Plane × ℝ → ℝ) (z : Plane × ℝ) :
      |secondVariation g z b b| = P^2*|secondVariation g z b₀ b₀| := by
    conv_lhs => rw [restore]
    simp only [SecondVariation.apply_eq,map_smul,smul_apply,smul_eq_mul,abs_mul,abs_of_pos pp]
    ring
  let bound := E*h*r^2*P^2
  have sec (g : Plane × ℝ → ℝ) (l) (smooth : ContDiffAt ℝ 2 g (s l)) :
      HasDerivAt (fun l => fderiv ℝ g (s l) b) (secondVariation g (s l) b b) l := by
    rw [SecondVariation.apply_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp_hasDerivAt l
      (((smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt l (ds l))
  have Bp : 0 ≤ bound := by dsimp [bound]; positivity
  refine ⟨((xD L hL).prodMk (vD L hL)).differentiableAt,?_,?_⟩
  · apply chord_bound width hL Bp (fun l hl => (val l hl).1) dx xD
    intro l hl
    refine ⟨_,(sec X l (rawJ l hl).base_regular).div_const (r^2),?_⟩
    have bnd := ((rawJ l hl).bounds b₀ b₀ bn bn b₁).1
    rw [b₁,abs_zero,zero_add] at bnd
    change |secondVariation X (s l) b b/r^2| ≤ _
    rw [abs_div,abs_of_pos (sq_pos_of_pos rp),div_le_iff₀ (sq_pos_of_pos rp),scale]
    dsimp only [bound]
    nlinarith only [mul_le_mul_of_nonneg_left bnd (sq_nonneg P)]
  · apply chord_bound width hL Bp (fun l hl => (val l hl).2) dv vD
    intro l hl
    refine ⟨_,(sec V l (rawJ l hl).normal_regular).sub_const α,?_⟩
    have bnd := ((rawJ l hl).bounds b₀ b₀ bn bn b₁).2
    rw [b₁,abs_zero,zero_add] at bnd
    rw [scale]; dsimp only [bound]
    nlinarith only [mul_le_mul_of_nonneg_left bnd (sq_nonneg P)]

def forcingConstant (E M Δ : ℝ) := 12*E/Δ+E*(1+3*M)^2*Δ

/-- Fixed-x, fixed-W forcing supplied by the actual selected stage ball. -/
def ForcingOnTube (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform) (w : Wing)
    (d r h L F : ℝ) : Prop :=
  ∀ u ∈ Ioc 0 U.δ, ∀ W : ℝ, |W| ≤ 1/64 →
    let I := Icc U.Llo U.Lhi
    let inc := centeredIncrement T J φ w d (r^2) h (outward w*u) W
    let B := F*h*(r^2+h*u*|W|)
    |derivWithin (fun l => (inc l).1) I L| ≤ B ∧ |derivWithin (fun l => (inc l).2) I L| ≤ B

/-- The same one-step estimates on the smaller selected physical branch.
The chord fixes the launch x and incoming W for every L, including both
faces. The two outputs are increments before regraphing at a fixed target. -/
theorem actual_centered_forcing {a d δ r h A E M W L u force : ℝ}
    (raw : RawJets T J ψ (CollarDetuning.referenceBox U δ a) w a r h A E)
    (ref : InnerReference.Bounds J ψ δ M)
    (valid : U.valid)
    (region : U.stageRegion = ball 0 d) (da : d ≤ a) (room : U.δ ≤ δ)
    (agree : ∀ x, |x| < 2*U.δ → φ x = ψ x)
    (tube : ∀ l ∈ Icc U.Llo U.Lhi, PhysicalTube T J φ U w d r h l force)
    (rp : 0 < r) (hp : 0 < h) (ep : 0 ≤ E) (mp : 0 ≤ M) (travel : 3*(h*r^2) ≤ U.δ)
    (hu : u ∈ Ioc 0 U.δ) (hW : |W| ≤ 1/64) (hL : L ∈ Icc U.Llo U.Lhi)
    (budget : ∀ l ∈ Icc U.Llo U.Lhi, |collarGamma J ψ (outward w*u,l)+W| ≤ A+1) :
    let I := Icc U.Llo U.Lhi
    let inc := centeredIncrement T J φ w d (r^2) h (outward w*u) W
    let B := forcingConstant E M (U.Lhi-U.Llo)*h*(r^2+h*u*|W|)
    |derivWithin (fun l => (inc l).1) I L| ≤ B ∧ |derivWithin (fun l => (inc l).2) I L| ≤ B := by
  let x := outward w*u
  let big := CollarDetuning.referenceBox U δ a
  let I := Icc U.Llo U.Lhi
  let f := centeredIncrement T J φ w d (r^2) h x W
  let g := centeredIncrement T J ψ w a (r^2) h x W
  have dp := valid.1
  have ax : |x| = u := by simp [x,abs_mul,sign_abs,abs_of_pos hu.1]
  have xx : |x| < 2*U.δ := ax.trans_lt (by linarith only [hu.2,dp])
  have deriv_eq : deriv φ x = deriv ψ x := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds xx] with v hv using agree v hv
  have gamma (l) : collarGamma J φ (x,l) = collarGamma J ψ (x,l) := by
    simp only [collarGamma,agree x xx,deriv_eq]
  have same (l) (hl : l ∈ I) : f l = g l := by
    let v := collarGamma J φ (x,l)+W
    let z := (x,l)
    let p := chartInput φ (r^2) v z
    let y := advance T J d (r^2) h l w p
    have source : radius w p = u := radius_base w l u
    have excess_eq : excess J φ (r^2) l p = W := by
      change (φ x+r^2*v-φ x)/r^2-collarGamma J φ (x,l) = W
      dsimp only [v]; field_simp [rp.ne']; ring
    have cell := tube l hl p (source ▸ hu) (excess_eq ▸ hW)
    have rect : z ∈ chartRectangle big := ⟨abs_le.mp (ax.trans_le (by change u ≤ 5*δ/2; linarith only [hu.1,hu.2,room])),
      ⟨by change U.Llo-1 ≤ l; linarith only [hl.1],by change l ≤ U.Lhi+1; linarith only [hl.2]⟩⟩
    have br := branch_mono (region ▸ ball_subset_ball da) ((cell.physical y).mpr rfl)
    have srcEq : p = chartInput ψ (r^2) v z := Prod.ext rfl (by simp only [p,z,chartInput,liftHeight,agree x xx])
    change branch _ _ _ _ _ p y at br
    rw [srcEq] at br
    have vb : |v| ≤ A+1 := by simpa only [v,gamma] using budget l hl
    have rawEq := (raw.physical z rect v vb y).mp br
    have drift := cell.drift
    rw [source] at drift
    have ty : |y.1| < 2*U.δ := by
      have eq : |y.1| = |radius w y| := by simp [OverlapOrbit.radius,abs_mul,sign_abs]
      rw [eq]; apply abs_lt.mpr; constructor <;>
        linarith only [drift.1,drift.2,travel,hu.1,hu.2,dp,mul_nonneg hp.le (sq_nonneg r)]
    have rawV : collarGamma J ψ (x,l)+W = v := by rw [← gamma]
    dsimp only [f,g,centeredIncrement]; rw [rawV]
    change ((y.1-x)/r^2,dividedHeight φ (r^2) y-v) =
      (((rawOutput T J ψ w a (r^2) h (z,v)).1-x)/r^2,dividedHeight ψ (r^2) (rawOutput T J ψ w a (r^2) h (z,v))-v)
    rw [← rawEq]; simp only [dividedHeight,agree _ ty]
  obtain ⟨reg,cx,cv⟩ := raw_centered_forcing raw ref valid.2.1 rp hp ep mp ⟨hu.1,hu.2.trans room⟩ hL budget
  have eq : f =ᶠ[𝓝[I] L] g := by filter_upwards [self_mem_nhdsWithin] with l hl using same l hl
  have uni := uniqueDiffOn_Icc valid.2.1 L hL
  have wx : derivWithin (fun l => (f l).1) I L = deriv (fun l => (g l).1) L :=
    ((eq.fun_comp Prod.fst).derivWithin_eq_of_mem hL).trans (reg.fst.derivWithin uni)
  have wv : derivWithin (fun l => (f l).2) I L = deriv (fun l => (g l).2) L :=
    ((eq.fun_comp Prod.snd).derivWithin_eq_of_mem hL).trans (reg.snd.derivWithin uni)
  let Δ := U.Lhi-U.Llo
  have width : 0 < Δ := sub_pos.mpr valid.2.1
  have cost : 2*(E*h*(r^2+6*h*u*|W|))/Δ + E*h*r^2*(1+3*M)^2*Δ ≤
      forcingConstant E M Δ*h*(r^2+h*u*|W|) := by
    have one : r^2+6*h*u*|W| ≤ 6*(r^2+h*u*|W|) := by linarith only [sq_nonneg r]
    have two : r^2 ≤ r^2+h*u*|W| := le_add_of_nonneg_right (mul_nonneg (mul_nonneg hp.le hu.1.le) (abs_nonneg _))
    calc
      _ ≤ 2*(E*h*(6*(r^2+h*u*|W|)))/Δ + E*h*(r^2+h*u*|W|)*(1+3*M)^2*Δ := by
        apply add_le_add
        · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left one (mul_nonneg ep hp.le)) (by norm_num)) width.le
        · gcongr
      _ = _ := by unfold forcingConstant; ring
  exact ⟨wx ▸ cx.trans cost,wv ▸ cv.trans cost⟩

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
