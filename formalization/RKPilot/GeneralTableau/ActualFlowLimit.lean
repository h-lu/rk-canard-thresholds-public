module
public import RKPilot.GeneralTableau.FlowGluedReading
import all RKPilot.GeneralTableau.Collar

/-! Obtain exact continuous inner wings by closing the true stopped RK
interface at step zero. The fold radius is strictly positive throughout
this limit. All approximating graphs can be chosen independently at the
positive steps, and no matched continuous/numerical rule is used. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open ActualGluedWingReadback
open scoped Topology ContDiff
noncomputable section

/-- A genuine spatial graph of the original field, in inner abscissa
coordinates on the closed interval from zero to the inner collar face.
The two detuning assertions are for its actual common-section height.
The centered derivative is Lipschitz; this does not assert C² regularity. -/
structure InnerFlowWing {ρ : Radii} (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform)
    (w : Wing) (d r K B Bₗₗ : ℝ) (Y : Plane → ℝ) : Prop where
  regular : ContDiffOn ℝ 1 Y (innerDomain U r)
  room : ∀ p ∈ innerDomain U r, ‖innerPoint w r Y p‖ ≤ d/2
  tangent : ∀ p ∈ innerDomain U r,
    let V := vector J (r^2) (r^2*p.2) (innerPoint w r Y p)
    V.1 ∈ Icc (r^2/8) (3*r^2) ∧
      fderivWithin ℝ Y (innerDomain U r) p (1,0)*V.1 = (outward w*r)*V.2
  centered_regular : ContDiffOn ℝ 1 (centeredHeight J φ w r Y) (innerDomain U r)
  centered_lip : ∀ p ∈ innerDomain U r, ∀ q ∈ innerDomain U r,
    let D := innerDomain U r
    let W := centeredHeight J φ w r Y
    ‖fderivWithin ℝ W D q-fderivWithin ℝ W D p‖ ≤ K*‖q-p‖
  section_bound : ∀ L ∈ Icc U.Llo U.Lhi,
    |fderivWithin ℝ Y (innerDomain U r) (0,L) (0,1)| ≤ B*r^3
  section_lip : ∀ l ∈ Icc U.Llo U.Lhi, ∀ L ∈ Icc U.Llo U.Lhi,
    let D := innerDomain U r
    |fderivWithin ℝ Y D (0,L) (0,1)-fderivWithin ℝ Y D (0,l) (0,1)| ≤ Bₗₗ*r^3*|L-l|

/-- A zero-step limit retains both the selected height and its genuine
joint first derivative at every fixed target of the closed rectangle. -/
structure JetLimit (u : Ultrafilter ℕ) (U : Uniform) (r : ℝ)
    (f : ℕ → Plane → ℝ) (Y : Plane → ℝ) : Prop where
  value : ∀ p ∈ innerDomain U r,
    Tendsto (fun i => f i p) (u : Filter ℕ) (𝓝 (Y p))
  derivative : ∀ p ∈ innerDomain U r,
    Tendsto (fun i => fderivWithin ℝ (f i) (innerDomain U r) p)
      (u : Filter ℕ) (𝓝 (fderivWithin ℝ Y (innerDomain U r) p))

private theorem affine_reconstruction {s : Set Plane} {Y₀ W₀ W : Plane → ℝ} {ν : ℝ}
    (uni : UniqueDiffOn ℝ s) {p : Plane} (hp : p ∈ s)
    (reg0 : DifferentiableWithinAt ℝ Y₀ s p)
    (rw0 : DifferentiableWithinAt ℝ W₀ s p) (rw : DifferentiableWithinAt ℝ W s p) :
    fderivWithin ℝ (fun b => Y₀ b+ν*(W b-W₀ b)) s p =
      fderivWithin ℝ Y₀ s p+ν • (fderivWithin ℝ W s p-fderivWithin ℝ W₀ s p) := by
  exact (reg0.hasFDerivWithinAt.add ((rw.hasFDerivWithinAt.sub rw0.hasFDerivWithinAt).const_smul ν)
    ).fderivWithin (uni p hp)

private theorem reconstruction_lip {s : Set Plane} {Y₀ W₀ W : Plane → ℝ}
    {K₀ K ν : ℝ} (vp : 0 ≤ ν) (uni : UniqueDiffOn ℝ s)
    (reg0 : DifferentiableOn ℝ Y₀ s) (rw0 : DifferentiableOn ℝ W₀ s) (rw : DifferentiableOn ℝ W s)
    (base : ∀ p ∈ s, ∀ q ∈ s,
      ‖fderivWithin ℝ Y₀ s q-fderivWithin ℝ Y₀ s p‖ ≤ K₀*‖q-p‖)
    (old : ∀ p ∈ s, ∀ q ∈ s,
      ‖fderivWithin ℝ W₀ s q-fderivWithin ℝ W₀ s p‖ ≤ K*‖q-p‖)
    (new : ∀ p ∈ s, ∀ q ∈ s,
      ‖fderivWithin ℝ W s q-fderivWithin ℝ W s p‖ ≤ K*‖q-p‖) :
    ∀ p ∈ s, ∀ q ∈ s,
      ‖fderivWithin ℝ (fun b => Y₀ b+ν*(W b-W₀ b)) s q-
        fderivWithin ℝ (fun b => Y₀ b+ν*(W b-W₀ b)) s p‖ ≤ (K₀+2*ν*K)*‖q-p‖ := by
  intro p hp q hq
  rw [affine_reconstruction uni hp (reg0 p hp) (rw0 p hp) (rw p hp),
    affine_reconstruction uni hq (reg0 q hq) (rw0 q hq) (rw q hq)]
  let A := fderivWithin ℝ Y₀ s q-fderivWithin ℝ Y₀ s p
  let B := fderivWithin ℝ W s q-fderivWithin ℝ W s p
  let C := fderivWithin ℝ W₀ s q-fderivWithin ℝ W₀ s p
  have eq : fderivWithin ℝ Y₀ s q+ν • (fderivWithin ℝ W s q-fderivWithin ℝ W₀ s q)-
      (fderivWithin ℝ Y₀ s p+ν • (fderivWithin ℝ W s p-fderivWithin ℝ W₀ s p)) = A+ν • (B-C) := by
    dsimp [A,B,C]; module
  rw [eq]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg vp]
  have b := (norm_sub_le B C).trans (add_le_add (new p hp q hq) (old p hp q hq))
  dsimp only [A]
  nlinarith only [base p hp q hq,mul_le_mul_of_nonneg_left b vp]

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
  {d r C ℓ B Bₗₗ Bₘ Bᵥ KΓ T₀ Kf : ℝ}
  {h : ℕ → ℝ} {S : ℕ → Wing → Plane → ℝ} {e : ℕ → Wing → Plane ≃ₜ Plane}
  {a : ℕ → Wing → ℝ → ℝ} {N : ℕ → Wing → ℝ → ℕ} {y : ℕ → Wing → ℝ → ℝ}

set_option maxHeartbeats 1100000 in
/-- This uses the *actual* two-way stages at the first edge from each
fixed target. Only local consistency is needed after the compactness
argument. The cutoff-completed vector fields never enter the limit law. -/
theorem limit_of_glued_wing (u : Ultrafilter ℕ) (w : Wing)
    (valid : U.valid) (region : U.stageRegion = ball 0 d) (dp : 0 < d) (rp : 0 < r)
    (hpos : ∀ i, 0 < h i) (hlim : Tendsto h (u : Filter ℕ) (𝓝 0))
    (Kp : 0 ≤ Bᵥ*r+KΓ*r^2+Bₗₗ*r+2*(Bₘ*r))
    (T1 : 1 ≤ T₀) (K1 : 1 ≤ Kf) (ord : orderTwo T)
    (rows : A06.RowBound T.1 T₀) (inv : A06.RowBound (inverseTable T).1 T₀)
    (wt : ∑ i, |T.2.1 i| ≤ T₀)
    (bound : ∀ L ∈ Icc U.Llo U.Lhi, ∀ p, ‖p‖ ≤ d → ‖vector J (r^2) (r^2*L) p‖ ≤ Kf)
    (field : ∀ L ∈ Icc U.Llo U.Lhi, ∀ p q, ‖p‖ ≤ d → ‖q‖ ≤ d →
      ‖vector J (r^2) (r^2*L) p-vector J (r^2) (r^2*L) q‖ ≤ Kf*‖p-q‖)
    (g : ∀ i, GluedWing T J φ U w d r (h i) C ℓ B Bₗₗ Bₘ Bᵥ KΓ (S i w) (e i w) (a i w) (N i w) (y i w)) :
    ∃ Y : Plane → ℝ,
      InnerFlowWing J φ U w d r (Bᵥ*r+KΓ*r^2+Bₗₗ*r+2*(Bₘ*r)) B Bₗₗ Y ∧
      JetLimit u U r (fun i => innerHeight (gluedSelection T J φ U d r (h i) (S i) (a i) (N i)) U w r) Y ∧
      JetLimit u U r (fun i => centeredHeight J φ w r
        (innerHeight (gluedSelection T J φ U d r (h i) (S i) (a i) (N i)) U w r))
        (centeredHeight J φ w r Y) := by
  let D := innerDomain U r
  let I := Icc U.Llo U.Lhi
  let K := Bᵥ*r+KΓ*r^2+Bₗₗ*r+2*(Bₘ*r)
  let M := fun i => gluedSelection T J φ U d r (h i) (S i) (a i) (N i)
  let f := fun i => innerHeight (M i) U w r
  let W := fun i => centeredHeight J φ w r (f i)
  let df := fun i => fderivWithin ℝ (f i) D
  let dw := fun i => fderivWithin ℝ (W i) D
  have uni := innerDomain_unique valid rp
  have conv := innerDomain_convex U r
  have com := innerDomain_compact U r
  have cap : 0 < U.δ/(2*r) := div_pos valid.1 (by positivity)
  have reg i : ContDiffOn ℝ 2 (f i) D := innerHeight_regular w (g i) valid rp
  have hess i : ContDiffOn ℝ 2 (W i) D ∧ ∀ p ∈ D, ‖iteratedFDerivWithin ℝ 2 (W i) D p‖ ≤ K :=
    centeredHeight_hessian w (g i) valid rp
  have wlip (i : ℕ) := derivative_lipschitz conv uni (hess i).1 (hess i).2
  have actual (i : ℕ) (p : Plane) (hp : p ∈ D) := outward_edge w rp
    (fun L hl v hv => by obtain ⟨k,_,z,c⟩ := paper_stopped_chain w (g i) valid rp hl hv; exact ⟨k,z,c⟩) hp
  have actualRoom (i : ℕ) (p : Plane) (hp : p ∈ D) : ‖innerPoint w r (f i) p‖ ≤ d/2 :=
    (actual i p hp).1
  have bd (i : ℕ) (p : Plane) (hp : p ∈ D) : |f i p| ≤ d/2 :=
    (norm_snd_le _).trans (actualRoom i p hp)
  have iden (i : ℕ) : f i = fun p => f 0 p+r^2*(W i p-W 0 p) := by
    funext p
    simp only [W,centeredHeight]
    field_simp [rp.ne']; ring
  obtain ⟨M₀,m₀⟩ := com.bddAbove_image (f := fun p => |W 0 p|) ((hess 0).1.continuousOn.abs)
  let b₀ := |M₀|+d/r^2
  have bpos : 0 ≤ b₀ := by dsimp [b₀]; positivity
  have valueW (i : ℕ) (p : Plane) (hp : p ∈ D) : |W i p| ≤ b₀ := by
    have Eq : W i p = W 0 p+(f i p-f 0 p)/r^2 := by
      simp only [W,centeredHeight]; ring
    rw [Eq]
    have m := (m₀ (mem_image_of_mem (fun p => |W 0 p|) hp)).trans (le_abs_self M₀)
    have b := (abs_sub (f i p) (f 0 p)).trans (by linarith only [bd i p hp,bd 0 p hp] : _ ≤ d)
    exact (abs_add_le ..).trans (by
      rw [abs_div,abs_of_nonneg (sq_nonneg r)]
      exact add_le_add m (div_le_div_of_nonneg_right b (sq_nonneg r)))
  obtain ⟨Wlim,E,lim,Elip⟩ := closed_rectangle_limit u cap valid.2.1 bpos Kp valueW
    (fun i p hp => (((hess i).1 p hp).differentiableWithinAt (by norm_num)).hasFDerivWithinAt) wlip
  have Eeq (p : Plane) (hp : p ∈ D) : fderivWithin ℝ Wlim D p = E p := ((lim p hp).2.2.1).fderivWithin (uni p hp)
  have Wreg := regular_of_jet uni Kp (fun p hp => (lim p hp).2.2.1) Elip
  have Wl : JetLimit u U r W Wlim :=
    ⟨fun p hp => (lim p hp).1,fun p hp => by rw [Eeq p hp]; exact (lim p hp).2.1⟩
  let Y := fun p : Plane => f 0 p+r^2*(Wlim p-W 0 p)
  have Yreg : ContDiffOn ℝ 1 Y D := ((reg 0).of_le (by norm_num)).add
    (contDiffOn_const.mul (Wreg.sub ((hess 0).1.of_le (by norm_num))))
  have back : centeredHeight J φ w r Y = Wlim := by
    funext p; simp only [centeredHeight,Y,W]; field_simp [rp.ne']; ring
  have dy (p : Plane) (hp : p ∈ D) :
      fderivWithin ℝ Y D p = df 0 p+r^2 • (E p-dw 0 p) := by
    rw [← Eeq p hp]
    exact affine_reconstruction uni hp ((reg 0).differentiableOn (by norm_num) p hp)
      ((hess 0).1.differentiableOn (by norm_num) p hp) (Wreg.differentiableOn (by norm_num) p hp)
  have dfi (i : ℕ) (p : Plane) (hp : p ∈ D) :
      df i p = df 0 p+r^2 • (dw i p-dw 0 p) := by
    change fderivWithin ℝ (f i) D p = _
    rw [iden i]
    exact affine_reconstruction uni hp ((reg 0).differentiableOn (by norm_num) p hp)
      ((hess 0).1.differentiableOn (by norm_num) p hp) ((hess i).1.differentiableOn (by norm_num) p hp)
  have Yl : JetLimit u U r f Y := by
    constructor
    · intro p hp
      have t := (tendsto_const_nhds (x := f 0 p)).add
        (((lim p hp).1.sub_const (W 0 p)).const_mul (r^2))
      exact t.congr' (Eventually.of_forall fun i => (congrFun (iden i) p).symm)
    · intro p hp
      rw [dy p hp]
      have t := (tendsto_const_nhds (x := df 0 p)).add
        (((lim p hp).2.1.sub_const (dw 0 p)).const_smul (r^2))
      exact t.congr' (Eventually.of_forall fun i => (dfi i p hp).symm)
  obtain ⟨K₀,bK₀⟩ := com.bddAbove_image
    (f := fun p => ‖iteratedFDerivWithin ℝ 2 (f 0) D p‖)
    (((reg 0).continuousOn_iteratedFDerivWithin (by norm_num) uni).norm)
  have baseLip := derivative_lipschitz conv uni (reg 0) (K := |K₀|)
    (fun p hp => (bK₀ (mem_image_of_mem (fun p => ‖iteratedFDerivWithin ℝ 2 (f 0) D p‖) hp)).trans (le_abs_self K₀))
  let K₂ := |K₀|+2*r^2*K
  have K₂p : 0 ≤ K₂ := by dsimp [K₂]; positivity
  have fLip (i : ℕ) : ∀ p ∈ D, ∀ q ∈ D, ‖df i q-df i p‖ ≤ K₂*‖q-p‖ := by
    change ∀ p ∈ D, ∀ q ∈ D, ‖fderivWithin ℝ (f i) D q-fderivWithin ℝ (f i) D p‖ ≤ _
    rw [iden i]
    exact reconstruction_lip (sq_nonneg r) uni ((reg 0).differentiableOn (by norm_num))
      ((hess 0).1.differentiableOn (by norm_num)) ((hess i).1.differentiableOn (by norm_num))
      baseLip (wlip 0) (wlip i)
  have room (p : Plane) (hp : p ∈ D) : ‖innerPoint w r Y p‖ ≤ d/2 :=
    le_of_tendsto ((tendsto_const_nhds.prodMk_nhds (Yl.value p hp)).norm)
      (Eventually.of_forall fun i => actualRoom i p hp)
  have vcont (L : ℝ) (hl : L ∈ I) :
      ContinuousOn (vector J (r^2) (r^2*L)) (closedBall (0:Plane) d) := by
    apply (LipschitzOnWith.of_dist_le_mul (K := ⟨Kf,by linarith⟩)
      (f := vector J (r^2) (r^2*L)) (s := closedBall 0 d) ?_).continuousOn
    intro p hp q hq
    rw [dist_eq_norm,dist_eq_norm]
    exact field L hl p q (by simpa using hp) (by simpa using hq)
  have law (p : Plane) (hp : p ∈ D) (strict : p.1 < U.δ/(2*r)) :
      let V := vector J (r^2) (r^2*p.2) (innerPoint w r Y p)
      V.1 ∈ Icc (r^2/8) (3*r^2) ∧ fderivWithin ℝ Y D p (1,0)*V.1 = (outward w*r)*V.2 := by
    let V := vector J (r^2) (r^2*p.2)
    let σ := outward w
    let E₀ := 2*T₀^2*Kf^2
    have ep : 0 ≤ E₀ := by dsimp [E₀]; positivity
    have sg : |σ| = 1 := by cases w <;> norm_num [σ,outward]
    have pL : Tendsto (fun i => innerPoint w r (f i) p) (u : Filter ℕ) (𝓝 (innerPoint w r Y p)) :=
      tendsto_const_nhds.prodMk_nhds (Yl.value p hp)
    have mem (i : ℕ) : innerPoint w r (f i) p ∈ closedBall (0:Plane) d := by
      rw [mem_closedBall,dist_zero_right]; linarith only [actualRoom i p hp,dp]
    have limV := ((vcont p.2 hp.2 _ (by rw [mem_closedBall,dist_zero_right]; linarith only [room p hp,dp])).tendsto
      ).comp (tendsto_nhdsWithin_iff.mpr ⟨pL,Eventually.of_forall mem⟩)
    have limD := ((ContinuousLinearMap.apply ℝ ℝ (1,0)).continuous.tendsto _).comp (Yl.derivative p hp)
    obtain ⟨row,back,weights,order⟩ := oriented_bounds T w ord rows inv wt
    have small : ∀ᶠ i in (u : Filter ℕ), h i*T₀*Kf < 1/2 := by
      have t : Tendsto (fun i => h i*T₀*Kf) (u : Filter ℕ) (𝓝 0) := by
        simpa only [zero_mul] using (hlim.mul_const T₀).mul_const Kf
      exact t.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
    have near : ∀ᶠ i in (u : Filter ℕ), p.1+3*(h i*r) < U.δ/(2*r) :=
      ((hlim.mul_const r).const_mul 3 |>.const_add p.1).eventually
        (by simpa using (gt_mem_nhds strict))
    refine tangent_limit rp ep K₂p sg hlim ((continuous_fst.tendsto _).comp limV)
      ((continuous_snd.tendsto _).comp limV) limD ?_
    filter_upwards [small,near] with i sm ne
    obtain ⟨pn,z',mesh,br⟩ := actual i p hp
    change branch (inverseTable (oriented T w)) V U.stageRegion σ (h i)
      (innerPoint w r (f i) p) (innerPoint w r (f i) (z',p.2)) at br
    have qp : (z',p.2) ∈ D := ⟨⟨by linarith only [mesh.1,hp.1.1,mul_pos (hpos i) rp],
      by linarith only [mesh.2,ne]⟩,hp.2⟩
    have error := continued_endpoint_error (region ▸ br) (hpos i).le back weights order.2.1
      (by linarith : 0 ≤ Kf) (by simpa [abs_mul,sg,abs_of_pos (hpos i)] using sm.le) (field p.2 hp.2)
    have err : ‖innerPoint w r (f i) (z',p.2)-innerPoint w r (f i) p-(σ*h i) • V (innerPoint w r (f i) p)‖
        ≤ E₀*(h i)^2 := by
      have ss : (σ*h i)^2 = (h i)^2 := by rw [← sq_abs,abs_mul,sg,one_mul,sq_abs]
      rw [ss] at error
      have b := mul_le_mul_of_nonneg_left (bound p.2 hp.2 _ (by simpa using mem i))
        (show 0 ≤ 2*T₀^2*Kf*(h i)^2 by positivity)
      exact error.trans (by dsimp [E₀]; nlinarith only [b])
    have hor := (norm_fst_le _).trans err
    have vert := (norm_snd_le _).trans err
    refine ⟨hpos i,z'-p.1,f i (z',p.2)-f i p,mesh,?_,?_,?_⟩
    · change |σ*(r*z')-σ*(r*p.1)-σ*h i*(V (innerPoint w r (f i) p)).1| ≤ _ at hor
      change |σ*r*(z'-p.1)-σ*h i*(V (innerPoint w r (f i) p)).1| ≤ _
      rw [show σ*(r*z')-σ*(r*p.1) = σ*r*(z'-p.1) by ring] at hor
      exact hor
    · exact vert
    · have b := quadratic_remainder conv K₂p (fun q hq => (((reg i) q hq).differentiableWithinAt (by norm_num)).hasFDerivWithinAt)
        (fLip i) hp qp
      have eq : (z',p.2)-p = (z'-p.1) • ((1,0):Plane) := by ext <;> simp
      rw [eq,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,show ‖((1,0):Plane)‖ = 1 by norm_num [Prod.norm_def],mul_one,Real.norm_eq_abs,sq_abs] at b
      exact b
  have closedLaw (p : Plane) (hp : p ∈ D) :
      let V := vector J (r^2) (r^2*p.2) (innerPoint w r Y p)
      V.1 ∈ Icc (r^2/8) (3*r^2) ∧ fderivWithin ℝ Y D p (1,0)*V.1 = (outward w*r)*V.2 := by
    let t := U.δ/(2*r)
    let I₀ := Icc 0 t
    let v := fun z : ℝ => vector J (r^2) (r^2*p.2) (innerPoint w r Y (z,p.2))
    let k := fun z : ℝ => fderivWithin ℝ Y D (z,p.2) (1,0)* (v z).1-(outward w*r)*(v z).2
    have zD : MapsTo (fun z : ℝ => (z,p.2)) I₀ D := fun z hz => ⟨hz,hp.2⟩
    have line : ContinuousOn (fun z : ℝ => (z,p.2)) I₀ := by fun_prop
    have pointCont : ContinuousOn (fun z : ℝ => innerPoint w r Y (z,p.2)) I₀ :=
      (by
        unfold innerPoint
        exact (show ContinuousOn (fun z : ℝ => outward w*(r*z)) I₀ by fun_prop).prodMk
          (Yreg.continuousOn.comp line zD))
    have vC : ContinuousOn v I₀ := (vcont p.2 hp.2).comp pointCont fun z hz => by
      rw [mem_closedBall,dist_zero_right]; linarith only [room (z,p.2) (zD hz),dp]
    have dC := (Yreg.continuousOn_fderivWithin uni (by norm_num)).comp line zD
    have kC : ContinuousOn k I₀ :=
      ((dC.clm_apply continuousOn_const).mul vC.fst).sub (continuousOn_const.mul vC.snd)
    have sub : Ico 0 t ⊆ I₀ := fun _ hz => ⟨hz.1,hz.2.le⟩
    have nb : (𝓝[Ico 0 t] p.1).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ico (show (0:ℝ) ≠ t from cap.ne)]; exact hp.1)
    have vl := (vC p.1 hp.1).mono sub
    have kl := (kC p.1 hp.1).mono sub
    have eqs : ∀ᶠ z in 𝓝[Ico 0 t] p.1, (v z).1 ∈ Icc (r^2/8) (3*r^2) ∧ k z = 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have b := law (z,p.2) (zD (sub hz)) hz.2
      exact ⟨b.1,sub_eq_zero.mpr b.2⟩
    exact ⟨isClosed_Icc.mem_of_tendsto ((continuous_fst.tendsto _).comp vl) (eqs.mono fun _ hz => hz.1),
      sub_eq_zero.mp (tendsto_nhds_unique kl (tendsto_const_nhds.congr' (eqs.mono fun _ hz => hz.2.symm)))⟩
  have sectionConv (L : ℝ) (hl : L ∈ I) :
      Tendsto (fun i => derivWithin (y i w) I L) (u : Filter ℕ) (𝓝 (fderivWithin ℝ Y D (0,L) (0,1))) := by
    have t := ((ContinuousLinearMap.apply ℝ ℝ (0,1)).continuous.tendsto _).comp
      (Yl.derivative (0,L) ⟨⟨le_rfl,cap.le⟩,hl⟩)
    exact t.congr' (Eventually.of_forall fun i => section_detuning_column w (g i) valid rp hl)
  have first (L : ℝ) (hl : L ∈ I) :
      |fderivWithin ℝ Y D (0,L) (0,1)| ≤ B*r^3 :=
    le_of_tendsto (sectionConv L hl).abs
      (Eventually.of_forall fun i => ((g i).hessian.mixed.section_bounds L hl).1)
  have second (l : ℝ) (hl : l ∈ I) (L : ℝ) (hL : L ∈ I) :
      |fderivWithin ℝ Y D (0,L) (0,1)-fderivWithin ℝ Y D (0,l) (0,1)| ≤ Bₗₗ*r^3*|L-l| := by
    apply le_of_tendsto ((sectionConv L hL).sub (sectionConv l hl)).abs
    apply Eventually.of_forall
    intro i
    exact (convex_Icc ..).norm_image_sub_le_of_norm_derivWithin_le
      ((((g i).hessian.mixed.smooth).derivWithin (m := 1) (uniqueDiffOn_Icc valid.2.1) (by norm_num)).differentiableOn (by norm_num))
      (fun v hv => ((g i).hessian.mixed.section_bounds v hv).2.1) hl hL
  refine ⟨Y,⟨Yreg,room,closedLaw,back.symm ▸ Wreg,?_,first,second⟩,Yl,back.symm ▸ Wl⟩
  intro p hp q hq
  change ‖fderivWithin ℝ (centeredHeight J φ w r Y) D q-fderivWithin ℝ (centeredHeight J φ w r Y) D p‖ ≤ _
  rw [back,Eeq p hp,Eeq q hq]
  exact Elip p hp q hq

end
end RKPilot.SmallStep.CompactFold.FlowLimit
