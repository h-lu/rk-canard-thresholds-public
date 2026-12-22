module
public import RKPilot.GeneralTableau.ActualFlowLimit

/-! Quantitative information on the zero-step graph that survives taking
only first-jet limits. In particular the incoming detuning column has at
most linear growth in the inner abscissa, with the r³ scale for the
physical height. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning ReferenceJets
open ActualGluedWingReadback ActualDetuningReadback
open scoped Topology ContDiff
noncomputable section

/-- Secants on consecutive closed image arcs add without losses. The
identity of the physical endpoint, not a bound on a jump, is used. -/
theorem arc_stack_secant {p : ℕ → ℝ → Plane} {v : ℕ → ℝ → ℝ} {lo a C : ℝ} {N : ℕ}
    (s : ArcStack p lo a N) (_Cp : 0 ≤ C)
    (seam : ∀ i ≤ N, v (i+1) a = v i lo)
    (lip : ∀ i ≤ N+1, ∀ t ∈ Icc lo a, ∀ t' ∈ Icc lo a,
      |v i t-v i t'| ≤ C* |(p i t).1-(p i t').1|) :
    ∀ i ≤ N+1, ∀ j ≤ N+1, ∀ t ∈ Icc lo a, ∀ t' ∈ Icc lo a,
      |v i t-v j t'| ≤ C* |(p i t).1-(p j t').1| := by
  have ordered (i j : ℕ) (ij : i ≤ j) (hj : j ≤ N+1) :
      ∀ t ∈ Icc lo a, ∀ t' ∈ Icc lo a,
        |v i t-v j t'| ≤ C* |(p i t).1-(p j t').1| := by
    induction j,ij using Nat.le_induction with
    | base => exact lip i hj
    | succ j ij ih =>
      intro t ht t' ht'
      have il : (p j lo).1 ≤ (p i t).1 := by
        rcases eq_or_lt_of_le ij with eq|lt
        · subst j; exact (s.ordered i (by omega)).monotoneOn s.left_mem ht ht.1
        · exact s.separated lt (by omega) ht s.left_mem
      have jl : (p (j+1) t').1 ≤ (p j lo).1 := by
        have b := (s.ordered (j+1) hj).monotoneOn ht' s.right_mem ht'.2
        exact b.trans_eq (congrArg Prod.fst (s.seam j (by omega)))
      have sum := abs_sub_le (v i t) (v j lo) (v (j+1) t')
      have first := ih (by omega) t ht lo s.left_mem
      have b := lip (j+1) hj a s.right_mem t' ht'
      rw [seam j (by omega),show (p (j+1) a).1 = (p j lo).1 from congrArg Prod.fst (s.seam j (by omega))] at b
      rw [abs_of_nonneg (sub_nonneg.mpr il)] at first
      rw [abs_of_nonneg (sub_nonneg.mpr jl)] at b
      rw [abs_of_nonneg (sub_nonneg.mpr (jl.trans il))]
      linarith only [sum,first,b]
  intro i hi j hj t ht t' ht'
  rcases le_total i j with le|le
  · exact ordered i j le hj t ht t' ht'
  · rw [abs_sub_comm (v i t),abs_sub_comm (p i t).1]
    exact ordered j i le hi t' ht' t ht

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
  {d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ : ℝ} {S : Wing → Plane → ℝ} {e : Wing → Plane ≃ₜ Plane}
  {a : Wing → ℝ → ℝ} {N : Wing → ℝ → ℕ} {y : Wing → ℝ → ℝ}

def dividedReading (φ : ℝ → ℝ) (w : Wing) (r : ℝ) (Y : Plane → ℝ) (p : Plane) : ℝ :=
  (Y p-φ (outward w*(r*p.1)))/r^2

theorem glued_divided_secants (w : Wing)
    (g : GluedWing T J φ U w d r h C ℓ B Bₗₗ Bₘ Bᵥ KΓ (S w) (e w) (a w) (N w) (y w))
    (valid : U.valid) (rp : 0 < r) (Cp : 0 ≤ C)
    {L z z' : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) (hz : z ∈ Icc 0 (U.δ/(2*r))) (hz' : z' ∈ Icc 0 (U.δ/(2*r))) :
    let Y := innerHeight (gluedSelection T J φ U d r h S a N) U w r
    let v := dividedReading φ w r Y
    |v (z',L)-v (z,L)| ≤ C*r* |z'-z| := by
  let Y := innerHeight (gluedSelection T J φ U d r h S a N) U w r
  let v := dividedReading φ w r Y
  let f := g.hessian.mixed.family
  let p := fun i t => phaseImage T J φ w d r h (S w) i (t,L)
  let V := fun i t => dividedHeight φ (r^2) (point T J φ w d r h (S w) i (t,L))
  have st := f.stack rp hl
  have arc := f.arc L hl
  have lip (i : ℕ) (hi : i ≤ N w L+1) (t : ℝ) (ht : t ∈ Icc (3*U.δ/4) (a w L))
      (t' : ℝ) (ht' : t' ∈ Icc (3*U.δ/4) (a w L)) :
      |V i t-V i t'| ≤ C* |(p i t).1-(p i t').1| := by
    have b := arc.divided i hi t' ht' t ht
    change |V i t-V i t'| ≤ C*r* |(p i t).1/r-(p i t').1/r| at b
    rw [← sub_div,abs_div,abs_of_pos rp] at b
    exact b.trans_eq (by field_simp)
  have seam (i : ℕ) (hi : i ≤ N w L) : V (i+1) (a w L) = V i (3*U.δ/4) := by
    exact congrArg (dividedHeight φ (r^2)) (arc.seam i hi)
  have cap {z : ℝ} (hz : z ∈ Icc 0 (U.δ/(2*r))) : z ≤ a w L/r := by
    apply (le_div_iff₀ rp).mpr
    nlinarith only [(le_div_iff₀ (by positivity : 0 < 2*r)).mp hz.2,(g.launch_band L hl).1,valid.1]
  obtain ⟨i,hi,t,ht,hit⟩ := g.hessian.mixed.cover L hl z ⟨hz.1,cap hz⟩
  obtain ⟨j,hj,t',ht',hit'⟩ := g.hessian.mixed.cover L hl z' ⟨hz'.1,cap hz'⟩
  have read {i : ℕ} (hi : i ≤ N w L+1) {t : ℝ} (ht : t ∈ Icc (3*U.δ/4) (a w L)) {z : ℝ}
      (hit : (p i t).1/r = z) : v (z,L) = V i t := by
    have xy := g.readings L hl i hi t ht
    have u : r*z = radius w (point T J φ w d r h (S w) i (t,L)) := by
      change (p i t).1/r = z at hit
      change r*z = (p i t).1
      rw [← hit]; field_simp
    unfold v dividedReading Y V
    rw [innerHeight_glued]
    change (gluedHeight T J φ U w d r h (S w) (a w) (N w) (r*z,L)-φ (outward w*(r*z)))/r^2 =
      dividedHeight φ (r^2) (point T J φ w d r h (S w) i (t,L))
    rw [u, signed_distance]
    rw [show gluedHeight T J φ U w d r h (S w) (a w) (N w)
      (radius w (point T J φ w d r h (S w) i (t,L)),L) = (point T J φ w d r h (S w) i (t,L)).2 from (congrArg Prod.snd xy).symm]
    rfl
  change (p i t).1/r = z at hit
  change (p j t').1/r = z' at hit'
  have vi : (p i t).1 = r*z := by rw [← hit]; field_simp
  have vj : (p j t').1 = r*z' := by rw [← hit']; field_simp
  change |v (z',L)-v (z,L)| ≤ _
  rw [read hi ht hit,read hj ht' hit']
  have b := arc_stack_secant st Cp seam lip j hj i hi t' ht' t ht
  rw [vi,vj,← mul_sub,abs_mul,abs_of_pos rp] at b
  exact b.trans_eq (by ring)

theorem limit_divided_secants {u : Ultrafilter ℕ} {f : ℕ → Plane → ℝ} {Y : Plane → ℝ} {w : Wing}
    (Lmt : JetLimit u U r f Y)
    (sec : ∀ i, ∀ L ∈ Icc U.Llo U.Lhi, ∀ z ∈ Icc 0 (U.δ/(2*r)), ∀ z' ∈ Icc 0 (U.δ/(2*r)),
      |dividedReading φ w r (f i) (z',L)-dividedReading φ w r (f i) (z,L)| ≤ C*r* |z'-z|) :
    ∀ L ∈ Icc U.Llo U.Lhi, ∀ z ∈ Icc 0 (U.δ/(2*r)), ∀ z' ∈ Icc 0 (U.δ/(2*r)),
      |dividedReading φ w r Y (z',L)-dividedReading φ w r Y (z,L)| ≤ C*r* |z'-z| := by
  intro L hl z hz z' hz'
  have lim (z : ℝ) (hz : z ∈ Icc 0 (U.δ/(2*r))) :
      Tendsto (fun i => dividedReading φ w r (f i) (z,L)) (u : Filter ℕ)
        (𝓝 (dividedReading φ w r Y (z,L))) :=
    ((Lmt.value (z,L) ⟨hz,hl⟩).sub_const (φ (outward w*(r*z)))).div_const (r^2)
  exact le_of_tendsto ((lim z' hz').sub (lim z hz)).abs
    (Eventually.of_forall fun i => sec i L hl z hz z' hz')

/-- The reference detuning column has no singularity at the fold. Its
physical Lipschitz bound follows from the same reference jets exported
by the actual Hessian witness, at two *fixed* detunings. -/
theorem reference_column_lip (valid : U.valid)
    (ref : ∀ L ∈ Icc U.Llo U.Lhi, ∀ x, |x| < 2*U.δ →
      JetBound (𝕜 := ℝ) 2 KΓ (fun s => continuedReference J φ s L) x) :
    ∀ x ∈ Icc (-U.δ) U.δ, ∀ x' ∈ Icc (-U.δ) U.δ,
      |referenceSlope J φ x'-referenceSlope J φ x| ≤ (2*KΓ/(U.Lhi-U.Llo))* |x'-x| := by
  let lo := U.Llo
  let hi := U.Lhi
  let I := Icc (-U.δ) U.δ
  have width : 0 < hi-lo := sub_pos.mpr valid.2.1
  have ℓL : lo ∈ Icc U.Llo U.Lhi := ⟨le_rfl,valid.2.1.le⟩
  have hL : hi ∈ Icc U.Llo U.Lhi := ⟨valid.2.1.le,le_rfl⟩
  have loc (x : ℝ) (hx : x ∈ I) : |x| < 2*U.δ := (abs_le.mpr hx).trans_lt (by linarith only [valid.1])
  have bd (L : ℝ) (hl : L ∈ Icc U.Llo U.Lhi) (x : ℝ) (hx : x ∈ I) :
      DifferentiableAt ℝ (fun s => continuedReference J φ s L) x ∧
      ‖deriv (fun s => continuedReference J φ s L) x‖ ≤ KΓ := by
    have g := ref L hl x (loc x hx)
    exact ⟨g.regular.differentiableAt (by simp),by simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_one] using g.bound 1 (by decide)⟩
  intro x hx x' hx'
  have leg (L : ℝ) (hl : L ∈ Icc U.Llo U.Lhi) :
      |continuedReference J φ x' L-continuedReference J φ x L| ≤ KΓ* |x'-x| :=
    (convex_Icc ..).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (fun s hs => (bd L hl s hs).1)
      (fun s hs => (bd L hl s hs).2) hx hx'
  have eq (s : ℝ) : continuedReference J φ s hi-continuedReference J φ s lo = (hi-lo)*referenceSlope J φ s := by unfold continuedReference; ring
  have e : (hi-lo)*(referenceSlope J φ x'-referenceSlope J φ x) =
      (continuedReference J φ x' hi-continuedReference J φ x hi)-
        (continuedReference J φ x' lo-continuedReference J φ x lo) := by rw [mul_sub,← eq x',← eq x]; ring
  have b := (abs_sub (continuedReference J φ x' hi-continuedReference J φ x hi)
    (continuedReference J φ x' lo-continuedReference J φ x lo)).trans (add_le_add (leg hi hL) (leg lo ℓL))
  rw [← e,abs_mul,abs_of_pos width] at b
  apply le_of_mul_le_mul_left (a := hi-lo) _ width
  exact b.trans_eq (by change _ = (hi-lo)*(2*KΓ/(hi-lo)* |x'-x|); field_simp; ring)

/-- Equality of the fixed-z detuning column before and after subtracting
the analytic reference. It also holds at either face of the L interval. -/
theorem centered_column {w : Wing} {Y : Plane → ℝ} (valid : U.valid) (_rp : 0 < r)
    (regY : ContDiffOn ℝ 1 Y (innerDomain U r))
    (regW : ContDiffOn ℝ 1 (centeredHeight J φ w r Y) (innerDomain U r))
    {p : Plane} (hp : p ∈ innerDomain U r) :
    fderivWithin ℝ (centeredHeight J φ w r Y) (innerDomain U r) p (0,1) =
      fderivWithin ℝ Y (innerDomain U r) p (0,1)/r^2-referenceSlope J φ (outward w*(r*p.1)) := by
  let D := innerDomain U r
  let I := Icc U.Llo U.Lhi
  let x := outward w*(r*p.1)
  let W := centeredHeight J φ w r Y
  let line := fun l : ℝ => (p.1,l)
  have dline : HasDerivAt line (0,1) p.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have map : MapsTo line I D := fun l hl => ⟨hp.1,hl⟩
  have dy := (((regY p hp).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
    ).comp_hasDerivWithinAt p.2 dline.hasDerivWithinAt map
  have dw := (((regW p hp).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
    ).comp_hasDerivWithinAt p.2 dline.hasDerivWithinAt map
  have ref : HasDerivAt (continuedReference J φ x) (referenceSlope J φ x) p.2 := by
    unfold continuedReference
    simpa only [one_mul] using ((hasDerivAt_id' p.2).mul_const (referenceSlope J φ x)).const_add
      (if x = 0 then limUnder (𝓝[≠] (0:ℝ)) (fun u => collarGamma J φ (u,0)) else collarGamma J φ (x,0))
  have dcol : HasDerivWithinAt (W ∘ line)
      (fderivWithin ℝ Y D p (0,1)/r^2-referenceSlope J φ x) I p.2 :=
    ((dy.sub_const (φ x)).div_const (r^2)).sub ref.hasDerivWithinAt
  have hu := uniqueDiffOn_Icc valid.2.1 p.2 hp.2
  exact (dw.derivWithin hu).symm.trans (dcol.derivWithin hu)

theorem flow_column_growth {Y : Plane → ℝ} {w : Wing} {K : ℝ}
    (g : InnerFlowWing J φ U w d r K B Bₗₗ Y)
    (valid : U.valid) (rp : 0 < r) {A : ℝ} (bK : K ≤ A*r)
    (ref : ∀ L ∈ Icc U.Llo U.Lhi, ∀ x, |x| < 2*U.δ →
      JetBound (𝕜 := ℝ) 2 KΓ (fun s => continuedReference J φ s L) x) :
    ∀ p ∈ innerDomain U r, |fderivWithin ℝ Y (innerDomain U r) p (0,1)| ≤
      (B+(A+2*KΓ/(U.Lhi-U.Llo))*p.1)*r^3 := by
  let D := innerDomain U r
  let W := centeredHeight J φ w r Y
  intro p hp
  have base : (0,p.2) ∈ D := ⟨⟨le_rfl,(div_pos valid.1 (by positivity)).le⟩,hp.2⟩
  have lip := g.centered_lip (0,p.2) base p hp
  have b := (ContinuousLinearMap.le_opNorm (fderivWithin ℝ W D p-fderivWithin ℝ W D (0,p.2)) ((0,1):Plane))
  rw [sub_apply,show ‖((0,1):Plane)‖ = 1 by norm_num [Prod.norm_def],mul_one] at b
  have normp : ‖p-(0,p.2)‖ = p.1 := by
    rw [Prod.norm_def]; simp only [Prod.fst_sub,Prod.snd_sub,sub_zero,sub_self,norm_zero,Real.norm_eq_abs,abs_of_nonneg hp.1.1]
    exact max_eq_left hp.1.1
  rw [normp] at lip
  have diff : |fderivWithin ℝ W D p (0,1)-fderivWithin ℝ W D (0,p.2) (0,1)| ≤ A*r*p.1 :=
    b.trans (lip.trans (mul_le_mul_of_nonneg_right bK hp.1.1))
  rw [centered_column valid rp g.regular g.centered_regular hp,
    centered_column valid rp g.regular g.centered_regular base] at diff
  let x := outward w*(r*p.1)
  have xnorm : |x| = r*p.1 := by
    rw [show |x| = |outward w| * |r*p.1| by simp [x,abs_mul],show |outward w| = 1 by cases w <;> norm_num [outward],
      one_mul,abs_of_nonneg (mul_nonneg rp.le hp.1.1)]
  have xI : x ∈ Icc (-U.δ) U.δ := abs_le.mp (by
    rw [xnorm]; nlinarith only [(le_div_iff₀ (by positivity : 0 < 2*r)).mp hp.1.2,valid.1])
  have col := reference_column_lip valid ref 0 (by constructor <;> linarith [valid.1]) x xI
  rw [sub_zero,xnorm] at col
  simp only [mul_zero] at diff
  change |fderivWithin ℝ Y D p (0,1)/r^2-referenceSlope J φ x-
    (fderivWithin ℝ Y D (0,p.2) (0,1)/r^2-referenceSlope J φ 0)| ≤ _ at diff
  have e :
      (fderivWithin ℝ Y D p (0,1)-fderivWithin ℝ Y D (0,p.2) (0,1))/r^2 =
        (fderivWithin ℝ Y D p (0,1)/r^2-referenceSlope J φ x-
        (fderivWithin ℝ Y D (0,p.2) (0,1)/r^2-referenceSlope J φ 0))+
          (referenceSlope J φ x-referenceSlope J φ 0) := by ring
  have bnd := (abs_add_le ..).trans (add_le_add diff col)
  rw [← e,abs_div,abs_of_pos (sq_pos_of_pos rp),div_le_iff₀ (sq_pos_of_pos rp)] at bnd
  have one := g.section_bound p.2 hp.2
  have tri := abs_sub_le (fderivWithin ℝ Y D p (0,1)) (fderivWithin ℝ Y D (0,p.2) (0,1)) 0
  rw [sub_zero,sub_zero] at tri
  nlinarith only [tri,bnd,one]

end
end RKPilot.SmallStep.CompactFold.FlowLimit
