module
public import RKPilot.GeneralTableau.NumericSectionComparison

/-! Root capture on the very same closed window as the actual
continuous root. A coarse but uniform section comparison is enough
for existence and simplicity, using the inherited detuning jet bounds.
The coefficient of the smaller, signed displacement is not identified here. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot
open Set Filter Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning FlowLimit
open ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

def detuningSplit (M : Selection) (r L : ℝ) : ℝ := split M r (r^2*L)

theorem detuningSplit_read {r : ℝ} (rp : 0 < r) (M : Selection) (L : ℝ) :
    detuningSplit M r L = M.u .repelling 0 L-M.u .attracting 0 L := by
  unfold detuningSplit split
  rw [show r^2*L/r^2 = L by field_simp [rp.ne']]

theorem flow_detuning_read {r : ℝ} (rp : 0 < r) (Y : Wing → Plane → ℝ) (L : ℝ) :
    detuningSplit (innerFlowReading r Y) r L = Y .repelling (0,L)-Y .attracting (0,L) := by
  rw [detuningSplit_read rp]
  simp [innerFlowReading]

theorem numeric_detuning_read {r : ℝ} (rp : 0 < r) (M : Selection) {U : Uniform} (valid : U.valid) (L : ℝ) :
    detuningSplit M r L = innerHeight M U .repelling r (0,L)-innerHeight M U .attracting r (0,L) := by
  rw [detuningSplit_read rp]
  change _ = M.paste U.δ .repelling (outward Wing.repelling*(r*0)) L-
      M.paste U.δ .attracting (outward Wing.attracting*(r*0)) L
  simp only [mul_zero]
  unfold Selection.paste
  have hr : (0:ℝ) ∉ collar U.δ .repelling := by
    intro p
    have q : U.δ/2 ≤ (0:ℝ) := p.1
    linarith only [q,valid.1]
  have ha : (0:ℝ) ∉ collar U.δ .attracting := by
    intro p
    have q : (0:ℝ) ≤ -U.δ/2 := p.2
    linarith only [q,valid.1]
  rw [ite_eq_right hr,ite_eq_right ha]

theorem flow_detuning_jets {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
    {d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c : ℝ} {Y : Wing → Plane → ℝ}
    (pair : TransverseMatchingPair T J φ U d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c Y)
    (valid : U.valid) (rp : 0 < r) :
    let f := detuningSplit (innerFlowReading r Y) r
    let I := Icc U.Llo U.Lhi
    (∀ L ∈ I, HasDerivWithinAt f (derivWithin f I L) I L ∧
      c*r^3 ≤ derivWithin f I L ∧ |derivWithin f I L-r^3*slopeCoefficient J| ≤ E*r^4) ∧
      ∀ L ∈ I, ∀ μ ∈ I, |derivWithin f I L-derivWithin f I μ| ≤ 2*Bll*r^3*|L-μ| := by
  let f := detuningSplit (innerFlowReading r Y) r
  let I := Icc U.Llo U.Lhi
  let v := fun w L => fderivWithin ℝ (Y w) (innerDomain U r) (0,L) (0,1)
  have zero : (0:ℝ) ∈ innerInterval U r := ⟨le_rfl,(div_pos valid.1 (by positivity)).le⟩
  have der (L : ℝ) (hl : L ∈ I) :
      HasDerivWithinAt f (v .repelling L-v .attracting L) I L := by
    have e := (detuning_slice_derivative (pair.actual.selected.wings .repelling).regular zero hl).fun_sub
      (detuning_slice_derivative (pair.actual.selected.wings .attracting).regular zero hl)
    rw [show f = fun l => Y .repelling (0,l)-Y .attracting (0,l) from funext (flow_detuning_read rp Y)]
    exact e
  have id (L : ℝ) (hl : L ∈ I) : derivWithin f I L = v .repelling L-v .attracting L :=
    (der L hl).derivWithin (uniqueDiffOn_Icc valid.2.1 L hl)
  refine ⟨?_,?_⟩
  · intro L hl
    have sq := sq_pos_of_pos rp
    let Ip := Icc (r^2*U.Llo) (r^2*U.Lhi)
    have map : MapsTo (fun l => r^2*l) I Ip := fun l hl =>
      ⟨mul_le_mul_of_nonneg_left hl.1 sq.le,mul_le_mul_of_nonneg_left hl.2 sq.le⟩
    have h := pair.actual.slope L hl
    have x := h.derivWithin (uniqueDiffOn_Icc (mul_lt_mul_of_pos_left valid.2.1 sq) _ (map hl))
    have tm : HasDerivWithinAt (fun l => r^2*l) (r^2) I L :=
      by simpa only [mul_one] using ((hasDerivAt_id' L).const_mul (r^2)).hasDerivWithinAt
    have d := (h.comp L tm map).derivWithin (uniqueDiffOn_Icc valid.2.1 L hl)
    have eq : derivWithin f I L = r^2*derivWithin (split (innerFlowReading r Y) r) Ip (r^2*L) := by
      rw [x]
      exact d.trans (mul_comm ..)
    have ph := pair.physical L hl
    refine ⟨?_,?_,?_⟩
    · exact (id L hl).symm ▸ der L hl
    · rw [eq]; exact (show c*r^3 = r^2*(c*r) by ring).trans_le (mul_le_mul_of_nonneg_left ph.2 sq.le)
    · rw [eq,show r^2*derivWithin (split (innerFlowReading r Y) r) Ip (r^2*L)-r^3*slopeCoefficient J =
        r^2*(derivWithin (split (innerFlowReading r Y) r) Ip (r^2*L)-r*slopeCoefficient J) by ring,
        abs_mul,abs_of_nonneg sq.le]
      exact (mul_le_mul_of_nonneg_left ph.1 sq.le).trans_eq (by ring)
  · intro L hl μ hm
    rw [id L hl,id μ hm,show v .repelling L-v .attracting L-(v .repelling μ-v .attracting μ) =
      (v .repelling L-v .repelling μ)-(v .attracting L-v .attracting μ) by ring]
    exact (abs_sub ..).trans (by
      have b (w : Wing) := (pair.actual.selected.wings w).section_lip μ hm L hl
      have b₁ : |v .repelling L-v .repelling μ| ≤ Bll*r^3*|L-μ| := b .repelling
      have b₂ : |v .attracting L-v .attracting μ| ≤ Bll*r^3*|L-μ| := b .attracting
      linarith only [b₁,b₂])

/-- Within-interval derivative bound from a value bound and a Lipschitz
first derivative. It includes both faces and requires no second
derivative of the C¹ continuous limit. -/
theorem derivative_from_value {a b t A K : ℝ} {f D : ℝ → ℝ}
    (tp : 0 < t) (width : 2*t ≤ b-a) (K0 : 0 ≤ K)
    (der : ∀ x ∈ Icc a b, HasDerivWithinAt f (D x) (Icc a b) x)
    (val : ∀ x ∈ Icc a b, |f x| ≤ A)
    (lip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |D y-D x| ≤ K*|y-x|) :
    ∀ x ∈ Icc a b, |D x| ≤ 2*A/t+K*t := by
  intro x hx
  obtain ⟨y,hy,d⟩ : ∃ y ∈ Icc a b, |y-x| = t := by
    by_cases h : x+t ≤ b
    · exact ⟨x+t,⟨by linarith only [hx.1,tp],h⟩,by rw [show x+t-x=t by ring,abs_of_pos tp]⟩
    · exact ⟨x-t,⟨by linarith only [width,not_le.mp h],by linarith only [hx.2,tp]⟩,
        by rw [show x-t-x = -t by ring,abs_neg,abs_of_pos tp]⟩
  have inc : uIcc x y ⊆ Icc a b := (convex_Icc ..).ordConnected.uIcc_subset hx hy
  let g := fun z => f z-D x*(z-x)
  have dg (z : ℝ) (hz : z ∈ uIcc x y) :
      HasDerivWithinAt g (D z-D x) (uIcc x y) z := by
    unfold g
    simpa only [mul_one] using ((der z (inc hz)).mono inc).fun_sub
      ((((hasDerivAt_id' z).sub_const x).const_mul (D x)).hasDerivWithinAt)
  have size (z : ℝ) (hz : z ∈ uIcc x y) : |D z-D x| ≤ K*t := by
    have b := (lip x hx z (inc hz))
    have av : |z-x| ≤ |y-x| := by
      rcases le_total x y with le|le
      · rw [uIcc_of_le le] at hz
        rw [abs_of_nonneg (sub_nonneg.mpr hz.1),abs_of_nonneg (sub_nonneg.mpr le)]
        exact sub_le_sub_right hz.2 _
      · rw [uIcc_of_ge le] at hz
        rw [abs_of_nonpos (sub_nonpos.mpr hz.2),abs_of_nonpos (sub_nonpos.mpr le)]
        linarith only [hz.1]
    exact b.trans (mul_le_mul_of_nonneg_left (av.trans_eq d) K0)
  have er := (convex_uIcc x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (dg z hz).hasFDerivWithinAt)
    (fun z hz => by simpa only [ContinuousLinearMap.norm_toSpanSingleton,Real.norm_eq_abs] using size z hz)
    (left_mem_uIcc) (right_mem_uIcc)
  have rem : |f y-f x-D x*(y-x)| ≤ K*t^2 := by
    simpa only [g,sub_self,mul_zero,sub_zero,Real.norm_eq_abs,d,pow_two,mul_assoc,sub_right_comm] using er
  have e := abs_sub_le (D x*(y-x)) (f y-f x) 0
  rw [sub_zero,sub_zero,abs_sub_comm (D x*(y-x)),abs_mul,d] at e
  have b := (abs_sub (f y) (f x)).trans (add_le_add (val y hy) (val x hx))
  have l : |D x| *t ≤ 2*A+K*t^2 := by linarith only [e,rem,b]
  exact ((le_div_iff₀ tp).mpr l).trans_eq (by field_simp [tp.ne'])


def splitError (U : Uniform) (B K D Kf r h : ℝ) : ℝ :=
  2*r^2*(sectionBulk U B K D Kf*(h*r)^2+sectionShield U Kf K*Real.exp (-shieldDecay U/r^2))

/-- Actual numerical matching at the original common section, with a
coarse comparison budget and the precise physical versus inner
root-location scales. This is not second-order fold matching of the
incident collar data. -/
structure ActualNumericRoot {ρ : Radii} (J : Data ρ) (U : Uniform)
    (r h CW c Bll B K D Kf : ℝ) (Y : Wing → Plane → ℝ) (M : Selection) (lamf lamm : ℝ) : Prop where
  comparison : ∀ L ∈ Icc U.Llo U.Lhi,
    |detuningSplit M r L-detuningSplit (innerFlowReading r Y) r L| ≤ splitError U B K D Kf r h
  derivativeComparison : ∀ t > (0:ℝ), 2*t ≤ U.Lhi-U.Llo →
    ∀ L ∈ Icc U.Llo U.Lhi,
      |derivWithin (detuningSplit M r) (Icc U.Llo U.Lhi) L-
        derivWithin (detuningSplit (innerFlowReading r Y) r) (Icc U.Llo U.Lhi) L| ≤
        2*splitError U B K D Kf r h/t+4*Bll*r^3*t
  slope : ∀ L ∈ Icc U.Llo U.Lhi,
    (c/2)*r^3 ≤ derivWithin (detuningSplit M r) (Icc U.Llo U.Lhi) L
  bracket : split M r (r^2*(center J-CW*r)) < 0 ∧ 0 < split M r (r^2*(center J+CW*r))
  simpleRoot : simple J M r CW (c/2) lamm
  interior : lamm ∈ Ioo (r^2*U.Llo) (r^2*U.Lhi)
  centerLocation : |lamm-r^2*center J| ≤ CW*r^3
  detuningDisplacement : |lamm/r^2-lamf/r^2| ≤ splitError U B K D Kf r h/(c*r^3)
  physicalDisplacement : |lamm-lamf| ≤ splitError U B K D Kf r h/(c*r)
  matchHeight : M.u .repelling 0 (lamm/r^2) = M.u .attracting 0 (lamm/r^2)
  unique : ∀ μ ∈ Icc (r^2*U.Llo) (r^2*U.Lhi), split M r μ = 0 → μ = lamm

variable {n n₀ : ℕ} {ρ : Radii} {T₀ : Table n₀} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
  {d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c V CW lamf h Bt Kb Db : ℝ} {Y : Wing → Plane → ℝ}
  {S : Wing → Plane → ℝ} {e : Wing → Plane ≃ₜ Plane} {asₕ : Wing → ℝ → ℝ}
  {N : Wing → ℝ → ℕ} {y : Wing → ℝ → ℝ}

set_option maxHeartbeats 1200000 in
/-- Capture from the actual analytic/stage comparison proved in
actual_prefix_comparison. All estimates are at the literal pasted
heights, not at an interpolation of the two roots. -/
theorem capture_actual_numeric_root
    (pair : RootedMatchingPair T₀ J φ U d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c V CW Y lamf)
    (g : ∀ w, GluedWing T J φ U w d r h C ℓ B Bll Bm Bv KΓ (S w) (e w) (asₕ w) (N w) (y w))
    (valid : U.valid) (rp : 0 < r) (cp : 0 < c) (CWp : 0 < CW) (Bll0 : 0 ≤ Bll)
    (lower : 2*c ≤ slopeCoefficient J) (margin : V < 2*c*CW)
    (window : ∀ L, |L-center J| ≤ CW*r → L ∈ Ioo U.Llo U.Lhi)
    (compared : ∀ w, ∀ L ∈ Icc U.Llo U.Lhi, ActualPrefixComparison T J U w d r h L Bt Kb Db Kf
        (gluedSelection T J φ U d r h S asₕ N) (Y w))
    (errSmall : splitError U Bt Kb Db Kf r h ≤ (2*c*CW-V)/2*r^4)
    (derSmall : ∃ t > (0:ℝ), 2*t ≤ U.Lhi-U.Llo ∧
      2*splitError U Bt Kb Db Kf r h/t+4*Bll*r^3*t ≤ (c/2)*r^3) :
    ∃ lamm, ActualNumericRoot J U r h CW c Bll Bt Kb Db Kf Y
      (gluedSelection T J φ U d r h S asₕ N) lamf lamm := by
  let M := gluedSelection T J φ U d r h S asₕ N
  let m := detuningSplit M r
  let f := detuningSplit (innerFlowReading r Y) r
  let I := Icc U.Llo U.Lhi
  let Ip := Icc (r^2*U.Llo) (r^2*U.Lhi)
  let A := splitError U Bt Kb Db Kf r h
  let l := center J-CW*r
  let u := center J+CW*r
  let G := m-f
  have sq := sq_pos_of_pos rp
  have r3 := pow_pos rp 3
  have r4 := pow_pos rp 4
  have marginp : 0 < 2*c*CW-V := sub_pos.mpr margin
  have cpw := mul_pos CWp rp
  have comp (L : ℝ) (hl : L ∈ I) : |m L-f L| ≤ A := by
    have a := (compared .repelling L hl).value
    have b := (compared .attracting L hl).value
    unfold m f
    rw [numeric_detuning_read rp M valid,flow_detuning_read rp Y,
      show innerHeight M U .repelling r (0,L)-innerHeight M U .attracting r (0,L)-
          (Y .repelling (0,L)-Y .attracting (0,L)) =
        (innerHeight M U .repelling r (0,L)-Y .repelling (0,L))-
          (innerHeight M U .attracting r (0,L)-Y .attracting (0,L)) by ring]
    exact (abs_sub ..).trans (by dsimp [A,splitError]; linarith only [a,b])
  have fj := flow_detuning_jets pair.transverse valid rp
  have mj := pasted_split_bounds g valid rp
  change ContDiffOn ℝ 2 m I ∧ _ at mj
  have mc := mj.1.continuousOn
  have md (L : ℝ) (hl : L ∈ I) : HasDerivWithinAt m (derivWithin m I L) I L :=
    ((mj.1 L hl).differentiableWithinAt (by norm_num)).hasDerivWithinAt
  have fc : ContinuousOn f I := fun L hl => ((fj.1 L hl).1).continuousWithinAt
  have mLip (L : ℝ) (hl : L ∈ I) (μ : ℝ) (hm : μ ∈ I) :
      |derivWithin m I L-derivWithin m I μ| ≤ 2*Bll*r^3*|L-μ| := by
    have dr := mj.1.derivWithin (m := 1) (uniqueDiffOn_Icc valid.2.1) (by norm_num)
    have q := (convex_Icc _ _).norm_image_sub_le_of_norm_derivWithin_le
      (dr.differentiableOn (by norm_num)) (fun z hz => by
        rw [Real.norm_eq_abs]
        exact (mj.2 z hz).2.2)
      hm hl
    exact q
  have gd (L : ℝ) (hl : L ∈ I) :
      HasDerivWithinAt G (derivWithin m I L-derivWithin f I L) I L :=
    (md L hl).sub (fj.1 L hl).1
  have gapLip (L : ℝ) (hl : L ∈ I) (μ : ℝ) (hm : μ ∈ I) :
      |(derivWithin m I μ-derivWithin f I μ)-(derivWithin m I L-derivWithin f I L)| ≤ 4*Bll*r^3*|μ-L| := by
    rw [show derivWithin m I μ-derivWithin f I μ-(derivWithin m I L-derivWithin f I L) =
      (derivWithin m I μ-derivWithin m I L)-(derivWithin f I μ-derivWithin f I L) by ring]
    exact (abs_sub ..).trans (by linarith only [mLip μ hm L hl,fj.2 μ hm L hl])
  have slopeError (t : ℝ) (tp : 0 < t) (cap : 2*t ≤ U.Lhi-U.Llo) :=
    derivative_from_value tp cap (by positivity : 0 ≤ 4*Bll*r^3) gd comp gapLip
  obtain ⟨t,tp,tcap,tb⟩ := derSmall
  have low (L : ℝ) (hl : L ∈ I) : (c/2)*r^3 ≤ derivWithin m I L := by
    have b := (abs_le.mp (slopeError t tp tcap L hl)).1
    linarith only [b,tb,(fj.1 L hl).2.1]
  have mono : StrictMonoOn m I := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) mc
    intro L hL
    rw [interior_Icc] at hL
    have e := low L ⟨hL.1.le,hL.2.le⟩
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hL.1 hL.2)] at e
    exact (by positivity : 0 < c/2*r^3).trans_le e
  have lo : l ∈ Ioo U.Llo U.Lhi := window l (by
    dsimp [l]; rw [show center J-CW*r-center J = -(CW*r) by ring,abs_neg,abs_of_pos cpw])
  have hi : u ∈ Ioo U.Llo U.Lhi := window u (by
    dsimp [u]; rw [show center J+CW*r-center J = CW*r by ring,abs_of_pos cpw])
  have left : m l < 0 := by
    have v := (abs_le.mp (pair.matching.value l ⟨lo.1.le,lo.2.le⟩)).2
    change f l/r^3-slopeCoefficient J*(l-center J) ≤ V*r at v
    have p : f l ≤ (V-slopeCoefficient J*CW)*r^4 := by
      have q := (div_le_iff₀ r3).mp (show f l/r^3 ≤ (V-slopeCoefficient J*CW)*r by
        dsimp [l] at v; linarith only [v])
      nlinarith only [q]
    have d := (abs_le.mp (comp l ⟨lo.1.le,lo.2.le⟩)).2
    have w := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right lower CWp.le) r4.le
    have slack := mul_pos marginp r4
    dsimp [A] at d
    linarith only [p,d,errSmall,w,slack]
  have right : 0 < m u := by
    have v := (abs_le.mp (pair.matching.value u ⟨hi.1.le,hi.2.le⟩)).1
    change -(V*r) ≤ f u/r^3-slopeCoefficient J*(u-center J) at v
    have p : (slopeCoefficient J*CW-V)*r^4 ≤ f u := by
      have q := (le_div_iff₀ r3).mp (show (slopeCoefficient J*CW-V)*r ≤ f u/r^3 by
        dsimp [u] at v; linarith only [v])
      nlinarith only [q]
    have d := (abs_le.mp (comp u ⟨hi.1.le,hi.2.le⟩)).1
    have w := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right lower CWp.le) r4.le
    have slack := mul_pos marginp r4
    dsimp [A] at d
    linarith only [p,d,errSmall,w,slack]
  have lu : l ≤ u := by dsimp [l,u]; linarith only [cpw]
  have sub : Icc l u ⊆ I := Icc_subset_Icc lo.1.le hi.2.le
  obtain ⟨L, hL, eq⟩ := intermediate_value_Icc lu (mc.mono sub)
    (show (0:ℝ) ∈ Icc (m l) (m u) from ⟨left.le,right.le⟩)
  have Li : L ∈ Ioo U.Llo U.Lhi := ⟨lo.1.trans_le hL.1,hL.2.trans_lt hi.2⟩
  have Lc := sub hL
  let lam := r^2*L
  have cancel : lam/r^2 = L := by dsimp [lam]; field_simp [rp.ne']
  have cancel' (μ : ℝ) : r^2*(μ/r^2) = μ := by field_simp [rp.ne']
  have zer : split M r lam = 0 := eq
  have phy : lam ∈ Ioo (r^2*U.Llo) (r^2*U.Lhi) :=
    ⟨mul_lt_mul_of_pos_left Li.1 sq,mul_lt_mul_of_pos_left Li.2 sq⟩
  have win : |L-center J| ≤ CW*r := by
    apply abs_le.mpr
    exact ⟨by dsimp [l] at hL; linarith only [hL.1],by dsimp [u] at hL; linarith only [hL.2]⟩
  have uniq (μ : ℝ) (hm : μ ∈ Ip) (hmzero : split M r μ = 0) : μ = lam := by
    have p : μ/r^2 ∈ I :=
      ⟨(le_div_iff₀ sq).mpr (by linarith only [hm.1]),(div_le_iff₀ sq).mpr (by simpa only [mul_comm] using hm.2)⟩
    have z : m (μ/r^2) = 0 := by dsimp [m,detuningSplit]; rw [cancel']; exact hmzero
    have q := mono.injOn p Lc (z.trans eq.symm)
    rw [← cancel' μ,q]
  have lowPhys : c/2*r ≤ deriv (split M r) lam := by
    have D := (md L Lc).hasDerivAt (Icc_mem_nhds Li.1 Li.2)
    have d : HasDerivAt (split M r) (derivWithin m I L/r^2) lam := by
      have D' : HasDerivAt m (derivWithin m I L) (lam/r^2) := cancel ▸ D
      have q := D'.comp lam ((hasDerivAt_id' lam).div_const (r^2))
      have funEq : m ∘ (fun x : ℝ => x/r^2) = split M r := by
        funext x
        dsimp [m,detuningSplit]
        rw [cancel']
      rw [funEq] at q
      simpa only [one_mul,mul_one,div_eq_mul_inv] using q
    rw [d.deriv]
    exact (le_div_iff₀ sq).mpr ((show c/2*r*r^2 = c/2*r^3 by ring).le.trans (low L Lc))
  let Lf := lamf/r^2
  have fLoc : Lf ∈ I := by
    have e := pair.matching.interior
    exact ⟨(le_div_iff₀ sq).mpr (by simpa only [mul_comm] using e.1.le),(div_le_iff₀ sq).mpr (by simpa only [mul_comm] using e.2.le)⟩
  have fzero : f Lf = 0 := by
    unfold f detuningSplit Lf
    rw [cancel']
    exact pair.matching.simpleRoot.1.2
  have fsec := (convex_Icc U.Llo U.Lhi).mul_sub_le_image_sub_of_le_deriv fc
    (fun x hx => by
      rw [interior_Icc] at hx
      exact ((fj.1 x ⟨hx.1.le,hx.2.le⟩).1.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt.differentiableWithinAt)
    (C := c*r^3) (fun x hx => by
      rw [interior_Icc] at hx
      have b := (fj.1 x ⟨hx.1.le,hx.2.le⟩).2.1
      rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)] at b)
  have dis : c*r^3*|L-Lf| ≤ A := by
    have err := comp L Lc
    rw [eq,zero_sub,abs_neg] at err
    rcases le_total Lf L with le|le
    · have b := fsec Lf fLoc L Lc le
      rw [fzero,sub_zero] at b
      rw [abs_of_nonneg (sub_nonneg.mpr le)]
      linarith only [b,err,le_abs_self (f L)]
    · have b := fsec L Lc Lf fLoc le
      rw [fzero,zero_sub] at b
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr le)]
      linarith only [b,err,neg_abs_le (f L)]
  have detun : |L-Lf| ≤ A/(c*r^3) := (le_div_iff₀ (mul_pos cp r3)).mpr (by nlinarith only [dis])
  have phys : |lam-lamf| ≤ A/(c*r) := by
    rw [show lam-lamf = r^2*(L-Lf) by dsimp [lam,Lf]; field_simp [rp.ne'],
      abs_mul,abs_of_nonneg sq.le]
    exact (mul_le_mul_of_nonneg_left detun sq.le).trans_eq (by field_simp [rp.ne',cp.ne'])
  have centerLoc : |lam-r^2*center J| ≤ CW*r^3 := by
    rw [show lam-r^2*center J=r^2*(L-center J) by dsimp [lam]; ring,abs_mul,abs_of_nonneg sq.le]
    exact (mul_le_mul_of_nonneg_left win sq.le).trans_eq (by ring)
  have matchH : M.u .repelling 0 (lam/r^2) = M.u .attracting 0 (lam/r^2) := by
    have h := eq
    rw [show m L=detuningSplit M r L by rfl,detuningSplit_read rp,sub_eq_zero] at h
    rwa [cancel]
  refine ⟨lam,⟨comp,slopeError,low,⟨left,right⟩,?_,phy,centerLoc,?_,phys,matchH,uniq⟩⟩
  · refine ⟨⟨?_,zer⟩,lowPhys,?_⟩
    · change |lam/r^2-center J| ≤ CW*r; rwa [cancel]
    · intro μ hμ
      have h := window (μ/r^2) hμ.1
      have lp := mul_le_mul_of_nonneg_left h.1.le sq.le
      have up := mul_le_mul_of_nonneg_left h.2.le sq.le
      rw [cancel'] at lp up
      exact uniq μ ⟨lp,up⟩ hμ.2
  · rwa [cancel]

end
end RKPilot.SmallStep.CompactFold.NumericRoot
