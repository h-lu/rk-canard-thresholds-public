module
public import RKPilot.GeneralTableau.IndependentMapShield

/-! Transfer the absolute selection shield to a positive physical root
slope and to the true root. A second detuning derivative of the
arbitrary admitted graph suffices, by a one-sided interpolation
estimate on the fixed detuning interval. No differentiated chain
or h-dependent derivative estimate is assumed. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.IndependentWings
open Set Metric Physical FlowLimit NumericRoot OverlapOrbit CoupledTransport.SelectedWing BridgeDetuning
open ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

/-- Both actual split references can be used through these first jets.
The Lipschitz bound is on the detuning derivative, not the physical
lambda derivative. -/
structure ReferenceSplit (U : Uniform) (r c D : ℝ) (S : Selection) : Prop where
  jets : ∀ L ∈ Icc U.Llo U.Lhi,
    HasDerivWithinAt (detuningSplit S r) (derivWithin (detuningSplit S r) (Icc U.Llo U.Lhi) L)
      (Icc U.Llo U.Lhi) L ∧ c*r^3 ≤ derivWithin (detuningSplit S r) (Icc U.Llo U.Lhi) L
  lips : ∀ L ∈ Icc U.Llo U.Lhi, ∀ μ ∈ Icc U.Llo U.Lhi,
    |derivWithin (detuningSplit S r) (Icc U.Llo U.Lhi) L-
      derivWithin (detuningSplit S r) (Icc U.Llo U.Lhi) μ| ≤ D* |L-μ|

theorem reference_split_flow {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
    {d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c : ℝ} {Y : Wing → Plane → ℝ}
    (pair : TransverseMatchingPair T J φ U d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c Y)
    (valid : U.valid) (rp : 0 < r) (cp : 0 < c) :
    ReferenceSplit U r (c/2) (2*Bll*r^3) (innerFlowReading r Y) := by
  have fj := flow_detuning_jets pair valid rp
  refine ⟨fun L hl => ⟨(fj.1 L hl).1,?_⟩,fj.2⟩
  nlinarith only [(fj.1 L hl).2.1,mul_nonneg cp.le (pow_nonneg rp.le 3)]

theorem reference_split_map {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
    {d r h C ℓ B Bll Bm Bv KΓ CW c Bt Kb Db Kf lamf lamm : ℝ}
    {Y : Wing → Plane → ℝ} {S : Wing → Plane → ℝ} {e : Wing → Plane ≃ₜ Plane}
    {asₕ : Wing → ℝ → ℝ} {N : Wing → ℝ → ℕ} {y : Wing → ℝ → ℝ}
    (g : ∀ w, GluedWing T J φ U w d r h C ℓ B Bll Bm Bv KΓ (S w) (e w) (asₕ w) (N w) (y w))
    (root : ActualNumericRoot J U r h CW c Bll Bt Kb Db Kf Y (gluedSelection T J φ U d r h S asₕ N) lamf lamm)
    (valid : U.valid) (rp : 0 < r) :
    ReferenceSplit U r (c/2) (2*Bll*r^3) (gluedSelection T J φ U d r h S asₕ N) := by
  let I := Icc U.Llo U.Lhi
  let m := detuningSplit (gluedSelection T J φ U d r h S asₕ N) r
  have mj := pasted_split_bounds g valid rp
  change ContDiffOn ℝ 2 m I ∧ _ at mj
  have dr := mj.1.derivWithin (m := 1) (uniqueDiffOn_Icc valid.2.1) (by norm_num)
  refine ⟨fun L hl => ⟨((mj.1 L hl).differentiableWithinAt (by norm_num)).hasDerivWithinAt,root.slope L hl⟩,
    fun L hl μ hm => ?_⟩
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_derivWithin_le
    (dr.differentiableOn (by norm_num)) (fun z hz => by rw [Real.norm_eq_abs]; exact (mj.2 z hz).2.2) hm hl

theorem split_value_from_wings {r L A : ℝ} {S S₀ : Selection} (rp : 0 < r)
    (h : ∀ w, |S.u w 0 L-S₀.u w 0 L|≤A) :
    |detuningSplit S r L-detuningSplit S₀ r L|≤2*A := by
  rw [detuningSplit_read rp,detuningSplit_read rp,
    show S.u .repelling 0 L-S.u .attracting 0 L-(S₀.u .repelling 0 L-S₀.u .attracting 0 L) =
      (S.u .repelling 0 L-S₀.u .repelling 0 L)-(S.u .attracting 0 L-S₀.u .attracting 0 L) by ring]
  exact (abs_sub ..).trans (by linarith only [h .repelling,h .attracting])

/-- Transfer roots to any admitted graph in a slightly enlarged window.
The reference root is in radius CW*r and the new window is 2*CW*r.
The buffer is uniform, so the proof does not rely on an unquantified
strict endpoint sign of the previously selected numerical root. -/
theorem admitted_root_transfer {ρ : Radii} {J : Data ρ} {U : Uniform} {φ : ℝ → ℝ}
    {r CW c D A lam₀ t : ℝ} {S S₀ : Selection}
    (valid : U.valid) (rp : 0 < r) (CWp : 0 < CW) (cp : 0 < c) (D0 : 0 ≤ D)
    (win : ∀ L, |L-center J|≤(2*CW)*r → L∈Ioo U.Llo U.Lhi)
    (ref : ReferenceSplit U r c D S₀) (root₀ : root J S₀ r CW lam₀)
    (ad : admittedGraphs U φ r S 4 U.graphBound)
    (value : ∀ L∈Icc U.Llo U.Lhi, |detuningSplit S r L-detuningSplit S₀ r L|≤A)
    (small : A<c*CW*r^4) (tp : 0<t) (width : 2*t≤U.Lhi-U.Llo)
    (derSmall : 2*A/t+(2*U.graphBound+D)*t≤(c/2)*r^3) :
    (∀ L∈Icc U.Llo U.Lhi,
      |derivWithin (detuningSplit S r) (Icc U.Llo U.Lhi) L-
        derivWithin (detuningSplit S₀ r) (Icc U.Llo U.Lhi) L|≤2*A/t+(2*U.graphBound+D)*t) ∧
    ∃ lam, simple J S r (2*CW) (c/2) lam ∧ |lam-lam₀|≤A/(c*r) := by
  let f := detuningSplit S₀ r
  let g := detuningSplit S r
  let I := Icc U.Llo U.Lhi
  let u := lam₀/r^2
  let l := center J-(2*CW)*r
  let v := center J+(2*CW)*r
  let Df := fun L => derivWithin f I L
  let Dg := fun L => derivWithin g I L
  have r2 := sq_pos_of_pos rp
  have r3 := pow_pos rp 3
  have r4 := pow_pos rp 4
  have hj := admitted_split_jets ad valid rp valid.2.2.1.le
  have gap (L : ℝ) (hl : L∈I) : HasDerivWithinAt (g-f) (Dg L-Df L) I L :=
    (hj.1 L hl).sub (ref.jets L hl).1
  have gapLip (L : ℝ) (hl : L∈I) (μ : ℝ) (hm : μ∈I) :
      |Dg L-Df L-(Dg μ-Df μ)|≤(2*U.graphBound+D)* |L-μ| := by
    rw [show Dg L-Df L-(Dg μ-Df μ)=(Dg L-Dg μ)-(Df L-Df μ) by ring]
    exact (abs_sub ..).trans (by linarith only [hj.2 L hl μ hm,ref.lips L hl μ hm])
  have der := derivative_from_value tp width (by have := valid.2.2.1; positivity : 0≤2*U.graphBound+D)
    gap value (fun x hx y hy => gapLip y hy x hx)
  refine ⟨der,?_⟩
  have gLow (L : ℝ) (hl : L∈I) : (c/2)*r^3≤Dg L := by
    have e := (abs_le.mp (der L hl)).1
    linarith only [e,derSmall,(ref.jets L hl).2]
  have fc : ∀ L∈I, HasDerivWithinAt f (Df L) I L := fun L hl => (ref.jets L hl).1
  have gc : ∀ L∈I, HasDerivWithinAt g (Dg L) I L := hj.1
  have fbound (a b : ℝ) (ha : a∈I) (hb : b∈I) (ab : a≤b) :
      c*r^3*(b-a)≤f b-f a := by
    obtain ⟨x,hx,e⟩ := closed_interval_secant fc ha hb
    have xi := (convex_Icc ..).ordConnected.uIcc_subset ha hb hx
    rw [e]
    exact mul_le_mul_of_nonneg_right (ref.jets x xi).2 (sub_nonneg.mpr ab)
  have gMono : StrictMonoOn g I := by
    intro a ha b hb ab
    obtain ⟨x,hx,e⟩ := closed_interval_secant gc ha hb
    have xi := (convex_Icc ..).ordConnected.uIcc_subset ha hb hx
    have gP : 0<Dg x := (by positivity : 0<c/2*r^3).trans_le (gLow x xi)
    linarith only [e,mul_pos gP (sub_pos.mpr ab)]
  have uW : |u-center J|≤CW*r := root₀.1
  have ui : u∈Ioo U.Llo U.Lhi := win u (uW.trans (by nlinarith only [mul_pos CWp rp]))
  have uc : u∈I := ⟨ui.1.le,ui.2.le⟩
  have fu : f u=0 := by
    unfold f detuningSplit u
    rw [show r^2*(lam₀/r^2)=lam₀ by field_simp [rp.ne']]
    exact root₀.2
  have cpw : 0<CW*r := mul_pos CWp rp
  have Llo : l∈Ioo U.Llo U.Lhi := win l (by
    dsimp [l]; rw [show center J-2*CW*r-center J= -(2*CW*r) by ring,abs_neg,abs_of_pos (by positivity : 0<2*CW*r)])
  have Lhi : v∈Ioo U.Llo U.Lhi := win v (by
    dsimp [v]; rw [show center J+2*CW*r-center J=2*CW*r by ring,abs_of_pos (by positivity : 0<2*CW*r)])
  have lc : l∈I := ⟨Llo.1.le,Llo.2.le⟩
  have vc : v∈I := ⟨Lhi.1.le,Lhi.2.le⟩
  have lo : CW*r≤u-l := by dsimp [l]; linarith only [(abs_le.mp uW).1]
  have hi : CW*r≤v-u := by dsimp [v]; linarith only [(abs_le.mp uW).2]
  have fleft : f l≤ -(c*CW*r^4) := by
    have e := fbound l u lc uc (by linarith only [lo,cpw])
    rw [fu] at e
    nlinarith only [e,mul_le_mul_of_nonneg_left lo (by positivity : 0≤c*r^3)]
  have fright : c*CW*r^4≤f v := by
    have e := fbound u v uc vc (by linarith only [hi,cpw])
    rw [fu] at e
    nlinarith only [e,mul_le_mul_of_nonneg_left hi (by positivity : 0≤c*r^3)]
  have left : g l<0 := by linarith only [(abs_le.mp (value l lc)).2,fleft,small]
  have right : 0<g v := by linarith only [(abs_le.mp (value v vc)).1,fright,small]
  have sub : Icc l v⊆I := Icc_subset_Icc Llo.1.le Lhi.2.le
  obtain ⟨L,hL,z⟩ := intermediate_value_Icc (by linarith only [lo,hi,cpw] : l≤v)
    (fun L hL => ((gc L (sub hL)).mono sub).continuousWithinAt)
    (show (0:ℝ)∈Icc (g l) (g v) from ⟨left.le,right.le⟩)
  have Li : L∈Ioo U.Llo U.Lhi := ⟨Llo.1.trans_le hL.1,hL.2.trans_lt Lhi.2⟩
  have Lc := sub hL
  let lam := r^2*L
  have cancel : lam/r^2=L := by dsimp [lam]; field_simp [rp.ne']
  have inv (μ : ℝ) : r^2*(μ/r^2)=μ := by field_simp [rp.ne']
  have simpleRoot : simple J S r (2*CW) (c/2) lam := by
    refine ⟨⟨?_,z⟩,?_,?_⟩
    · change |lam/r^2-center J|≤2*CW*r
      rw [cancel,abs_le]
      exact ⟨by dsimp [l] at hL; linarith only [hL.1],by dsimp [v] at hL; linarith only [hL.2]⟩
    · have h := (gc L Lc).hasDerivAt (Icc_mem_nhds Li.1 Li.2)
      have d : HasDerivAt (split S r) (Dg L/r^2) lam := by
        have h' : HasDerivAt g (Dg L) (lam/r^2) := cancel ▸ h
        have q := h'.comp lam ((hasDerivAt_id' lam).div_const (r^2))
        have eq : g ∘ (fun x : ℝ => x/r^2)=split S r := by
          funext μ; dsimp [g,detuningSplit]; rw [inv]
        rw [eq] at q
        simpa only [one_mul,mul_one,div_eq_mul_inv] using q
      rw [d.deriv]
      exact (le_div_iff₀ r2).mpr ((show c/2*r*r^2=c/2*r^3 by ring).le.trans (gLow L Lc))
    · intro μ hm
      have wi := win (μ/r^2) hm.1
      have h : μ/r^2∈I := ⟨wi.1.le,wi.2.le⟩
      have z' : g (μ/r^2)=0 := by dsimp [g,detuningSplit]; rw [inv]; exact hm.2
      have eq := gMono.injOn h Lc (z'.trans z.symm)
      rw [← inv μ,eq]
  have err : |f L|≤A := by
    have a := value L Lc
    change |g L-f L|≤A at a
    rwa [z,zero_sub,abs_neg] at a
  have dist : c*r^3* |L-u|≤A := by
    rcases le_total u L with h|h
    · have b := fbound u L uc Lc h
      rw [fu,sub_zero] at b
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [b,err,le_abs_self (f L)]
    · have b := fbound L u Lc uc h
      rw [fu,zero_sub] at b
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [b,err,neg_abs_le (f L)]
  refine ⟨lam,simpleRoot,?_⟩
  rw [show lam-lam₀=r^2*(L-u) by dsimp [lam,u]; field_simp [rp.ne'],abs_mul,abs_of_nonneg r2.le]
  apply (le_div_iff₀ (mul_pos cp rp)).mpr
  nlinarith only [dist]

/-- An elementary Gaussian bound, used only to choose a radius upper
face. The final displacement keeps the exponential itself. -/
theorem shield_octavic_bound {r κ : ℝ} (rp : 0<r) (kp : 0<κ) :
    Real.exp (-κ/r^2)≤24*r^8/κ^4 := by
  have z : 0<κ/r^2 := by positivity
  have q := Real.pow_div_factorial_le_exp (κ/r^2) z.le 4
  norm_num at q
  have p : 0<Real.exp (κ/r^2) := Real.exp_pos _
  rw [neg_div,Real.exp_neg,← one_div,div_le_iff₀ p]
  have e := mul_le_mul_of_nonneg_left q (show 0 ≤ 24*r^8/κ^4 by positivity)
  have h : 24*r^8/κ^4*((κ/r^2)^4/24)=1 := by field_simp [rp.ne',kp.ne']
  rwa [h] at e

end
end RKPilot.SmallStep.CompactFold.IndependentWings
