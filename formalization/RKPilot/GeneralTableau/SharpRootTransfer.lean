module
public import RKPilot.GeneralTableau.NumericRootScales

/-! Transfer a signed section estimate to the already selected roots.
Positive slopes and the roots are inherited; there is no second root
existence argument. The absolute terminal error is divided only by the
flow slope in physical units, never by the square of the step. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Filter Physical FlowLimit
open scoped Topology
noncomputable section

def correctedSplit {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n)
    (Y : Wing → Plane → ℝ) (M : Selection) (r h lamf L : ℝ) : ℝ :=
  let f := detuningSplit (innerFlowReading r Y) r
  detuningSplit M r L-f L+deriv f (lamf/r^2)*coefficient J T*(h*r)^2

/-- Uniform value-to-root transfer. A Lipschitz first derivative of
the continuous splitting is enough, but even that is not used here:
the already proved uniform transverse slope error gives the needed
secant estimate. -/
theorem actual_corrected_root_transfer_at_root {ρ : Radii} {n n₀ : ℕ}
    {T₀ : Table n₀} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
    {d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c V CW lamf lamm h Bt Kb Db : ℝ}
    {Y : Wing → Plane → ℝ} {M : Selection}
    (pair : RootedMatchingPair T₀ J φ U d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c V CW Y lamf)
    (root : ActualNumericRoot J U r h CW c Bll Bt Kb Db Kf Y M lamf lamm)
    (valid : U.valid) (rp : 0 < r) (cp : 0 < c)
    {P terminal : ℝ}
    (corrected : |correctedSplit J T Y M r h lamf (lamm/r^2)| ≤ P*r^4*(h*r)^2+terminal) :
    |lamm/r^2-lamf/r^2-coefficient J T*(h*r)^2| ≤
      ((P+2*E*|coefficient J T|)/c)*r*(h*r)^2+terminal/(c*r^3) ∧
    |lamm-lamf-coefficient J T*h^2*r^4| ≤
      ((P+2*E*|coefficient J T|)/c)*h^2*r^5+terminal/(c*r) := by
  let f := detuningSplit (innerFlowReading r Y) r
  let m := detuningSplit M r
  let u := lamf/r^2
  let v := lamm/r^2
  let n := deriv f u
  let k := coefficient J T
  let Q := k*(h*r)^2
  let I := Icc U.Llo U.Lhi
  have r2 := sq_pos_of_pos rp
  have r3 := pow_pos rp 3
  have interior (lam : ℝ) (hl : lam ∈ Ioo (r^2*U.Llo) (r^2*U.Lhi)) :
      lam/r^2 ∈ Ioo U.Llo U.Lhi :=
    ⟨(lt_div_iff₀ r2).mpr (by simpa only [mul_comm] using hl.1),
      (div_lt_iff₀ r2).mpr (by simpa only [mul_comm] using hl.2)⟩
  have ui := interior lamf pair.matching.interior
  have vi := interior lamm root.interior
  have fu : f u = 0 := by
    unfold f u detuningSplit
    rw [show r^2*(lamf/r^2) = lamf by field_simp [rp.ne']]
    exact pair.matching.simpleRoot.1.2
  have mv : m v = 0 := by
    unfold m v detuningSplit
    rw [show r^2*(lamm/r^2) = lamm by field_simp [rp.ne']]
    exact root.simpleRoot.1.2
  have jets := (flow_detuning_jets pair.transverse valid rp).1
  have slope (x : ℝ) (hx : x ∈ Ioo U.Llo U.Lhi) :
      c*r^3 ≤ deriv f x ∧ |deriv f x-r^3*slopeCoefficient J| ≤ E*r^4 := by
    have g := (jets x ⟨hx.1.le,hx.2.le⟩).2
    change c*r^3 ≤ derivWithin f I x ∧ _ at g
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)] at g
    exact g
  have fc : ContinuousOn f I := fun x hx => (jets x hx).1.continuousWithinAt
  have diffOn (x : ℝ) (hx : x ∈ Ioo U.Llo U.Lhi) : DifferentiableAt ℝ f x :=
    ((jets x ⟨hx.1.le,hx.2.le⟩).1.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt
  have un := slope u ui
  obtain ⟨b,low,close,sec⟩ : ∃ b : ℝ, c*r^3 ≤ b ∧ |b-n| ≤ 2*E*r^4 ∧ f v-f u = b*(v-u) := by
    by_cases uv : u = v
    · refine ⟨n,un.1,?_,by rw [uv,sub_self,sub_self,mul_zero]⟩
      have E0 : 0 ≤ E*r^4 := (abs_nonneg _).trans un.2
      rw [sub_self,abs_zero]
      linarith only [E0]
    · have mvt (x y : ℝ) (hx : x ∈ Ioo U.Llo U.Lhi) (hy : y ∈ Ioo U.Llo U.Lhi) (xy : x < y) :
          ∃ b ∈ Ioo x y, f y-f x = deriv f b*(y-x) := by
        have s : Icc x y ⊆ I := Icc_subset_Icc hx.1.le hy.2.le
        have d : DifferentiableOn ℝ f (Ioo x y) := fun z hz =>
          (diffOn z ⟨hx.1.trans hz.1,hz.2.trans hy.2⟩).differentiableWithinAt
        obtain ⟨b,hb,e⟩ := exists_deriv_eq_slope f xy (fc.mono s) d
        refine ⟨b,hb,?_⟩
        rw [e]; field_simp [sub_ne_zero.mpr xy.ne']
      rcases lt_or_gt_of_ne uv with l|l
      · obtain ⟨x,hx,e⟩ := mvt u v ui vi l
        have b := slope x ⟨ui.1.trans hx.1,hx.2.trans vi.2⟩
        refine ⟨deriv f x,b.1,?_,e⟩
        have h := abs_sub (deriv f x-r^3*slopeCoefficient J) (n-r^3*slopeCoefficient J)
        have h' := add_le_add b.2 un.2
        have id : deriv f x-r^3*slopeCoefficient J-(n-r^3*slopeCoefficient J) = deriv f x-n := by ring
        rw [id] at h
        linarith only [h,h']
      · obtain ⟨x,hx,e⟩ := mvt v u vi ui l
        have b := slope x ⟨vi.1.trans hx.1,hx.2.trans ui.2⟩
        refine ⟨deriv f x,b.1,?_,by linarith only [e]⟩
        have h := abs_sub (deriv f x-r^3*slopeCoefficient J) (n-r^3*slopeCoefficient J)
        have h' := add_le_add b.2 un.2
        have id : deriv f x-r^3*slopeCoefficient J-(n-r^3*slopeCoefficient J) = deriv f x-n := by ring
        rw [id] at h
        linarith only [h,h']
  have bp : 0 < b := (mul_pos cp r3).trans_le low
  have F := corrected
  change |m v-f v+n*k*(h*r)^2| ≤ _ at F
  rw [mv,← sub_neg_eq_add] at F
  have F' : |f v-n*Q| ≤ P*r^4*(h*r)^2+terminal := by
    -- F is the corrected value, with the map root inserted.
    rw [← abs_neg (f v-n*Q)]
    have id' : -(f v-n*Q) = 0-f v- -(n*k*(h*r)^2) := by dsimp [Q]; ring
    rw [id']; exact F
  have ident : b*(v-u-Q) = (f v-n*Q)+(n-b)*Q := by
    rw [fu,sub_zero] at sec
    linarith only [sec]
  have bnd : c*r^3*|v-u-Q| ≤ (P+2*E*|k|)*r^4*(h*r)^2+terminal := by
    have q : |Q| = |k| *(h*r)^2 := by dsimp [Q]; rw [abs_mul,abs_of_nonneg (sq_nonneg (h*r))]
    have e := abs_add_le (f v-n*Q) ((n-b)*Q)
    rw [← ident,abs_mul,abs_of_pos bp,abs_mul,abs_sub_comm n b,q] at e
    have t := mul_le_mul_of_nonneg_right close (show 0 ≤ |k| *(h*r)^2 by positivity)
    have l := mul_le_mul_of_nonneg_right low (abs_nonneg (v-u-Q))
    linarith only [e,t,l,F']
  have inner : |v-u-Q| ≤ ((P+2*E*|k|)*r^4*(h*r)^2+terminal)/(c*r^3) :=
    (le_div_iff₀ (mul_pos cp r3)).mpr (by linarith only [bnd])
  have i : |v-u-Q| ≤ ((P+2*E*|k|)/c)*r*(h*r)^2+terminal/(c*r^3) :=
    inner.trans_eq (by field_simp [rp.ne',cp.ne'])
  refine ⟨i,?_⟩
  have eq : lamm-lamf-k*h^2*r^4 = r^2*(v-u-Q) := by
    dsimp [v,u,Q]; field_simp [rp.ne']
  rw [eq,abs_mul,abs_of_pos r2]
  exact (mul_le_mul_of_nonneg_left i r2.le).trans_eq (by field_simp [rp.ne',cp.ne']; ring)

/-- The response-window version uses the same root-only estimate. -/
theorem actual_corrected_root_transfer {ρ : Radii} {n n₀ : ℕ}
    {T₀ : Table n₀} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
    {d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c V CW lamf lamm h Bt Kb Db : ℝ}
    {Y : Wing → Plane → ℝ} {M : Selection}
    (pair : RootedMatchingPair T₀ J φ U d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c V CW Y lamf)
    (root : ActualNumericRoot J U r h CW c Bll Bt Kb Db Kf Y M lamf lamm)
    (valid : U.valid) (rp : 0 < r) (cp : 0 < c)
    {P terminal : ℝ}
    (corrected : ∀ L, |L-center J| ≤ CW*r →
      |correctedSplit J T Y M r h lamf L| ≤ P*r^4*(h*r)^2+terminal) :
    |lamm/r^2-lamf/r^2-coefficient J T*(h*r)^2| ≤
      ((P+2*E*|coefficient J T|)/c)*r*(h*r)^2+terminal/(c*r^3) ∧
    |lamm-lamf-coefficient J T*h^2*r^4| ≤
      ((P+2*E*|coefficient J T|)/c)*h^2*r^5+terminal/(c*r) :=
  actual_corrected_root_transfer_at_root pair root valid rp cp
    (corrected _ root.simpleRoot.1.1)

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
