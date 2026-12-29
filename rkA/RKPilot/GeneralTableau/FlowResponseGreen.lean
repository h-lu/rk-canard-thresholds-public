module
public import RKPilot.GeneralTableau.FlowDetuning
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Exact continuous terminal response. The kernel in this module is
formed by integrating the *actual* continuous linearized graph rate. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric MeasureTheory Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open scoped Topology ContDiff
noncomputable section

def responseKernel (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(∫ z in 0..t, a z))

theorem responseKernel_positive (a : ℝ → ℝ) (t : ℝ) : 0 < responseKernel a t :=
  Real.exp_pos _

theorem responseKernel_zero (a : ℝ → ℝ) : responseKernel a 0 = 1 := by
  simp [responseKernel]

/-- Finite variation of constants on the closed incident interval. Both
the outer height and its derivative are included: no boundary condition
at infinity is postulated. -/
theorem inward_response {c : ℝ} {a b p : ℝ → ℝ} (cp : 0 ≤ c)
    (ac : ContinuousOn a (Icc 0 c)) (bc : ContinuousOn b (Icc 0 c))
    (pc : ContinuousOn p (Icc 0 c))
    (variation : ∀ z ∈ Icc 0 c, HasDerivWithinAt p (a z*p z+b z) (Icc 0 c) z)
    {t : ℝ} (ht : t ∈ Icc 0 c) :
    p 0 = responseKernel a t*p t-∫ z in 0..t, responseKernel a z*b z := by
  let k := responseKernel a
  have int (z : ℝ) (hz : z ∈ Icc 0 c) : IntervalIntegrable a volume 0 z :=
    (ac.mono (by rw [uIcc_of_le hz.1]; exact Icc_subset_Icc le_rfl hz.2)).intervalIntegrable
  have kc : ContinuousOn k (Icc 0 c) := by
    have ai : IntegrableOn a (uIcc 0 c) := by
      rw [uIcc_of_le cp]; exact ac.integrableOn_compact isCompact_Icc
    have K := intervalIntegral.continuousOn_primitive_interval ai
    rw [uIcc_of_le cp] at K
    exact Real.continuous_exp.comp_continuousOn K.neg
  have aopen (z : ℝ) (hz : z ∈ Ioo 0 c) : ContinuousAt a z :=
    ac.continuousAt (Icc_mem_nhds hz.1 hz.2)
  have kd (z : ℝ) (hz : z ∈ Ioo 0 t) : HasDerivAt k (-a z*k z) z := by
    have hh : z ∈ Ioo 0 c := ⟨hz.1,hz.2.trans_le ht.2⟩
    have q := intervalIntegral.integral_hasDerivAt_right (int z ⟨hh.1.le,hh.2.le⟩)
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo aopen z hh) (aopen z hh)
    have d := (Real.hasDerivAt_exp (-(∫ s in 0..z, a s))).comp z q.neg
    change HasDerivAt k (k z*(-a z)) z at d
    rwa [mul_comm] at d
  have sub : Icc 0 t ⊆ Icc 0 c := Icc_subset_Icc le_rfl ht.2
  have prodDer (z : ℝ) (hz : z ∈ Ioo 0 t) :
      HasDerivAt (fun z => k z*p z) (k z*b z) z := by
    have loc : z ∈ Icc 0 c := sub ⟨hz.1.le,hz.2.le⟩
    have pd := (variation z loc).hasDerivAt (Icc_mem_nhds hz.1 (hz.2.trans_le ht.2))
    convert (kd z hz).mul pd using 1
    ring
  have integ : IntervalIntegrable (fun z => k z*b z) volume 0 t := by
    rw [← uIcc_of_le ht.1] at sub
    exact ((kc.mul bc).mono sub).intervalIntegrable
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 ((kc.mul pc).mono sub)
    prodDer integ
  change (∫ z in 0..t, k z*b z) = k t*p t-k 0*p 0 at e
  rw [show k 0 = 1 from responseKernel_zero a,one_mul] at e
  change p 0 = k t*p t-_
  linarith only [e]

variable {ρ : Radii} {J : Data ρ} {U : Uniform} {w : Wing} {r : ℝ} {Y : Plane → ℝ}

def wingKernel (J : Data ρ) (w : Wing) (r : ℝ) (Y : Plane → ℝ) (L z : ℝ) : ℝ :=
  responseKernel (fun t => responseRate J w r Y (t,L)) z

theorem actual_section_response (g : FlowResponse J U w r Y) (valid : U.valid) (rp : 0 < r)
    {L t : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) (ht : t ∈ Icc 0 (U.δ/(2*r))) :
    responseColumn U r Y (0,L) =
      wingKernel J w r Y L t*responseColumn U r Y (t,L) -
        ∫ z in 0..t, wingKernel J w r Y L z*responseForcing J w r Y (z,L) := by
  let I := Icc 0 (U.δ/(2*r))
  have map : MapsTo (fun z : ℝ => (z,L)) I (innerDomain U r) := fun z hz => ⟨hz,hl⟩
  have line : ContinuousOn (fun z : ℝ => (z,L)) I := by fun_prop
  exact inward_response (div_pos valid.1 (by positivity)).le
    (g.rate_cont.comp line map) (g.force_cont.comp line map) (g.column_cont.comp line map)
    (g.exact_variation L hl) ht

/-- This embeds the two inner flow readings in the physical Selection
coordinates for the *split*. Only |x|≤δ/2 on the appropriate wing is
assigned mathematical meaning by the construction. No claim of
full collar or enhanced-bridge admission is made by this definition. -/
def innerFlowReading (r : ℝ) (Y : Wing → Plane → ℝ) : Selection where
  m w x L := Y w (outward w*x/r,L)
  u w x L := Y w (outward w*x/r,L)

theorem innerFlowReading_split (Y : Wing → Plane → ℝ) (rp : 0 < r) (L : ℝ) :
    split (innerFlowReading r Y) r (r^2*L) = Y .repelling (0,L)-Y .attracting (0,L) := by
  have cancel : r^2*L/r^2 = L := by field_simp
  simp [split,innerFlowReading,cancel]

/-- Exact fixed-target physical matching derivative. The scaling here
is λ=r²L, not the derivative of a moving intersection or a root. -/
theorem flow_split_derivative {φ : ℝ → ℝ} {d K B Bₗₗ : ℝ} {Y : Wing → Plane → ℝ}
    (g : ∀ w, InnerFlowWing J φ U w d r K B Bₗₗ (Y w)) (valid : U.valid) (rp : 0 < r)
    {L : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) :
    HasDerivWithinAt (split (innerFlowReading r Y) r)
      (r*(responseColumn U r (Y .repelling) (0,L)-responseColumn U r (Y .attracting) (0,L)))
        (Icc (r^2*U.Llo) (r^2*U.Lhi)) (r^2*L) := by
  let Λ := Icc U.Llo U.Lhi
  let Λphys := Icc (r^2*U.Llo) (r^2*U.Lhi)
  let p := fun w => fderivWithin ℝ (Y w) (innerDomain U r) (0,L) (0,1)
  have iz : (0:ℝ) ∈ Icc 0 (U.δ/(2*r)) := ⟨le_rfl,(div_pos valid.1 (by positivity)).le⟩
  have d (w : Wing) := detuning_slice_derivative (g w).regular iz hl
  have dl : HasDerivWithinAt (fun l : ℝ => Y .repelling (0,l)-Y .attracting (0,l))
      (p .repelling-p .attracting) Λ L := (d _).fun_sub (d _)
  have time : HasDerivAt (fun l : ℝ => l/r^2) (1/r^2) (r^2*L) :=
    (hasDerivAt_id' _).div_const _
  have map : MapsTo (fun l : ℝ => l/r^2) Λphys Λ := fun l hl =>
    ⟨(le_div_iff₀ (sq_pos_of_pos rp)).mpr (by linarith only [hl.1]),
      (div_le_iff₀ (sq_pos_of_pos rp)).mpr (by linarith only [hl.2])⟩
  have cancel : r^2*L/r^2 = L := by field_simp
  have t := dl.comp_of_eq (r^2*L) time.hasDerivWithinAt map cancel.symm
  have eq : (p .repelling-p .attracting)*(1/r^2) =
      r*(responseColumn U r (Y .repelling) (0,L)-responseColumn U r (Y .attracting) (0,L)) := by
    unfold p responseColumn; field_simp [rp.ne']
  have ff : split (innerFlowReading r Y) r =
      (fun l : ℝ => Y .repelling (0,l)-Y .attracting (0,l)) ∘ (fun l : ℝ => l/r^2) := by
    funext l; simp [split,innerFlowReading]
  rw [ff,← eq]
  exact t

/-- Two genuine trajectories, both read at the identical physical
section. The exact Green identity for the physical split derivative
contains both independent outer endpoint columns and both integrals. -/
theorem two_wing_response {φ : ℝ → ℝ} {d K B Bₗₗ : ℝ} {Y : Wing → Plane → ℝ}
    (g : ∀ w, InnerFlowWing J φ U w d r K B Bₗₗ (Y w))
    (variation : ∀ w, FlowResponse J U w r (Y w)) (valid : U.valid) (rp : 0 < r)
    {L t : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) (ht : t ∈ Icc 0 (U.δ/(2*r))) :
    let k := fun w => wingKernel J w r (Y w) L
    let p := fun w z => responseColumn U r (Y w) (z,L)
    let b := fun w z => responseForcing J w r (Y w) (z,L)
    derivWithin (split (innerFlowReading r Y) r) (Icc (r^2*U.Llo) (r^2*U.Lhi)) (r^2*L) / r =
      k .repelling t*p .repelling t-k .attracting t*p .attracting t -
        (∫ z in 0..t, k .repelling z*b .repelling z) +
        (∫ z in 0..t, k .attracting z*b .attracting z) := by
  have W : r^2*U.Llo < r^2*U.Lhi := mul_lt_mul_of_pos_left valid.2.1 (sq_pos_of_pos rp)
  have hL : r^2*L ∈ Icc (r^2*U.Llo) (r^2*U.Lhi) :=
    ⟨mul_le_mul_of_nonneg_left hl.1 (sq_nonneg r),mul_le_mul_of_nonneg_left hl.2 (sq_nonneg r)⟩
  rw [(flow_split_derivative g valid rp hl).derivWithin (uniqueDiffOn_Icc W _ hL)]
  dsimp only
  rw [mul_div_cancel_left₀ _ rp.ne']
  rw [actual_section_response (variation .repelling) valid rp hl ht,
    actual_section_response (variation .attracting) valid rp hl ht]
  ring

end
end RKPilot.SmallStep.CompactFold.FlowLimit
