module
public import RKPilot.GeneralTableau.FlowValueProfile
public import ActualTransverseSlopeReadback

/-! A bracket derived from the actual value profile and a unique zero
from the already verified positive transverse slope. This is a root of
the continuous split, not a root of any of the retained RK maps. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric MeasureTheory Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open scoped Topology ContDiff
noncomputable section

/-- The actual continuous split in physical units. In addition to the
literal specification's simple-root predicate, retain the closed
interval uniqueness and the stronger quantitative location. -/
structure ActualFlowRoot {ρ : Radii} (J : Data ρ) (U : Uniform) (r V CW c : ℝ)
    (Y : Wing → Plane → ℝ) (lam : ℝ) : Prop where
  value : ∀ L ∈ Icc U.Llo U.Lhi,
    |split (innerFlowReading r Y) r (r^2*L)/r^3-slopeCoefficient J*(L-center J)| ≤ V*r
  bracket :
    split (innerFlowReading r Y) r (r^2*(center J-CW*r)) < 0 ∧
    0 < split (innerFlowReading r Y) r (r^2*(center J+CW*r))
  simpleRoot : simple J (innerFlowReading r Y) r CW c lam
  interior : lam ∈ Ioo (r^2*U.Llo) (r^2*U.Lhi)
  detuningLocation : |lam/r^2-center J| ≤ (V/(2*c))*r
  physicalLocation : |lam-r^2*center J| ≤ (V/(2*c))*r^3
  matchHeight : Y .repelling (0,lam/r^2) = Y .attracting (0,lam/r^2)
  unique : ∀ mu ∈ Icc (r^2*U.Llo) (r^2*U.Lhi),
    split (innerFlowReading r Y) r mu = 0 → mu = lam

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
  {d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df a K E c V CW : ℝ} {Y : Wing → Plane → ℝ}

set_option maxHeartbeats 900000 in
/-- Once the proven value error is available, the original center and
a class-uniform positive lower slope bracket the true root. No sign
change is a premise of this theorem. -/
theorem actual_flow_root_from_profile
    (pair : TransverseMatchingPair T J φ U d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df a K E c Y)
    (rp : 0 < r) (cp : 0 < c) (CWp : 0 < CW) (lower : 2*c ≤ slopeCoefficient J)
    (margin : V < 2*c*CW)
    (window : ∀ L, |L-center J| ≤ CW*r → L ∈ Ioo U.Llo U.Lhi)
    (profile : ∀ L ∈ Icc U.Llo U.Lhi,
      |split (innerFlowReading r Y) r (r^2*L)/r^3-slopeCoefficient J*(L-center J)| ≤ V*r) :
    ∃ lam, ActualFlowRoot J U r V CW c Y lam := by
  let Δ := split (innerFlowReading r Y) r
  let I := Icc (r^2*U.Llo) (r^2*U.Lhi)
  let l := center J-CW*r
  let u := center J+CW*r
  let a₀ := slopeCoefficient J
  have rp2 := sq_pos_of_pos rp
  have rp3 := pow_pos rp 3
  have a0p : 0 < a₀ := (by positivity : 0 < 2*c).trans_le lower
  have CWrp := mul_pos CWp rp
  have lu : l < u := by unfold l u; linarith only [CWrp]
  have Llo : l ∈ Ioo U.Llo U.Lhi := window l (by
    unfold l
    rw [show center J-CW*r-center J = -(CW*r) by ring,abs_neg,abs_of_pos CWrp])
  have Lhi : u ∈ Ioo U.Llo U.Lhi := window u (by
    unfold u
    rw [show center J+CW*r-center J = CW*r by ring,abs_of_pos CWrp])
  have margin' : V*r < a₀*CW*r :=
    mul_lt_mul_of_pos_right (margin.trans_le (mul_le_mul_of_nonneg_right lower CWp.le)) rp
  have left : Δ (r^2*l) < 0 := by
    have ee := (abs_le.mp (profile l ⟨Llo.1.le,Llo.2.le⟩)).2
    change Δ (r^2*l)/r^3-a₀*(l-center J) ≤ V*r at ee
    have f : Δ (r^2*l)/r^3 < 0 := by
      unfold l at ee
      linarith only [ee,margin']
    simpa using (div_lt_iff₀ rp3).mp f
  have right : 0 < Δ (r^2*u) := by
    have ee := (abs_le.mp (profile u ⟨Lhi.1.le,Lhi.2.le⟩)).1
    change -(V*r) ≤ Δ (r^2*u)/r^3-a₀*(u-center J) at ee
    have f : 0 < Δ (r^2*u)/r^3 := by
      unfold u at ee
      linarith only [ee,margin']
    simpa using (lt_div_iff₀ rp3).mp f
  have cancel (mu : ℝ) : r^2*(mu/r^2) = mu := by field_simp [rp.ne']
  have mono : StrictMonoOn Δ I := ActualTransverseSlopeReadback.physical_split_strictMono pair rp cp
  have loc (mu : ℝ) (hmu : mu ∈ I) : mu/r^2 ∈ Icc U.Llo U.Lhi :=
    ⟨(le_div_iff₀ rp2).mpr (by linarith only [hmu.1]),
      (div_le_iff₀ rp2).mpr (by linarith only [hmu.2])⟩
  have cont : ContinuousOn Δ I := by
    intro mu hmu
    have e := pair.actual.slope (mu/r^2) (loc mu hmu)
    rw [cancel] at e
    exact e.continuousWithinAt
  have lphys : r^2*l ∈ Ioo (r^2*U.Llo) (r^2*U.Lhi) :=
    ⟨mul_lt_mul_of_pos_left Llo.1 rp2,mul_lt_mul_of_pos_left Llo.2 rp2⟩
  have uphys : r^2*u ∈ Ioo (r^2*U.Llo) (r^2*U.Lhi) :=
    ⟨mul_lt_mul_of_pos_left Lhi.1 rp2,mul_lt_mul_of_pos_left Lhi.2 rp2⟩
  have sub : Icc (r^2*l) (r^2*u) ⊆ I := Icc_subset_Icc lphys.1.le uphys.2.le
  obtain ⟨lam,hlam,hzero⟩ := intermediate_value_Icc (mul_le_mul_of_nonneg_left lu.le rp2.le)
    (cont.mono sub) (show (0:ℝ) ∈ Icc (Δ (r^2*l)) (Δ (r^2*u)) from ⟨left.le,right.le⟩)
  have inside : lam ∈ Ioo (r^2*U.Llo) (r^2*U.Lhi) :=
    ⟨lphys.1.trans_le hlam.1,hlam.2.trans_lt uphys.2⟩
  have inI : lam ∈ I := sub hlam
  have inL : lam/r^2 ∈ Ioo U.Llo U.Lhi :=
    ⟨(lt_div_iff₀ rp2).mpr (by linarith only [inside.1]),
      (div_lt_iff₀ rp2).mpr (by linarith only [inside.2])⟩
  have unique (mu : ℝ) (hm : mu ∈ I) (zero : Δ mu = 0) : mu = lam :=
    mono.injOn hm inI (zero.trans hzero.symm)
  have derivLow : c*r ≤ deriv Δ lam := by
    have q := (pair.interior (lam/r^2) inL).2
    rw [cancel] at q
    exact q
  have err := profile (lam/r^2) (loc lam inI)
  change |Δ (r^2*(lam/r^2))/r^3-a₀*(lam/r^2-center J)| ≤ V*r at err
  rw [cancel,hzero,zero_div,zero_sub,abs_neg,abs_mul,abs_of_pos a0p] at err
  have rootLoc : |lam/r^2-center J| ≤ (V/(2*c))*r := by
    have p := (le_div_iff₀ (by positivity : 0 < 2*c)).mpr (show |lam/r^2-center J| * (2*c) ≤ V*r from
      (by nlinarith only [mul_le_mul_of_nonneg_right lower (abs_nonneg (lam/r^2-center J)),err]))
    exact p.trans_eq (by ring)
  have rootPhy : |lam-r^2*center J| ≤ (V/(2*c))*r^3 := by
    rw [show lam-r^2*center J = r^2*(lam/r^2-center J) by field_simp [rp.ne'],
      abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul_of_nonneg_left rootLoc (sq_nonneg r)).trans_eq (by ring)
  have winRoot : |lam/r^2-center J| ≤ CW*r := by
    have lo : l ≤ lam/r^2 := (le_div_iff₀ rp2).mpr (by linarith only [hlam.1])
    have hi : lam/r^2 ≤ u := (div_le_iff₀ rp2).mpr (by linarith only [hlam.2])
    exact abs_le.mpr ⟨by unfold l at lo; linarith only [lo],by unfold u at hi; linarith only [hi]⟩
  have matchH : Y .repelling (0,lam/r^2) = Y .attracting (0,lam/r^2) := by
    simpa [Δ,split,innerFlowReading,sub_eq_zero] using hzero
  refine ⟨lam,⟨profile,⟨left,right⟩,?_,inside,rootLoc,rootPhy,matchH,unique⟩⟩
  refine ⟨⟨winRoot,hzero⟩,derivLow,?_⟩
  intro mu hm
  have h := window (mu/r^2) hm.1
  have he : mu ∈ I := by
    have lo := mul_lt_mul_of_pos_left h.1 rp2
    have hi := mul_lt_mul_of_pos_left h.2 rp2
    rw [cancel] at lo hi
    exact ⟨lo.le,hi.le⟩
  exact unique mu he hm.2

/-- Retain the complete inherited continuous pair, with its actual
zero-step origin, all its physical slope and response fields, and the
value/root upgrade. The auxiliary leading parabola is not a new
selection. -/
structure RootedMatchingPair {n : ℕ} {ρ : Radii} (T : Table n) (J : Data ρ)
    (φ : ℝ → ℝ) (U : Uniform) (d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df a K E c V CW : ℝ)
    (Y : Wing → Plane → ℝ) (lam : ℝ) : Prop where
  transverse : TransverseMatchingPair T J φ U d r H C ℓ B Bₗₗ Bₘ Bᵥ KΓ Kf Df a K E c Y
  wingValue : ∀ w, ∀ L ∈ Icc U.Llo U.Lhi,
    |valueColumn r (Y w) (0,L)-outward w*(slopeCoefficient J*(L-center J)/2)| ≤ (V/2)*r
  matching : ActualFlowRoot J U r V CW c Y lam

end
end RKPilot.SmallStep.CompactFold.FlowLimit
