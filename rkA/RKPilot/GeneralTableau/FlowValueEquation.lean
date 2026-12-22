module
public import RKPilot.GeneralTableau.FlowTransverseInterface

/-! A value equation on the very same actual continuous trajectories.
Subtract the fold parabola, not a replacement solution. Put the exact
nonlinear quotient error into the forcing of a constant model normal
rate 4z. This leaves an exact, rather than an asymptotic, Green identity
on the entire selected interval. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric MeasureTheory Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning
open scoped Topology ContDiff
noncomputable section

def foldParabola (z : ℝ) : ℝ := z^2-1/2

def valueColumn (r : ℝ) (Y : Plane → ℝ) (p : Plane) : ℝ :=
  (Y p/r^2-foldParabola p.1)/r

def valueForcing {ρ : Radii} (J : Data ρ) (w : Wing) (r : ℝ)
    (Y : Plane → ℝ) (p : Plane) : ℝ :=
  (outward w*((flowRates J w r Y p).2/r)/dividedFast J w r Y p-2*p.1)/r
    -4*p.1*valueColumn r Y p

/-- The unsigned leading value forcing before division by the limiting
fast speed 1/2. All seven original coefficients appear. -/
def valuePolynomial {ρ : Radii} (J : Data ρ) (L z : ℝ) : ℝ :=
  -L+J.1 4*z^2+J.1 5*foldParabola z+J.1 6 -
    2*z^2*(J.1 0*z^2+J.1 1*foldParabola z+J.1 2+J.1 3*L)

def modelValueForcing {ρ : Radii} (J : Data ρ) (w : Wing) (L z : ℝ) : ℝ :=
  2*outward w*valuePolynomial J L z

/-- The true physical slow/fast remainders, with all four actual arguments. -/
def fastValueRemainder {ρ : Radii} (J : Data ρ) (p : Plane × Plane) : ℝ :=
  (extend J.2.1 (coords p.1 p.2.1 p.2.2)).re

def slowValueRemainder {ρ : Radii} (J : Data ρ) (p : Plane × Plane) : ℝ :=
  (extend J.2.2 (coords p.1 p.2.1 p.2.2)).re

variable {ρ : Radii} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
  {w : Wing} {r d K B Bₗₗ : ℝ} {Y : Plane → ℝ}

/-- The actual fast and slow rates, expanded through their first
weighted correction with the actual ordinate still in both jets. -/
theorem actual_value_jet_identities (rp : 0 < r) (p : Plane) :
    let z := p.1
    let L := p.2
    let u := Y p/r^2
    let s := flowState w r Y p
    dividedFast J w r Y p =
      1/2-r*valueColumn r Y p+
        r*outward w*z*(J.1 0*z^2+J.1 1*u+J.1 2+J.1 3*L)+fastValueRemainder J s/r^2 ∧
    outward w*((flowRates J w r Y p).2/r) =
      z+r*outward w*(-L+J.1 4*z^2+J.1 5*u+J.1 6)+
        outward w*slowValueRemainder J s/r := by
  dsimp only
  constructor
  · unfold dividedFast flowRates physicalRates parts valueColumn foldParabola fastValueRemainder
    simp only [flowState,innerPoint,coords]
    cases w <;> simp only [outward] <;> field_simp [rp.ne'] <;> ring
  · unfold flowRates physicalRates parts slowValueRemainder
    simp only [flowState,innerPoint,coords]
    cases w <;> simp only [outward] <;> field_simp [rp.ne'] <;> ring

/-- Exact forcing error: one actual fast-divisor error, one actual
height correction, and the scaled analytic remainders. No normal
linearization about a graph not present in the selected pair. -/
theorem actual_value_forcing_algebra (rp : 0 < r) (p : Plane)
    (ap : 0 < dividedFast J w r Y p) :
    let z := p.1
    let L := p.2
    let A := dividedFast J w r Y p
    let v := valueColumn r Y p
    let u := Y p/r^2
    let s := flowState w r Y p
    valueForcing J w r Y p-modelValueForcing J w L z =
      (1/A-2)*(2*z*v+outward w*valuePolynomial J L z)+
      (outward w*(J.1 5-2*J.1 1*z^2)*(u-foldParabola z)+
        outward w*slowValueRemainder J s/r^2-2*z*fastValueRemainder J s/r^3)/A := by
  let z := p.1
  let L := p.2
  let A := dividedFast J w r Y p
  let v := valueColumn r Y p
  let u := Y p/r^2
  let s := flowState w r Y p
  let m := outward w*valuePolynomial J L z
  let err := outward w*(J.1 5-2*J.1 1*z^2)*(u-foldParabola z)+
    outward w*slowValueRemainder J s/r^2-2*z*fastValueRemainder J s/r^3
  obtain ⟨hf,hg⟩ := actual_value_jet_identities (J := J) (w := w) (Y := Y) rp p
  change A = _ at hf
  have h : (outward w*((flowRates J w r Y p).2/r)-2*z*A)/r = 2*z*v+m+err := by
    rw [hg,hf]
    unfold m err valuePolynomial v u z L s valueColumn foldParabola
    field_simp [rp.ne']
    ring
  have aNe : A ≠ 0 := ap.ne'
  change (outward w*((flowRates J w r Y p).2/r)/A-2*z)/r-4*z*v-
    modelValueForcing J w L z = (1/A-2)*(2*z*v+m)+err/A
  calc
    _ = ((outward w*((flowRates J w r Y p).2/r)-2*z*A)/r)/A-(4*z*v+2*m) := by
      have eq : modelValueForcing J w L z = 2*m := by unfold modelValueForcing m; ring
      rw [eq]
      field_simp [aNe,rp.ne']
      ring
    _ = _ := by rw [h]; ring

/-- The true positive drift holds globally, not just where the
Taylor approximation is used. -/
theorem actual_value_divisor (g : InnerFlowWing J φ U w d r K B Bₗₗ Y)
    (rp : 0 < r) {p : Plane} (hp : p ∈ innerDomain U r) :
    dividedFast J w r Y p ∈ Icc (1/8:ℝ) 3 := by
  have speed := (g.tangent p hp).1
  change (flowRates J w r Y p).1 ∈ Icc (r^2/8) (3*r^2) at speed
  exact ⟨(le_div_iff₀ (sq_pos_of_pos rp)).mpr (by linarith only [speed.1]),
    (div_le_iff₀ (sq_pos_of_pos rp)).mpr speed.2⟩

/-- Exact spatial derivative, also at the two admitted faces. -/
theorem actual_value_variation (g : InnerFlowWing J φ U w d r K B Bₗₗ Y)
    (rp : 0 < r) {L z : ℝ} (hl : L ∈ Icc U.Llo U.Lhi)
    (hz : z ∈ Icc 0 (U.δ/(2*r))) :
    HasDerivWithinAt (fun t => valueColumn r Y (t,L))
      (4*z*valueColumn r Y (z,L)+valueForcing J w r Y (z,L))
      (Icc 0 (U.δ/(2*r))) z := by
  have h := (spatial_slice_derivative g.regular hz hl).div_const (r^2)
  have e := (g.tangent (z,L) ⟨hz,hl⟩).2
  change fderivWithin ℝ Y (innerDomain U r) (z,L) (1,0)*
    (flowRates J w r Y (z,L)).1 = (outward w*r)*(r^2*(flowRates J w r Y (z,L)).2) at e
  have neq := (flowRates_positive g rp (show (z,L) ∈ innerDomain U r from ⟨hz,hl⟩)).ne'
  have eq : fderivWithin ℝ Y (innerDomain U r) (z,L) (1,0)/r^2 =
      outward w*((flowRates J w r Y (z,L)).2/r)/dividedFast J w r Y (z,L) := by
    unfold dividedFast
    field_simp [rp.ne',neq]
    nlinarith only [e]
  have q : HasDerivAt foldParabola (2*z) z := by
    unfold foldParabola
    convert ((hasDerivAt_id' z).pow 2).sub_const (1/2:ℝ) using 1
    ring
  have D := ((eq ▸ h).fun_sub q.hasDerivWithinAt).div_const r
  convert D using 1
  · rfl
  · unfold valueForcing
    dsimp only
    ring

/-- The exact value forcing is continuous along the actual closed wing.
No extra parameter regularity of the zero-step limit is imposed. -/
theorem actual_value_continuity {G : Set (Data ρ)} (hn : normalized G) (hj : J ∈ G)
    (g : InnerFlowWing J φ U w d r K B Bₗₗ Y)
    (rp : 0 < r)
    (domain : ∀ p ∈ innerDomain U r, coords (innerPoint w r Y p) (r^2) (r^2*p.2) ∈ disc ρ)
    {L : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) :
    ContinuousOn (fun z => valueColumn r Y (z,L)) (Icc 0 (U.δ/(2*r))) ∧
    ContinuousOn (fun z => valueForcing J w r Y (z,L)) (Icc 0 (U.δ/(2*r))) := by
  let I := Icc 0 (U.δ/(2*r))
  have line : ContinuousOn (fun z : ℝ => (z,L)) I := by fun_prop
  have map : MapsTo (fun z : ℝ => (z,L)) I (innerDomain U r) := fun z hz => ⟨hz,hl⟩
  have reg : ContinuousOn (flowRates J w r Y) (innerDomain U r) :=
    fun p hp => (physical_rates_regular hn hj (domain p hp)).continuousAt.comp_continuousWithinAt
      (flowState_continuous g p hp)
  have yc := g.regular.continuousOn.comp line map
  have qc : Continuous foldParabola := by unfold foldParabola; fun_prop
  have vcont : ContinuousOn (fun z => valueColumn r Y (z,L)) I :=
    ((yc.div_const _).sub qc.continuousOn).div_const _
  have rc := reg.comp line map
  have fc : ContinuousOn (fun z => dividedFast J w r Y (z,L)) I := rc.fst.div_const _
  have sc : ContinuousOn (fun z => outward w*((flowRates J w r Y (z,L)).2/r)) I :=
    continuousOn_const.mul (rc.snd.div_const _)
  have quot := sc.div fc (fun z hz => (show 0 < dividedFast J w r Y (z,L) from
    (by norm_num : (0:ℝ) < 1/8).trans_le (actual_value_divisor g rp (map hz)).1).ne')
  have zc : ContinuousOn (fun z : ℝ => 2*z) I := by fun_prop
  have zc' : ContinuousOn (fun z : ℝ => 4*z) I := by fun_prop
  exact ⟨vcont,((quot.sub zc).div_const _).sub (zc'.mul vcont)⟩

theorem model_value_kernel_eq (z : ℝ) :
    responseKernel (fun t => 4*t) z = modelKernel z := by
  have d (t : ℝ) : HasDerivAt (fun s : ℝ => 2*s^2) (4*t) t := by
    convert ((hasDerivAt_id' t).pow 2).const_mul (2:ℝ) using 1
    ring
  have cont : Continuous (fun t : ℝ => 4*t) := by fun_prop
  unfold responseKernel modelKernel
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (cont.intervalIntegrable ..)]
  congr 1
  ring

/-- Finite variation of constants of the actual compensated value.
The terminal value belongs to the selected wing, not a condition at
infinity. The model Gaussian is exact here because the rate error is
part of valueForcing. -/
theorem actual_value_green {G : Set (Data ρ)} (hn : normalized G) (hj : J ∈ G)
    (valid : U.valid) (g : InnerFlowWing J φ U w d r K B Bₗₗ Y)
    (rp : 0 < r)
    (domain : ∀ p ∈ innerDomain U r, coords (innerPoint w r Y p) (r^2) (r^2*p.2) ∈ disc ρ)
    {L t : ℝ} (hl : L ∈ Icc U.Llo U.Lhi) (ht : t ∈ Icc 0 (U.δ/(2*r))) :
    valueColumn r Y (0,L) =
      modelKernel t*valueColumn r Y (t,L)-
        ∫ z in 0..t, modelKernel z*valueForcing J w r Y (z,L) := by
  obtain ⟨vc,bc⟩ := actual_value_continuity hn hj g rp domain hl
  have ac : ContinuousOn (fun z : ℝ => 4*z) (Icc 0 (U.δ/(2*r))) := by fun_prop
  have e := inward_response (div_pos valid.1 (by positivity : 0 < 2*r)).le ac bc vc
    (fun z hz => actual_value_variation g rp hl hz) ht
  simp_rw [model_value_kernel_eq] at e
  exact e

/-- At the section the common parabola ordinate cancels exactly in
the literal physical splitting of StatementA. -/
theorem actual_split_value_identity (rp : 0 < r) (Y : Wing → Plane → ℝ) (L : ℝ) :
    split (innerFlowReading r Y) r (r^2*L)/r^3 =
      valueColumn r (Y .repelling) (0,L)-valueColumn r (Y .attracting) (0,L) := by
  rw [innerFlowReading_split Y rp]
  unfold valueColumn
  field_simp [rp.ne']
  ring

end
end RKPilot.SmallStep.CompactFold.FlowLimit
