module
public import RKPilot.GeneralTableau.BridgeTransportColumns

/-! The seed, centered error and inverse horizontal factors in the inner mesh. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open ActualDetuningReadback CollarDetuning
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {w : Wing}
  {S : Plane → ℝ} {d r h L t : ℝ} {q q' : Plane → Plane} {b : Plane}

/-- Fixed-target quantities expressed directly in the jets of the physical
phase image. The nonzero horizontal phase column is proved on each arc. -/
def phaseSlope (q : Plane → Plane) (b : Plane) : ℝ :=
  let v := fderiv ℝ q b (1,0)
  v.2/v.1

def phaseDetuning (J : Data ρ) (φ : ℝ → ℝ) (w : Wing) (r : ℝ) (q : Plane → Plane) (b : Plane) : ℝ :=
  let β := fderiv ℝ q b (0,1)
  (β.2-phaseSlope q b*β.1)/r^2-referenceSlope J φ (outward w*(q b).1)

def phaseMultiplier (F : Plane × ℝ → Plane) (q q' : Plane → Plane) (b : Plane) : ℝ :=
  let v := fderiv ℝ F (q b,b.2) ((0,1),0)
  v.2-phaseSlope q' b*v.1

def baseFactor (q q' : Plane → Plane) (b : Plane) : ℝ :=
  (fderiv ℝ q' b (1,0)).1 / (fderiv ℝ q b (1,0)).1

theorem phaseDetuning_eq (g : TargetChart q b) (reg : ContDiffAt ℝ 2 q b)
    (pos : 0 < (fderiv ℝ q b (1,0)).1) :
    phaseDetuning J φ w r q b = detuningColumn J φ w r g := by
  obtain ⟨sx,sy⟩ := g.columns reg pos
  unfold phaseDetuning detuningColumn phaseSlope
  rw [sy,sx]

theorem phaseMultiplier_eq (F : Plane × ℝ → Plane) (k : TargetChart q' b)
    (reg : ContDiffAt ℝ 2 q' b) (pos : 0 < (fderiv ℝ q' b (1,0)).1) :
    phaseMultiplier F q q' b = normalMultiplier F q k := by
  simp only [phaseMultiplier,normalMultiplier,phaseSlope,(k.columns reg pos).1]

theorem launch_column_bound {K : ℝ} (rp : 0 < r) (nx : outward w*t ≠ 0)
    (entry : EntranceJet J φ S (outward w*t) L (r^2) K)
    (g : TargetChart (phaseImage T J φ w d r h S 0) (t,L))
    (reg : ContDiffAt ℝ 2 (phaseImage T J φ w d r h S 0) (t,L)) :
    |detuningColumn J φ w r g| ≤ K*r^2 := by
  let q := phaseImage T J φ w d r h S 0
  have coord (l : ℝ) : (q (t,l)).1 = t := radius_base w l t
  have obs := innerExcess_derivative (J := J) (φ := φ) (w := w) rp g reg
  have eq : innerExcess J φ w r g.height ((q (t,L)).1/r) =ᶠ[𝓝 L] launchExcess J φ S (outward w*t) := by
    have line : ContinuousAt (fun l : ℝ => (t,l)) L := continuousAt_const.prodMk continuousAt_id
    filter_upwards [line.tendsto.eventually g.on_image] with l hl
    change g.height ((q (t,l)).1,l) = (q (t,l)).2 at hl
    rw [coord] at hl
    unfold innerExcess launchExcess
    rw [coord,show r*(t/r) = t by field_simp,hl]
    dsimp only
    rw [continuedReference_off_zero nx]
    change (φ (outward w*t)+r^2*S (outward w*t,l)-φ (outward w*t))/r^2-_ = _
    field_simp [rp.ne']; ring
  have result := (obs.congr_of_eventuallyEq eq.symm).deriv
  rw [← result]
  exact entry.2.2.1

def forcingCost (C M F Kt : ℝ) := 3*M+(1+C)*F*(1+Kt)

theorem centered_error {C M F Kt : ℝ} (rp : 0 < r) (r1 : r ≤ 1) (hp : 0 ≤ h) (h1 : h ≤ 1)
    (cp : 0 ≤ C) (mp : 0 ≤ M) (fp : 0 ≤ F) (kp : 0 ≤ Kt)
    (g : TargetChart q b) (k : TargetChart q' b) (law : CenteredTransport T J φ w d r h F g k)
    (up : 0 ≤ (q b).1)
    (ref : |referenceSlope J φ (outward w*(q b).1)-referenceSlope J φ (outward w*(q' b).1)| ≤ 3*M*h*r^2)
    (slope : |dividedSlope φ w r k| ≤ C)
    (height : |((q b).2-φ (outward w*(q b).1))/r^2-collarGamma J φ (outward w*(q b).1,b.2)| ≤ Kt*r) :
    |detuningColumn J φ w r k-normalMultiplier (cell T J w d (r^2) h) q k*detuningColumn J φ w r g| ≤
      forcingCost C M F Kt*r*((h*r)*(1+(q b).1/r)) := by
  let u := (q b).1
  let W := ((q b).2-φ (outward w*u))/r^2-collarGamma J φ (outward w*u,b.2)
  let c := deriv φ (outward w*(q' b).1)
  let K := fderiv ℝ k.height (target q' b) (1,0)
  have bound : |c-K/outward w| ≤ C := by
    have iden : c-K/outward w = -outward w*(dividedSlope φ w r k*r^2) := by
      unfold dividedSlope
      rw [div_mul_cancel₀ _ (sq_pos_of_pos rp).ne']
      cases w <;> simp [outward,K,c]; ring
    rw [iden,abs_mul,abs_neg,show |outward w| = 1 by cases w <;> norm_num [outward],one_mul,abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by nlinarith [mul_le_mul r1 r1 rp.le zero_le_one] : r^2 ≤ 1)).trans slope
  have hW : h*u*|W| ≤ u*(Kt*r) := mul_le_mul
    (mul_le_of_le_one_left up h1) height (abs_nonneg _) up
  have coeff : r^2+h*u*|W| ≤ (1+Kt)*(r^2+r*u) := by
    nlinarith only [hW,mul_nonneg kp (sq_nonneg r),mul_nonneg rp.le up]
  change _ ≤ |_-_|+(1+|c-K/outward w|)*(F*h*(r^2+h*u*|W|)) at law
  refine law.trans ((add_le_add ref (mul_le_mul (add_le_add le_rfl bound)
    (mul_le_mul_of_nonneg_left coeff (mul_nonneg fp hp)) (by positivity) (by positivity))).trans ?_)
  dsimp only [forcingCost,u]
  field_simp [rp.ne']
  nlinarith only [mul_nonneg (mul_nonneg mp hp) up]

/-- Two inverse factors on a fixed-L spatial Hessian. Positivity and
distortion of D refer to the actual graph projection. -/
theorem two_inverse_bound {H z m D d₀ e₀ : ℝ} (hz : 0 ≤ H*z) (err : e₀ ≤ 1)
    (damp : |m| ≤ 1-H*z/4+e₀) (near : |D-1| ≤ d₀) (range : D ∈ Icc (1/2:ℝ) (3/2)) :
    |m/D^2| ≤ 1-H*z/4+e₀+20*d₀ := by
  have dp : 0 < D := by linarith only [range.1]
  have square : 1/4 ≤ D^2 := by nlinarith only [mul_le_mul range.1 range.1 (by norm_num) dp.le]
  have inv : |1/D^2-1| ≤ 10*d₀ := by
    rw [show 1/D^2-1 = -(D-1)*(D+1)/D^2 by field_simp; ring,abs_div,abs_mul,abs_neg,
      abs_of_pos (by linarith : 0 < D+1),abs_of_pos (sq_pos_of_pos dp),div_le_iff₀ (sq_pos_of_pos dp)]
    have nonneg := (abs_nonneg (D-1)).trans near
    nlinarith only [mul_le_mul near (by linarith only [range.2] : D+1 ≤ 5/2) (by linarith) nonneg,
      mul_le_mul_of_nonneg_right square nonneg]
  have m2 : |m| ≤ 2 := by linarith
  rw [abs_div,abs_of_pos (sq_pos_of_pos dp),div_eq_mul_inv]
  calc
    _ = |m|+|m| *(1/D^2-1) := by ring
    _ ≤ |m|+2*(10*d₀) := add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)).trans
        (mul_le_mul m2 inv (abs_nonneg _) (by norm_num)))
    _ ≤ _ := by linarith

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
