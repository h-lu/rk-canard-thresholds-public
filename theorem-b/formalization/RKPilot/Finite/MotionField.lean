module
public import RKPilot.Finite.MotionSwitch

/-! Bound the clock field on the physical path and on the affine tangent used for its second variation. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Motion
open scoped Matrix.Norms.Elementwise ContDiff
namespace Flight
open Circle Operator RKPilot.Enclosure LeanCert.Core
variable {w : Wing} {b : ℝ} {η p k x z : ℝ → ℝ} {X V : Plane}

structure Inputs (η p k : ℝ → ℝ) : Prop where
  slow : Bound η (1/500000) (1/100000) (1/100000)
  tilt : Bound p 1 1 1
  step : Bound k (1/4) 1 1
  arg : η 0 ∈ slowBox
  pin : p 0 ∈ pBox
  adm : k 0 ∈ stepRange

def plain (w : Wing) (η p x z : ℝ) : Plane :=
  (η*(weight x*response (sourceU w x)/width*z+unused x*(35/100)),
    weight x*(response (sourceU w x)*rawNumer w η p x z)+
      unused x*((15/100*chartAttack η p-z)/2))

theorem plain_eq (w : Wing) (η p x z : ℝ) :
    plain w η p x z = velocity w η p (x,z) := by
  rw [velocity,vertical_eq]
  by_cases h : x ∈ ramp
  · simp only [plain,Finite.base,active,localX_eq h]
  simp [plain,Finite.base,active,weight_zero h]

theorem sign_norm (w : Wing) : |w.sign| = 1 := by cases w <;> norm_num [Wing.sign]

theorem input_switch (X V : Plane) (s : b = 0 ∨ b = 1) (h : ‖V‖ ≤ 10^7*b) :
    Bound (fun t => weight (X.1+t*V.1)) 1 (2*10^12*b) (10^26) := by
  rcases s with rfl|rfl
  · have e : V = 0 := norm_le_zero_iff.mp (by simpa using h)
    simp only [e,Prod.fst_zero,mul_zero,add_zero]
    have m := (weight_mem X.1)
    exact (Bound.real _ ((abs_of_nonneg m.1).trans_le m.2)).widen le_rfl le_rfl (by norm_num)
  rw [mul_one] at h ⊢
  exact switch_bound X.1 (le_trans (le_max_left ..) h)

theorem inverse_arg {u : ℝ → ℝ} (a : Bound u 1 (10^7*b) 0)
    (s : b = 0 ∨ b = 1) (h : 16/100 ≤ u 0) :
    Bound (fun t => (u t)⁻¹) 10 (10^9*b) (10^18) := by
  have q : 0 < u 0 := by linarith
  have i := a.inv q.ne' (d := 10) (by rw [abs_of_pos (inv_pos.mpr q),inv_le_iff_one_le_mul₀ q]; linarith)
  exact i.widen le_rfl (by ring_nf; exact le_rfl) (by rcases s with rfl|rfl <;> norm_num)

structure Spatial (w : Wing) (x : ℝ → ℝ) (b : ℝ) : Prop where
  turn : Bound (fun t => weight (x t)) 1 (2*10^12*b) (10^26)
  shift : Bound (fun t => distU (x t)) 1 (10^7*b) 0
  prey : Bound (fun t => Physical.prey (sourceU w (x t))) 4 (10^8*b) (10^16)
  reciprocal : Bound (fun t => (sourceU w (x t))⁻¹) 10 (10^9*b) (10^18)
  ratio : Bound (fun t => response (sourceU w (x t))) 10 (10^10*b) (10^19)

theorem spatial (w : Wing) (i : X.1 ∈ ramp) (s : b = 0 ∨ b = 1) (h : ‖V‖ ≤ 10^7*b) :
    Spatial w (fun t => X.1+t*V.1) b := by
  let j := fun t : ℝ => X.1+t*V.1
  have e : Bound j 1 (10^7*b) 0 := (Jet.line X.1 V.1).bound
    (show |X.1| ≤ 1 by rw [abs_le]; constructor <;> linarith [i.1,i.2]) (le_trans (le_max_left ..) h) norm_zero.le
  have d : Bound (fun t => distU (j t)) 1 (10^7*b) 0 := by
    have a := e.scale_by (-width)
    simp only [neg_mul] at a
    exact a.widen (by norm_num [width]) (by rcases s with rfl|rfl <;> norm_num [width]) (by norm_num)
  have a := source_box w i
  norm_num [box,IntervalRat.mem_def] at a
  let u := fun t => sourceU w (j t)
  have m : 16/100 ≤ u 0 ∧ u 0 ≤ 64/100 := by norm_num [u,j]; exact a
  have j₁ : Bound u 1 (10^7*b) 0 := by
    have v := (Bound.real Physical.u (a := 1) (by norm_num [Physical.u])).add (d.scale_by w.sign)
    rw [sign_norm] at v
    have g : (fun t => Physical.u + w.sign*distU (j t)) = u := funext fun _ => (source_eq w _).symm
    rw [g] at v
    exact (v.revalue (d := 1) (by rw [Real.norm_eq_abs,abs_le]
                                  constructor <;> linarith [m.1,m.2])).widen
      le_rfl (by simp) (by norm_num)
  have j₂ := (Bound.real Physical.b (a := 1) (by norm_num [Physical.b])).add j₁
  have j₃ : Bound (fun t => Physical.b+u t) 1 (10^7*b) 0 :=
    (j₂.revalue (d := 1) (by rw [Real.norm_eq_abs,abs_le]
                             unfold Physical.b
                             constructor <;> linarith [m.1,m.2])).widen le_rfl (by simp) (by norm_num)
  refine ⟨input_switch X V s h,d,?_,inverse_arg j₁ s m.1,?_⟩
  · have k := ((Bound.real 1 (a := 1) (by norm_num)).sub j₁).mul j₂
    exact k.widen (by norm_num) (by rcases s with rfl|rfl <;> norm_num)
      (by rcases s with rfl|rfl <;> norm_num)
  have v := j₁.mul (inverse_arg j₃ s (by unfold Physical.b; linarith [m.1]))
  simp only [response,div_eq_mul_inv]
  exact v.widen (by norm_num) (by rcases s with rfl|rfl <;> norm_num)
    (by rcases s with rfl|rfl <;> norm_num)

end Flight

end Motion

end
end RKPilot.Physical.Finite
