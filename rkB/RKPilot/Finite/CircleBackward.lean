module
public import RKPilot.Finite.CircleExtension
public import RKPilot.Finite.CircleInlet

/-! The true incoming graph as the unique bounded-height backward orbit. Both weighted contraction criteria are verified. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

namespace Setup
variable (r : Setup) {x y z v p q : ℝ} {X Y : Plane}

open Backward Recurrence

def scaleH (c : Scale) := r.k*(1/1000+42/10^7*c.K)
def scaleV (c : Scale) := 1-25/1000*r.k+r.k*22/c.K

theorem controls (hp : p ∈ pBox) (x : ℝ) (c : Scale) :
    c.Control (dynamical r.w) (r.query p x) (r.scaleH c) (r.scaleV c) := by
  let g := fun X : Plane => (X.1,saturate (c.K*X.2))
  have f (X Y : Plane) : |(g X).2-(g Y).2| ≤ c.K*‖X-Y‖ := by
    refine (sat_lip (c.K*X.2) (c.K*Y.2)).trans ?_
    rw [← mul_sub,abs_mul,abs_of_pos c.kp]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) c.kp.le
  have b (X Y : Plane) : |(g X).1-(g Y).1| ≤ ‖X-Y‖ := le_max_left ..
  have e (X Y : Plane) := r.estimate hp hp (X := g X) (Y := g Y) (sat_tube _) (sat_tube _)
  constructor
  · intro X Y
    rw [Scale.horiz,Scale.horiz,r.dynamical_eq hp,r.dynamical_eq hp]
    have a := (e X Y).horiz
    rw [sub_self,abs_zero,mul_zero,mul_zero,add_zero] at a
    refine a.trans ?_
    unfold scaleH
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [b X Y,f X Y]) r.kpos.le
  · intro X Y
    rw [Scale.vert,Scale.vert,r.dynamical_eq hp,r.dynamical_eq hp,← sub_div,abs_div,abs_of_pos c.kp,
      div_le_iff₀ c.kp]
    have a := (e X Y).vert
    rw [sub_self,abs_zero,mul_zero,mul_zero,add_zero] at a
    refine a.trans ?_
    have m : r.scaleV c*‖X-Y‖*c.K =
        (1-25/1000*r.k)*(c.K*‖X-Y‖)+r.k*(22*‖X-Y‖) := by
      have k := c.kp
      unfold scaleV
      field_simp
    rw [m]
    exact add_le_add (mul_le_mul_of_nonneg_left (f X Y) (by linarith [r.step.2]))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (b X Y) (by norm_num)) r.kpos.le)

theorem light_ok (hp : p ∈ pBox) (x : ℝ) :
    StrictAt (light r.step) (dynamical r.w) (r.query p x)
      (66/10000*r.k) (1-78/10000*r.k) := by
  refine ⟨_,_,?_,?_,?_,?_,r.controls hp x (light r.step)⟩ <;>
    simp only [scaleH,scaleV,light] <;> linarith [r.step.1,r.step.2]

theorem heavy_ok (hp : p ∈ pBox) (x : ℝ) :
    StrictAt (heavy r.step) (dynamical r.w) (r.query p x)
      (115/10000*r.k) (1-15/1000*r.k) := by
  refine ⟨_,_,?_,?_,?_,?_,r.controls hp x (heavy r.step)⟩ <;>
    simp only [scaleH,scaleV,heavy] <;> linarith [r.step.1,r.step.2]

def target : Query →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ Params ℝ

theorem backward_history (hp : p ∈ pBox) (x : ℝ) :
    ∃ u : ℕ → Plane, Fits (atParam (back target (dynamical r.w)) (r.query p x)) u ∧
      (dynamical r.w (r.query p x,u 0)).2 = r.inlet p x ∧ ∃ M ≥ (0:ℝ), ∀ i : ℕ, ‖u i‖ ≤ (i+1:ℝ)*M := by
  let f := r.proj p (r.inlet p)
  have a := r.inlet_spec hp
  have b := (r.proj_bijective hp a.toAdmissible).surjective
  let X := fun i : ℕ => (Function.invFun f)^[i] x
  have e (i : ℕ) : f (X (i+1)) = X i := by
    unfold X
    rw [Function.iterate_succ_apply']
    exact Function.rightInverse_invFun b _
  let u := fun i => (X i,r.inlet p (X i))
  have v (i : ℕ) : r.advance p (u (i+1)) = u i := by
    apply Prod.ext (e i)
    exact (a.image (X (i+1))).trans (congrArg _ (e i))
  have w (i : ℕ) : dynamical r.w (r.query p x,u i) =
      (inc (u i) (r.advance p (u i)),(r.advance p (u i)).2) := by
    rw [r.dynamical_eq hp,sat_id (a.strip (X i))]
  refine ⟨fun i => u (i+1),?_,by rw [w 1,v 0]; rfl,?_⟩
  · intro i
    change ((if i=0 then x else (u ((i-1)+1)).1)-(dynamical r.w (r.query p x,u (i+1))).1,
      (dynamical r.w (r.query p x,u (i+1+1))).2) = u (i+1)
    rw [w,w,v i,v (i+1)]
    refine Prod.ext ?_ rfl
    cases i with
    | zero => simp [u,X,inc]
    | succ i => simp only [Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one,inc]; ring
  let H := fun t => |f t-t|
  have cont : Continuous H := by
    have z : LipschitzWith 1 (fun t => f t-t) :=
      lipschitzWith_iff_norm_sub_le.mpr fun s t =>
        ((r.along_graph hp a.toAdmissible s t).1).trans (mul_le_mul_of_nonneg_right
          (by norm_num; linarith [r.step.2]) (abs_nonneg _))
    exact z.continuous.abs
  have per : Function.Periodic H 2 := fun t => by
    unfold H
    rw [show f (t+2) = f t+2 from (r.proj_period p a.toAdmissible t).1]
    simp
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).bddAbove_image cont.continuousOn
  let M := max C (|x|+1)
  have j : |x|+1 ≤ M := le_max_right ..
  have m : 0 ≤ M := by linarith [abs_nonneg x]
  refine ⟨2*M,by positivity,fun i => ?_⟩
  have B (i : ℕ) : |X i| ≤ (i+1:ℝ)*M := by
    induction i with
    | zero =>
      change |x| ≤ _
      push_cast
      linarith
    | succ i ih =>
      have s : H (X (i+1)) ≤ M := by
        rw [← periodic_phase per]
        exact le_trans (hC (mem_image_of_mem _ (Ico_subset_Icc_self (phase_in _)))) (le_max_left ..)
      unfold H at s
      rw [e i] at s
      push_cast
      linarith only [ih,s,abs_sub_abs_le_abs_sub (X (i+1)) (X i),
        abs_sub_comm (X (i+1)) (X i)]
  have c := a.strip (X (i+1))
  apply max_le
  · have t := B (i+1)
    push_cast at t
    exact t.trans (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) m])
  change |r.inlet p (X (i+1))| ≤ _
  rw [abs_le]
  constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) m,c.1,c.2,abs_nonneg x]

end Setup

end Circle

end
end RKPilot.Physical.Finite
