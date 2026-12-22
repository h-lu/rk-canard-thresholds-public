module
public import RKPilot.Finite.CircleRKDiff

/-! The unwrapped mixture coincides with circleStepBase under the original affine change of coordinates. -/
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

def mix (p : ℝ) (X : Plane) :=
  r.exactFlow p X + gate X.1 • (r.discrete p X - r.exactFlow p X)

theorem mix_inactive (p : ℝ) (h : gate X.1 = 0) : r.mix p X = r.exactFlow p X := by
  simp [mix,h]

theorem mix_overlap (p : ℝ) (h : overlap X.1) : r.mix p X = r.discrete p X := by
  rw [mix,gate_one h,one_smul,add_sub_cancel]

theorem mix_snd (p : ℝ) (X : Plane) : (r.mix p X).2 =
    (1-gate X.1)*(r.exactFlow p X).2 + gate X.1*(r.discrete p X).2 := by
  simp only [mix,Prod.snd_add,Prod.smul_snd,smul_eq_mul,Prod.snd_sub]; ring

theorem mix_inc (p : ℝ) (X : Plane) : inc X (r.mix p X) =
    (1-gate X.1)*inc X (r.exactFlow p X) + gate X.1*inc X (r.discrete p X) := by
  simp only [mix,inc,Prod.fst_add,Prod.smul_fst,smul_eq_mul,Prod.fst_sub]; ring

theorem keeps (hp : p ∈ pBox) (hz : X.2 ∈ inside) : (r.mix p X).2 ∈ inside := by
  have h : (r.exactFlow p X).2 ∈ inside := (journey r.w r.slow hp r.step
    (inside_tube hz)).interior r.slow hp hz _ (right_mem_Icc.mpr r.kpos.le)
  by_cases a : gate X.1 = 0
  · rw [r.mix_inactive p a]; exact h
  have d := r.trap_discrete hp (gate_window a) (inside_tube hz) le_rfl le_rfl hz
  have lo := (gate_mem X.1).1
  have hi := sub_nonneg.mpr (gate_mem X.1).2
  rw [r.mix_snd]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h.1 hi,mul_le_mul_of_nonneg_left d.1 lo]
  · linarith only [mul_le_mul_of_nonneg_left h.2 hi,mul_le_mul_of_nonneg_left d.2 lo]

theorem step_base (hp : p ∈ pBox) (hx : phase X.1 = X.1) (hz : X.2 ∈ tube) (Y : Plane) :
    circleStepBase r.T r.w r.η (r.attackAt p) r.k (unscale (r.attackAt p) X) Y ↔
      Y = unscale (r.attackAt p) (r.mix p X) := by
  have h : X.1 ∈ patch := by
    have a := phase_in X.1
    rw [hx] at a
    constructor <;> linarith [a.1,a.2]
  let U := unscale (r.attackAt p)
  have cc (C) : timeStep (completedField r.w r.η (r.attackAt p)) r.k (U X) C ↔
      C = U (r.exactFlow p X) :=
    timeStep_unscaled r.w r.slow hp r.step h hz _ (.inl rfl) C
  have ψx : ψ (U X).1 = gate X.1 := (gate_eq X.1).trans (congrArg gate hx)
  by_cases ng : gate X.1 = 0
  · have e := ψx.trans ng
    rw [r.mix_inactive p ng]
    constructor
    · rintro ⟨C,c,g⟩
      exact (g.resolve_right (fun w => w.1 e)).2.trans ((cc C).mp c)
    · intro hy
      exact ⟨_,(cc _).mpr rfl,Or.inl ⟨e,hy⟩⟩
  have act := gate_window ng
  have a : ψ (U X).1 ≠ 0 := ψx.symm ▸ ng
  have rr (P) : timeStep (inwardField r.w r.η (r.attackAt p)) r.k (U X) P ↔
      P = U (r.exactFlow p X) :=
    timeStep_unscaled r.w r.slow hp r.step h hz _ (.inr ⟨rfl,act⟩) P
  have tt (Z) : originalStep r.T r.w r.η (r.attackAt p) r.k
      (physicalPoint r.w r.η (r.attackAt p) (U X)) Z ↔ Z = r.origin p (r.discrete p X) := by
    unfold U
    rw [← r.origin_eq hp]
    exact r.original hp (window_arc act) hz Z
  have out : U (r.mix p X) =
      U (r.exactFlow p X) + ψ (U X).1 •
        (inChart r.w r.η (r.attackAt p) (r.origin p (r.discrete p X))-U (r.exactFlow p X)) := by
    rw [ψx,r.origin_chart hp]
    ext <;> simp [U,unscale,mix]
    ring
  constructor
  · rintro ⟨C,c,g⟩
    obtain ⟨_,P,Z,pi,ti,fin⟩ := g.resolve_left (fun w => a w.1)
    rw [fin,(cc C).mp c,(rr P).mp pi,(tt Z).mp ti]
    exact out.symm
  · intro hy
    exact ⟨_,(cc _).mpr rfl,Or.inr ⟨a,_,_,(rr _).mpr rfl,(tt _).mpr rfl,hy.trans out⟩⟩

end Setup

end Circle

end
end RKPilot.Physical.Finite
