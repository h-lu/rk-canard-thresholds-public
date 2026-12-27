module
public import RKPilot.StatementA
public import RKPilot.Scalar
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace RKPilot.Physical
open Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

theorem lift_orderTwo (q d t : ℝ) : SmallStep.orderTwo (lift q d t) :=
  ⟨(lift_moments q d t).1,(lift_moments q d t).2.1,(lift_moments q d t).2.2.1⟩
theorem selected_attacks {T : Method} {y k : ℝ}
    (f : ∃! L, flowMatch y L) (m : ∃! L, mapMatch T y k L) :
    flowMatch y (Lf y) ∧ mapMatch T y k (Lh T y k) ∧
    ∀ f' m', flowMatch y f' → mapMatch T y k m' →
      displacement T y k = attack (eta y) m' - attack (eta y) f' := by
  have hf := Classical.epsilon_spec f.exists
  have hm := Classical.epsilon_spec m.exists
  refine ⟨hf, hm, ?_⟩
  intro f' m' hf' hm'
  rw [f.unique hf' hf, m.unique hm' hm]
  unfold displacement attack Lh Lf
  ring

def normalizedFactor (y k : ℝ) :=
  (3/2048 : ℝ)^6*((2/3)/(9/20))*(u/(9/20))^4*(2539107/104857600000)*k^2*y*e^2
def normalized (q d t y z : ℝ) :=
  let k := kStep y z
  (Lh (lift q d t) y k-Lf y)/normalizedFactor y k

def physicalFactor (y k : ℝ) := eta y*cp*normalizedFactor y k

theorem physicalFactor_pos {y k : ℝ} (hy : 0 < y) (hk : 0 < k) :
    0 < physicalFactor y k := by
  unfold physicalFactor eta cp normalizedFactor u e
  positivity

theorem physical_normalization {q d t y k : ℝ} (hy : 0 < y) (hk : 0 < k) :
    displacement (lift q d t) y k = physicalFactor y k * normalized q d t y (zStep y k) := by
  have back : kStep y (zStep y k) = k := by unfold kStep zStep e; field_simp
  have hN : 0 < normalizedFactor y k := by unfold normalizedFactor u e; positivity
  simp only [physicalFactor, normalized, back, displacement]
  field_simp

/-- At a zero the derivative of the positive normalization drops out. -/
theorem crossing_at_root {q d t y k s : ℝ} (hy : 0 < y) (hk : 0 < k)
    (hz : normalized q d t y (zStep y k) = 0)
    (slope : HasDerivAt (normalized q d t y) s (zStep y k)) :
    HasDerivAt (displacement (lift q d t) y) (physicalFactor y k*(s*(y/e))) k ∧
      0 < physicalFactor y k * (y/e) := by
  have hz' : HasDerivAt (zStep y) (y/e) k := by
    change HasDerivAt (fun x : ℝ => y*x/e) (y/e) k
    simpa only [mul_one] using ((hasDerivAt_id' k).const_mul y).div_const e
  have hP : DifferentiableAt ℝ (physicalFactor y) k := by
    unfold physicalFactor normalizedFactor
    fun_prop
  have h := hP.hasDerivAt.mul (slope.comp k hz')
  simp only [Function.comp_apply,hz,mul_zero,zero_add] at h
  refine ⟨h.congr_of_eventuallyEq ?_,mul_pos (physicalFactor_pos hy hk) (div_pos hy (by norm_num [e]))⟩
  filter_upwards [lt_mem_nhds hk] with k' hk'
  exact physical_normalization hy hk'

theorem physical_zero_iff {q d t y k : ℝ} (hy : 0 < y) (hk : 0 < k) :
    displacement (lift q d t) y k = 0 ↔ normalized q d t y (zStep y k) = 0 := by
  rw [physical_normalization hy hk, mul_eq_zero]
  simp [(physicalFactor_pos hy hk).ne']

theorem normalized_domain {y k : ℝ} (hy : y ∈ yRange) :
    4 ≤ 80*y ∧ (k ∈ stepRange ↔ zStep y k ∈ Ioc 0 (80*y)) := by
  have half : 1/2 ≤ y := hy.1
  have pos : 0 < 32*y := by linarith
  have z : zStep y k = (32*y)*k := by unfold zStep e; ring
  have zmax : 80*y = (32*y)*(5/2) := by ring
  change 4 ≤ 80*y ∧ (0 < k ∧ k ≤ 5/2 ↔ 0 < zStep y k ∧ zStep y k ≤ 80*y)
  rw [z,zmax, mul_le_mul_iff_right₀ pos, mul_pos_iff_of_pos_left pos]
  exact ⟨by linarith, Iff.rfl⟩

/-- The two coefficients in the right trace are identifiable from the
specified lift on its admitted chain interval. -/
theorem trace_coefficients_unique {q t y B T B' T' : ℝ}
    (a : ∀ d ∈ dRange, Tendsto (fun k => displacement (lift q d t) y k / k^2)
      (𝓝[>] 0) (𝓝 (B+δ₀*d*T)))
    (b' : ∀ d ∈ dRange, Tendsto (fun k => displacement (lift q d t) y k / k^2)
      (𝓝[>] 0) (𝓝 (B'+δ₀*d*T'))) : B = B' ∧ T = T' := by
  have same (d) (hd : d ∈ dRange) := tendsto_nhds_unique (a d hd) (b' d hd)
  have lo := same (1/2) (by constructor <;> norm_num)
  have hi := same (3/2) (by constructor <;> norm_num)
  norm_num [δ₀] at lo hi
  constructor <;> linarith

end
end RKPilot.Physical
