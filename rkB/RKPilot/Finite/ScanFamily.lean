module
public import RKPilot.Finite.ScanBands

/-! On each fixed gain, centered moment and slow parameter, count roots using the maximum on the closed core and strict decrease in the chain control. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Scan
open scoped Matrix.Norms.Elementwise
variable {q d t y k z : ℝ}

structure Family (q t y : ℝ) : Prop where
  gain_mem : q ∈ qRange
  moment : t ∈ tRange
  arg : y ∈ yRange
  bands : ∀ d ∈ dRange, Bands q d t y

namespace Family
variable (r : Family q t y)
include r

theorem mem (hd : d ∈ dRange) (hz : z ∈ core) : pt q d y z ∈ box :=
  (r.bands _ hd).box_mem (core_band hz)

theorem joint :
    Continuous (fun p : dRange × core => normalized q p.1 t y p.2) := by
  let i := fun p : dRange × core => pt q p.1 y p.2
  have c : Continuous i := by unfold i pt; fun_prop
  change Continuous (F t ∘ i)
  exact (F_continuous r.moment).comp_continuous c (fun p => r.mem p.1.2 p.2.2)

theorem d_law (hd : d ∈ dRange) (hz : z ∈ core) :
    HasDerivWithinAt (fun d' => normalized q d' t y z)
      (chain t (pt q d y z)).1 dRange d := by
  obtain ⟨g,c⟩ := columns r.moment (r.mem hd hz)
  rw [← c.d_chain]
  have a : HasDerivAt (fun d' => pt q d' y z) ed d :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  apply first_within (c.along (s := dRange) (i := fun d' => pt q d' y z) (a := d) rfl a ?_)
  filter_upwards [self_mem_nhdsWithin] with d' hd'
  exact r.mem hd' hz

theorem decrease (hz : z ∈ core) :
    StrictAntiOn (fun d' => normalized q d' t y z) dRange := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..)
    (fun d hd => (r.d_law hd hz).continuousWithinAt)
  intro d hd
  have u := interior_subset hd
  have a := (r.bands d u).chain_bound z hz
  rw [((r.d_law u hz).hasDerivAt (mem_interior_iff_mem_nhds.mp hd)).deriv]
  linarith only [(abs_lt.mp a).2]

theorem low : ∃ z ∈ core, 0 < normalized q (1/2) t y z := by
  have a : 3/4 ≤ q := r.gain_mem.1
  have b : q ≤ 1+1/75000 := r.gain_mem.2
  have h : 2*q ∈ core := by constructor <;> linarith
  have e := (abs_lt.mp ((r.bands (1/2) (by constructor <;> norm_num)).height _ h)).1
  unfold error at e
  refine ⟨_,h,?_⟩
  linarith only [e,sq_nonneg (q-3/4),a]

theorem high (hz : z ∈ core) : normalized q (3/2) t y z < 0 := by
  have b : q ≤ 1+1/75000 := r.gain_mem.2
  have e := (abs_lt.mp ((r.bands (3/2) (by constructor <;> norm_num)).height _ hz)).2
  unfold error at e
  linarith only [e,mul_le_mul_of_nonneg_right b (by linarith [hz.1] : 0 ≤ z),
    sq_nonneg (z-2), hz.2]

end Family

structure Critical (q t y d z : ℝ) : Prop where
  family : Family q t y
  chain_mem : d ∈ dOpen
  max : OneQuadratic (normalized q d t y) (80*y) z
  below : ∀ v ∈ dRange, v < d → pair (lift q v t) y
  above : ∀ v ∈ dRange, d < v → stepZeros (lift q v t) y (5/2) = ∅

theorem Family.critical (r : Family q t y) : ∃ d z, Critical q t y d z := by
  obtain ⟨d,⟨hd,⟨z,hz⟩,h⟩,_⟩ :=
    family_classification (F := fun v => normalized q v t y) (top := 80*y)
      (fun v hv => (r.bands v hv).signs) r.joint (fun _ => r.decrease) r.low (fun _ => r.high)
  exact ⟨d,z,r,hd,hz,fun v hv lt => two_zeros r.arg ((h v hv).1 lt),
    fun v hv lt => no_zeros r.arg ((h v hv).2 lt)⟩

namespace Critical
variable (a : Critical q t y d z)
include a

theorem hd : d ∈ dRange := Ioo_subset_Icc_self a.chain_mem
theorem hz : z ∈ core := Ioo_subset_Icc_self a.max.1
theorem mem : pt q d y z ∈ box := a.family.mem a.hd a.hz
theorem zero : system t (pt q d y z) = 0 := quadratic_zero a.max
theorem stationary_at : stationary (lift q d t) y (kStep y z) :=
  (stationary_iff a.family.moment a.mem).mpr a.zero
theorem negative : stepCurvature (lift q d t) y (kStep y z) < 0 :=
  curvature_neg a.family.moment a.mem a.zero a.max.2.2.1
theorem unique : stepZeros (lift q d t) y (5/2) = {kStep y z} :=
  one_zero a.family.arg a.max

theorem identifies {v : ℝ} (hv : v ∈ dRange) (hk : stationary (lift q v t) y k) :
    v = d ∧ zStep y k = z := by
  have e := stationary_zero hk
  rcases lt_trichotomy v d with b|b|b
  · exact (pair_not_stationary (a.below v hv b) hk).elim
  · subst v
    rw [a.unique,mem_singleton_iff] at e
    exact ⟨rfl,e.symm ▸ inverse_z (argument_pos a.family.arg) z⟩
  rw [a.above v hv b] at e
  exact e.elim

theorem isolate {v u : ℝ} (hv : v ∈ dRange) (hu : u ∈ core)
    (e : system t (pt q v y u) = 0) : (v,u) = (d,z) := by
  have s := (stationary_iff a.family.moment (a.family.mem hv hu)).mpr e
  obtain ⟨m,n⟩ := a.identifies hv s
  rw [inverse_z (argument_pos a.family.arg)] at n
  exact Prod.ext m n

end Critical

def selected (q t y : ℝ) : Plane := Classical.epsilon fun v : Plane => Critical q t y v.1 v.2
def level (q t y : ℝ) := (selected q t y).1
def location (q t y : ℝ) := (selected q t y).2

theorem Family.chosen (r : Family q t y) :
    Critical q t y (level q t y) (location q t y) := by
  obtain ⟨d,z,h⟩ := r.critical
  exact Classical.epsilon_spec (p := fun v : Plane => Critical q t y v.1 v.2) ⟨(d,z),h⟩

end Scan

end
end RKPilot.Physical.Finite
