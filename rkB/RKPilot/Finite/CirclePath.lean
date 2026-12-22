module
public import RKPilot.Finite.CircleFlight
public import RKPilot.Finite.FlightUnique

/-! Local uniqueness along a given flight and short-time estimates used at the seam and on the common plateau. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

variable {w : Wing} {η p k t : ℝ} {X : Plane} {γ : ℝ → Plane}

theorem flight_unique {F : Plane → Plane} {σ : ℝ → Plane} (hg : flight F k γ)
    (hs : flight F k σ) (init : γ 0 = σ 0)
    (reg : ∀ t ∈ Icc 0 k, ContDiffAt ℝ 1 F (γ t)) : EqOn γ σ (Icc 0 k) :=
  autonomous_unique hg.2 hs.2 init reg

theorem displacement_bound {f v : ℝ → ℝ} {A : ℝ}
    (d : ∀ u ∈ Icc 0 k, HasDerivWithinAt f (v u) (Icc 0 k) u)
    (hv : ∀ u ∈ Icc 0 k, |v u| ≤ A) (ht : t ∈ Icc 0 k) :
    |f t - f 0| ≤ A*t := by
  have u := (convex_Icc (0:ℝ) k).norm_image_sub_le_of_norm_hasDerivWithin_le d hv
    (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] using u

theorem Journey.interior (j : Journey w η p k X γ) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (hx : X.2 ∈ inside) : ∀ t ∈ Icc 0 k, (γ t).2 ∈ inside := by
  have s : Solves 0 k (fun t z => vertical w η p (γ t).1 z) (fun t => (γ t).2) :=
    fun _ ht => flight_z j.law ht
  exact s.trap (by rw [j.start]; exact hx) (fun _ _ =>
    vertical_faces w he hp _ le_rfl le_rfl)

theorem Journey.x_bound (j : Journey w η p k X γ) (he : η ∈ slowBox)
    (ht : t ∈ Icc 0 k) : |(γ t).1-X.1| ≤ 24/10^7*t := by
  rw [← j.start]
  apply displacement_bound (f := fun t => (γ t).1)
    (v := fun t => η*base w (γ t).1 (γ t).2) (fun _ hu => flight_x j.law hu) _ ht
  intro y hy
  have h := tube_band (j.stays y hy)
  rw [abs_mul,abs_of_pos (slow_pos he),abs_of_pos (base_pos w (γ y).1 h)]
  exact (mul_le_mul he.2 (base_mem w _ h).2 (base_pos w _ h).le (by norm_num)).trans (by norm_num)

theorem Journey.short (j : Journey w η p k X γ) (he : η ∈ slowBox)
    (hk : k ∈ stepRange) (ht : t ∈ Icc 0 k) : |(γ t).1-X.1| ≤ 6/10^6 :=
  (j.x_bound he ht).trans (by linarith [ht.2,hk.2])

theorem Journey.on_plateau (j : Journey w η p k X γ) (he : η ∈ slowBox)
    (hk : k ∈ stepRange) (hx : X.1 ∈ window) (ht : t ∈ Icc 0 k) : (γ t).1 ∈ plateau := by
  have a := abs_le.mp (j.short he hk ht)
  constructor <;> linarith [hx.1,hx.2,a.1,a.2]

theorem Journey.z_bound (j : Journey w η p k X γ) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (ht : t ∈ Icc 0 k) : |(γ t).2-X.2| ≤ 174/1000*t := by
  rw [← j.start]
  exact displacement_bound (f := fun t => (γ t).2)
    (v := fun t => vertical w η p (γ t).1 (γ t).2) (fun _ hu => flight_z j.law hu)
    (fun _ hu => height_speed w he hp _ (j.stays _ hu)) ht

end Circle

end
end RKPilot.Physical.Finite
