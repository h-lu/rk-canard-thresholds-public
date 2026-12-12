module
public import RKPilot.Finite.RKAttack
public import RKPilot.Finite.CircleChart
public import RKPilot.Finite.CircleColumns

/-! The selected RK time map in the same scaled chart as the completed flow. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

structure Setup where
  w : Wing
  T : Method
  η : ℝ
  k : ℝ
  tab : RK.Table w T
  slow : η ∈ slowBox
  slow_lt : η < 1/500000
  step : k ∈ stepRange

abbrev rawArc := Icc (-54/100:ℝ) 0

theorem window_arc : window ⊆ rawArc := Icc_subset_Icc le_rfl (by norm_num)
theorem overlap_window {x : ℝ} (hx : overlap x) : x ∈ window :=
  ⟨by linarith [hx.1],by linarith [hx.2]⟩

namespace Setup
variable (r : Setup) {x y z v p q : ℝ} {X Y : Plane}

def lifted (w : Wing) {q d t y k : ℝ} (hq : q ∈ qRange) (hd : d ∈ dRange)
    (ht : t ∈ tRange) (hy : y ∈ yRange) (hk : k ∈ stepRange) : Setup :=
  ⟨w,lift q d t,eta y,k,.lifted w hq hd ht,slow_mem hy,(RK.slow_strict hy).2,hk⟩

def attackAt (p : ℝ) := chartAttack r.η p
def origin (p : ℝ) (X : Plane) := RK.atSource r.w r.η p (distU X.1) X.2
def motion (p : ℝ) (X : Plane) := r.η * (RK.mean r.w r.T r.η p r.k (distU X.1) X.2).1 / width
def discrete (p : ℝ) (X : Plane) : Plane :=
  (X.1 + r.k*r.motion p X, RK.nextZ r.w r.T r.η p r.k (distU X.1) X.2)
def exactFlow (p : ℝ) := arrive r.w r.η p r.k

theorem apos (hp : p ∈ pBox) : 0 < r.attackAt p := a_pos r.slow hp
theorem epos : 0 < r.η := slow_pos r.slow
theorem kpos : 0 < r.k := r.step.1

theorem origin_eq (hp : p ∈ pBox) (X : Plane) :
    r.origin p X = physicalPoint r.w r.η (r.attackAt p) (unscale (r.attackAt p) X) := by
  have a := r.apos hp
  unfold attackAt at *
  simp only [origin,RK.atSource,RK.startU,physicalPoint,unscale,source_eq]
  ext
  · rfl
  · field_simp

theorem origin_chart (hp : p ∈ pBox) (X : Plane) :
    inChart r.w r.η (r.attackAt p) (r.origin p X) = unscale (r.attackAt p) X := by
  rw [r.origin_eq hp]
  have a := r.apos hp
  have e := r.epos
  have j : r.w.sign ≠ 0 := by cases r.w <;> norm_num [Wing.sign]
  ext
  · simp only [inChart,physicalPoint,unscale,sourceU,width]; field_simp; ring
  · simp only [inChart,physicalPoint,unscale]; field_simp; ring

def data (hp : p ∈ pBox) (hx : x ∈ rawArc) (hz : z ∈ tube) : RK.Zone r.w r.T r.η r.k :=
  ⟨p,distU x,z,r.tab,⟨r.epos,r.slow_lt⟩,hp,⟨r.kpos.le,r.step.2⟩,
    by unfold distU width; constructor <;> linarith [hx.1,hx.2],⟨by linarith [hz.1],hz.2⟩⟩

theorem data_next (hp : p ∈ pBox) (hx : x ∈ rawArc) (hz : z ∈ tube) :
    (r.discrete p (x,z)).2 = (r.data hp hx hz).Znext ∧
      distU (r.discrete p (x,z)).1 = (r.data hp hx hz).Dnext := by
  let a := r.data hp hx hz
  have e : (RK.mean r.w r.T r.η p r.k (distU x) z).2 / 30 = a.Gi := by
    simp only [RK.Zone.Gi,RK.avg,RK.Zone.G,RK.mean,RK.Zone.X,RK.product,RK.sumRow,
      Finset.sum_div,mul_div_assoc]
    rfl
  constructor
  · change z+r.k*(RK.mean r.w r.T r.η p r.k (distU x) z).2/30 - 2*distU x*r.k*a.Fi +
      r.η*r.k*r.k*a.Fi*a.Fi = z+r.k*(a.Gi-2*distU x*a.Fi+r.η*r.k*a.Fi*a.Fi)
    rw [mul_div_assoc,e]
    ring
  · change distU (x+r.k*(r.η*a.Fi/width)) = distU x - r.η*r.k*a.Fi
    unfold distU width; ring

theorem original (hp : p ∈ pBox) (hx : X.1 ∈ rawArc) (hz : X.2 ∈ tube) (Y : Plane) :
    originalStep r.T r.w r.η (r.attackAt p) r.k (r.origin p X) Y ↔
      Y = r.origin p (r.discrete p X) := by
  have e := (r.data hp hx hz).original Y
  have eq := r.data_next hp hx hz
  rw [← eq.1,← eq.2] at e
  exact e

theorem discrete_fst (hp : p ∈ pBox) (hx : x ∈ rawArc) (hz : z ∈ tube) :
    inc (x,z) (r.discrete p (x,z)) = r.k * (r.η*(r.data hp hx hz).Fi/width) := by
  rw [inc,discrete]; simp only [add_sub_cancel_left]; rfl

theorem discrete_snd (hp : p ∈ pBox) (hx : x ∈ rawArc) (hz : z ∈ tube) :
    (r.discrete p (x,z)).2 = z + r.k*(r.data hp hx hz).value :=
  (r.data_next hp hx hz).1

theorem motion_bound (hp : p ∈ pBox) (hx : X.1 ∈ rawArc) (hz : X.2 ∈ tube) :
    r.η/20 ≤ r.motion p X ∧ r.motion p X ≤ 24/10^7 := by
  let a := r.data hp hx hz
  have l : 2/100 ≤ a.Fi := a.Fi_pos (by change _ ≤ X.2; linarith [hz.1])
  have u := a.Fi_mem
  norm_num [box,IntervalRat.mem_def] at u
  change r.η/20 ≤ r.η*a.Fi/width ∧ r.η*a.Fi/width ≤ 24/10^7
  unfold width
  have e := r.epos
  exact ⟨by linarith [mul_le_mul_of_nonneg_left l e.le],
    by linarith [mul_le_mul_of_nonneg_left u.2 e.le,r.slow.2]⟩

end Setup

end Circle

end
end RKPilot.Physical.Finite
