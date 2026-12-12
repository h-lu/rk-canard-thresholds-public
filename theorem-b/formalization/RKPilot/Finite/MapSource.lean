module
public import RKPilot.Finite.CircleInlet
public import RKPilot.Finite.RKTwoPoint

/-! The common plateau in physical distance coordinates and the original raw update. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

def angle (D : ℝ) := -D/width

theorem angle_dist (x : ℝ) : angle (distU x) = x := by unfold distU angle width; ring
theorem dist_angle (D : ℝ) : distU (angle D) = D := by unfold distU angle width; ring

theorem wide_plateau {D : ℝ} (h : D ∈ Ioo (418/10000) (1938/10000)) :
    overlap (angle D) := by
  unfold overlap angle width
  constructor <;> linarith [h.1,h.2]

theorem overlap_dist {x : ℝ} (h : overlap x) :
    distU x ∈ Ioo (418/10000) (1938/10000) := by
  unfold distU width
  constructor <;> linarith [h.1,h.2]

abbrev entranceBand := Ioc (418/10000:ℝ) (1/20)
abbrev corridor := Icc (0:ℝ) (1/20)

theorem entranceBand_sub {D : ℝ} (h : D ∈ entranceBand) : D ∈ Ioo (418/10000) (1938/10000) :=
  ⟨h.1,by linarith [h.2]⟩

namespace Setup
variable (r : Setup) {x y z v p q D d : ℝ} {n m : ℕ}

def point (p D z : ℝ) := RK.atSource r.w r.η p D z
def travel (p D z : ℝ) := RK.nextD r.w r.T r.η p r.k D z
def rise (p D z : ℝ) := RK.nextZ r.w r.T r.η p r.k D z
def entry (p D : ℝ) := r.inlet p (angle D)
def drift := r.η*r.k*(2/100)

theorem drift_pos : 0 < r.drift := mul_pos (mul_pos r.epos r.kpos) (by norm_num)

theorem point_eq (p D z : ℝ) : r.point p D z = r.origin p (angle D,z) := by
  simp only [point,origin,dist_angle]

theorem distance (p D z : ℝ) : r.w.sign*((r.point p D z).1-u) = D := by
  simp only [point,RK.atSource,RK.startU]
  cases r.w <;> simp [Wing.sign]

theorem entry_high (hp : p ∈ pBox) (D : ℝ) : r.entry p D ∈ inside :=
  (r.inlet_spec hp).strip _

def source (hp : p ∈ pBox) (hd : D ∈ Icc 0 (2055/10000)) (hz : z ∈ inside) :
    RK.Zone r.w r.T r.η r.k :=
  ⟨p,D,z,r.tab,⟨r.epos,r.slow_lt⟩,hp,⟨r.kpos.le,r.step.2⟩,hd,
    by constructor <;> linarith [hz.1,hz.2]⟩

theorem source_next (hp : p ∈ pBox) (hd : D ∈ Icc 0 (2055/10000)) (hz : z ∈ inside) :
    (r.source hp hd hz).Znext = r.rise p D z := by
  let a := r.source hp hd hz
  have e : (RK.mean r.w r.T r.η p r.k D z).2 / 30 = a.Gi := by
    simp only [RK.Zone.Gi,RK.avg,RK.Zone.G,RK.mean,RK.Zone.X,RK.product,RK.sumRow,
      Finset.sum_div,mul_div_assoc]
    rfl
  change z+r.k*(a.Gi-2*D*a.Fi+r.η*r.k*a.Fi*a.Fi) =
    z+r.k*(RK.mean r.w r.T r.η p r.k D z).2/30 - 2*D*r.k*a.Fi +
      r.η*r.k*r.k*a.Fi*a.Fi
  rw [mul_div_assoc,e]; ring

theorem raw_step (hp : p ∈ pBox) (hd : D ∈ Icc 0 (2055/10000)) (hz : z ∈ inside)
    (Y : Plane) :
    originalStep r.T r.w r.η (r.attackAt p) r.k (r.point p D z) Y ↔
      Y = r.point p (r.travel p D z) (r.rise p D z) :=
  (r.source hp hd hz).dom.original r.kpos.le Y

theorem raw_progress (hp : p ∈ pBox) (hd : D ∈ Icc 0 (2055/10000)) (hz : z ∈ inside) :
    r.travel p D z ≤ D-r.drift ∧ r.travel p D z < D ∧ D-3/10^6 ≤ r.travel p D z :=
  (r.source hp hd hz).progress r.kpos (show 45/1000 ≤ z by linarith [hz.1])

theorem entry_image (p : ℝ) (hd : D ∈ Ioo (418/10000) (1938/10000)) :
    r.advance p (angle D,r.entry p D) =
      (angle (r.travel p D (r.entry p D)),r.rise p D (r.entry p D)) := by
  rw [r.overlap_step p (wide_plateau hd)]
  simp only [discrete,motion,travel,rise,RK.nextD,dist_angle]
  congr 1
  unfold angle width; ring

theorem entry_step (hp : p ∈ pBox) (hd : D ∈ Ioo (418/10000) (1938/10000)) :
    r.rise p D (r.entry p D) = r.entry p (r.travel p D (r.entry p D)) := by
  have eq := (r.inlet_spec hp).image (angle D)
  change (r.advance p (angle D,r.entry p D)).2 =
    r.inlet p (r.advance p (angle D,r.entry p D)).1 at eq
  rw [r.entry_image p hd] at eq
  exact eq

theorem entry_pre (hp : p ∈ pBox) (hd : D ∈ entranceBand) (lo : D ≤ 48/1000) :
    ∃ d ∈ entranceBand, r.travel p d (r.entry p d) = D := by
  have a := (r.inlet_spec hp).toAdmissible
  obtain ⟨x,hx⟩ := (r.proj_bijective hp a).surjective (angle D)
  have e (v : ℝ) (hv : v ∈ entranceBand) :
      r.proj p (r.inlet p) (angle v) = angle (r.travel p v (r.entry p v)) :=
    congrArg Prod.fst (r.entry_image p (entranceBand_sub hv))
  have le : x ≤ angle D := by
    apply (r.proj_mono hp a).le_iff_le.mp
    rw [hx,e D hd]
    have b := r.raw_progress hp (D := D) ⟨by linarith [hd.1],by linarith [hd.2]⟩ (r.entry_high hp D)
    unfold angle width; linarith [b.2.1]
  have ge : angle (1/20) ≤ x := by
    apply (r.proj_mono hp a).le_iff_le.mp
    rw [hx,e _ (by constructor <;> norm_num)]
    have b := r.raw_progress hp (D := 1/20) (by constructor <;> norm_num) (r.entry_high hp (1/20))
    unfold angle width; linarith [b.2.2]
  have g : distU x ∈ entranceBand := by
    unfold distU angle width at *
    constructor <;> linarith [hd.1]
  refine ⟨_,g,?_⟩
  have q := e _ g
  rw [angle_dist,hx] at q
  simpa only [dist_angle] using congrArg distU q.symm

end Setup

end Circle

end
end RKPilot.Physical.Finite
