module
public import RKPilot.Finite.CarryOrder

/-! The order estimate applied to the selected stages, including the contained inverse. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Carry
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff
variable {w : Wing} {T : Method} {η k D d f p z : ℝ}

open Trace
variable {X Y : Plane} {V : Plane → Plane}


open Trace.Field Circle

theorem weights_eq (T : Method) (w : Wing) : (orient T w).2.1 = T.2.1 := by cases w <;> rfl

def rates (r : RK.Zone w T η k) : Rates :=
  fun i => (-w.sign*η*r.F i,η*r.G i)

theorem average_rates (r : RK.Zone w T η k) (b : Row) : average b (rates r) =
    (-w.sign*η*RK.sumRow b r.F,η*RK.sumRow b r.G) := by
  ext <;> simp only [average,rates,RK.sumRow,Fin.sum_univ_three,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem true_point (r : RK.Zone w T η k) (i : Index) :
    pointAt (orient T w) (point η r.U r.z) k (rates r) i = (r.Ui i,r.Yi i) := by
  rw [pointAt,average_rates]
  ext <;> simp only [point,RK.Zone.Ui,RK.Zone.Yi,RK.Zone.d,RK.Zone.g,RK.row,RK.Zone.f,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem true_rate (r : RK.Zone w T η k) (i : Index) :
    rates r i = oriented w.sign η r.p (pointAt (orient T w) (point η r.U r.z) k (rates r) i) := by
  have e : prey (r.Ui i) - r.Yi i = -η * r.Zi i := by
    simp only [RK.Zone.Ui,RK.Zone.Yi,RK.Zone.Zi,RK.Zone.f,prey_eq,RK.Zone.U,
      RK.startU,add_sub_cancel_left]
    cases w <;> simp only [Wing.sign] <;> ring
  rw [true_point]
  ext <;> simp only [rates,oriented,dynamics,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,
    r.F_eq,r.G_eq,e,RK.Zone.a,RK.Zone.Pi] <;> ring

theorem true_end (r : RK.Zone w T η k) :
    point η r.U r.z + k • average (orient T w).2.1 (rates r) =
    point η (RK.startU w r.Dnext) r.Znext := by
  rw [average_rates,weights_eq]
  ext <;> simp only [point,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    RK.Zone.U,RK.Zone.Dnext,RK.startU,RK.Zone.Znext,RK.Zone.value,RK.Zone.Fi,RK.Zone.Gi,
    RK.avg,prey_eq,add_sub_cancel_left] <;> cases w <;> simp only [Wing.sign] <;> ring

theorem site_of (h : X.1 ∈ box (18/100) (62/100)) (i : X.2 ∈ box (3/10) (4/10)) :
    X ∈ site := by
  norm_num [box,IntervalRat.mem_def] at h i
  constructor <;> norm_num <;> assumption

theorem stage_site (r : RK.Zone w T η k) (i : Index) : (r.Ui i,r.Yi i) ∈ site := by
  have a := r.Ui_mem i
  have b := r.Yi_mem i
  apply site_of <;> dsimp only <;> flow_bound

theorem source_site (r : RK.Zone w T η k) : point η r.U r.z ∈ site := by
  have a := r.U_mem
  have b := r.f_mem
  have c := r.z_mem
  have d := r.η_mem
  unfold RK.Zone.f at b
  apply site_of <;> simp only [point] <;> flow_bound

theorem exact_short (r : RK.Zone w T η k) (he : η ∈ slowBox) {δ : ℝ}
    (m : Moments (orient T w) δ) :
    Short (orient T w) (oriented w.sign η r.p) (point η r.U r.z) k (rates r) δ := by
  have h := rough w he r.coef
  have t (i) : pointAt (orient T w) (point η r.U r.z) k (rates r) i ∈ site :=
    (true_point r i).symm ▸ stage_site r i
  refine ⟨h,fun i => (by rw [true_rate]; exact h.speed _ (t i)),fun i =>
    (r.tab.near.small i).le.trans (by norm_num),?_,m,source_site r,t,true_rate r,r.step.1⟩
  rw [weights_eq]
  simp only [abs_of_nonneg (r.tab.nonneg _),r.tab.order.2.1]
  norm_num

namespace Ride
variable {Z g : ℝ → ℝ} {x : ℝ} (h : Ride w η p k x Z g)
include h

theorem physical (he : η ∈ slowBox) (hk : k ∈ stepRange) :
    flight (oriented w.sign η p) k (fun t => point η (sourceU w (g t)) (Z (g t))) := by
  refine ⟨hk.1.le,fun t ht => ?_⟩
  have m := h.travel ht
  have a := turn_positive w (turn_across (h.region m))
  have b := band_last (tube_band (h.z m))
  have r := (progress_pos he a b).ne'
  have e := (point_deriv he a (last_height b) (h.sol _ m)).scomp t
    (h.move t ht).hasDerivWithinAt h.travel
  apply e.congr_deriv
  rw [smul_smul,mul_div_cancel₀ _ r]
  rfl

theorem physical_site (he : η ∈ slowBox) :
    MapsTo (fun t => point η (sourceU w (g t)) (Z (g t))) (Icc 0 k) site := by
  intro t ht
  have i := h.region (h.travel ht)
  have u := Higher.U_range w i
  have f := Higher.f_range w i
  have d := slow_rat he
  have z := band_box (tube_band (h.z (h.travel ht)))
  apply site_of <;> simp only [point] <;> flow_bound

end Ride

end Carry

end
end RKPilot.Physical.Finite
