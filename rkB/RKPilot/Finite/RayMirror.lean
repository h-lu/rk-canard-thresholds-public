module
public import RKPilot.Finite.RayPerturb

/-! The analytic test represents the actual numerical defect on a real neighborhood, including at distance zero. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner
open AddMonoidAlgebra Series

namespace Focus
open Pack (Book Key)
open Pack.Certificate

open Motion Scan
open scoped Matrix.Norms.Elementwise
namespace Ray

open Line (Q D Y)
open Motion.Road
variable {x v : Point} {t : ℝ} {w : Wing} {j : Plane} {b a c d f : ℝ} {r : ℂ}

variable (l : Ray t x v) {p : ℝ → ℝ} (h : Lane.Path p)
attribute [local irreducible] surface Data.trial offer

def ztest (t : ℝ) (x v : Point) (w : Wing) (b : ℝ) (j : Plane) (d f r : ℝ) :=
  S t x v w (Motion.base b+r • j)+(d+r*f)

theorem real_check {r : ℝ} (e : p (r*j.1) = P t x v (r*j.1)+(a+(r*j.1)*c)) :
    check t x v w b j a c d f r =
    Flight.residual w (point x v (r*j.1)).1.1 (point x v (r*j.1)).2.1 t
      (point x v (r*j.1)).1.2 (duration x v (r*j.1)) (p (r*j.1)) (b+r*j.2:ℝ)
      (ztest t x v w b j d f r) := by
  have k : tau j r = ((r*j.1:ℝ):ℂ) := by simp [tau]
  simp only [check,bid,incident,position,k,Q_real,D_real,Y_real,K_real,ask_real,graph_real,e,ztest]
  simp only [Complex.ofReal_add,Complex.ofReal_mul]

include l h
theorem test_eq {r : ℝ} (i : keep x v (r*j.1) = point x v (r*j.1)) :
    test (l.lane.road h w).raw (S t x v w) b j d f r =
      rawGap w (point x v (r*j.1)).1.1 (point x v (r*j.1)).2.1 t (point x v (r*j.1)).1.2
        (duration x v (r*j.1)) (p (r*j.1)) (b+r*j.2) (ztest t x v w b j d f r) := by
  have pos : Motion.base b + r • j = (r*j.1,b+r*j.2) := by
    ext <;> simp only [Motion.base, Prod.fst_add, Prod.snd_add, plane_fst, plane_snd, zero_add]
  simp only [test, Function.comp_apply, Motion.residual, shifted, ztest, pos]
  simp only [Road.raw, Lane.road, lane, place, Finite.position, Model.setup, Circle.Setup.rise,
    Circle.Setup.travel, rawGap, Flight.actual, i, duration, S]

omit l h in
theorem test_high (l : Ray t x v) (m : S t x v w (Motion.base b)+d ∈ Finite.inside)
    (j : Plane) (f : ℝ) :
    ∀ᶠ r in 𝓝 0, |ztest t x v w b j d f r| < 55/100 := by
  have i := ((Jet.along (l.trial_smooth w b) j).add (line_jet d f)).first.continuousAt.abs
  apply i.eventually_lt continuousAt_const
  simp only [zero_smul,add_zero,zero_mul,abs_lt]
  constructor <;> linarith only [m.1,m.2]

theorem mirror (a' : Probe t x v w b j a c d f)
    (u : p =ᶠ[𝓝 0] fun r => P t x v r+(a+r*c)) :
    Cauchy.Mirror (check t x v w b j a c d f)
      (test (l.lane.road h w).raw (S t x v w) b j d f) := by
  have i : Tendsto (fun r : ℝ => r*j.1) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun r : ℝ => r*j.1) 0 by fun_prop).tendsto
  have m : ∀ᶠ r : ℝ in 𝓝 0, |b+r*j.2| < 3/100 := by
    have k : |b| < 3/100 := by
      rw [abs_of_nonneg a'.loc.1]; exact lt_of_le_of_lt a'.loc.2 (by norm_num [Carry.tip])
    exact (show ContinuousAt (fun r : ℝ => b+r*j.2) 0 by fun_prop).abs.eventually_lt
      continuousAt_const (by simpa using k)
  filter_upwards [i.eventually l.near,i.eventually u,m,test_high l a'.height j f] with r hr he hD hz
  rw [real_check (p := p) he,test_eq l h hr]
  let m := point x v (r*j.1)
  have o : m ∈ Scan.box := by unfold m; rw [← hr]; exact l.box _
  have b' : Scan.Slice m.1.1 m.2.1 t m.1.2 := ⟨o.1,o.2.2.1,l.valid.moment_mem,o.2.1⟩
  have k := k_valid o.2.1 (Ioo_subset_Ioc_self o.2.2.2)
  apply rawGap_real _ hD.le ((Flight.data (panel b') (room_k (Ioc_subset_Icc_self k))).direction w)
  refine ⟨(RK.lift_nearby w o.1 o.2.2.1 l.valid.moment_mem).small,RK.slow_strict o.2.1,?_,
    ?_,hD.trans (by norm_num),hz⟩
  · have v := h.inside (r*j.1)
    constructor <;> linarith only [v.1,v.2]
  rw [abs_of_pos k.1]
  exact k.2.trans_lt (by norm_num)
end Ray


end Focus

end Inner

end
end RKPilot.Physical.Finite
