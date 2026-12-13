module
public import RKPilot.Finite.FocusClosure

/-! Read the four physical columns and conclude all sign tests from the approximation tolerances. -/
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

open Scan Motion
open scoped Matrix.Norms.Elementwise
variable {q d t y z : ℝ} {x v : Point} {f : Point → ℝ}

namespace Tracking
variable (a : Tracking t)
include a

theorem close (s : Slice x.1.1 x.2.1 t x.1.2) (h : x.2.2 ∈ Icc (1/4) 4) : Close t x := by
  have m : x ∈ Scan.box := s.box_mem h
  have b := argument_pos s.arg
  obtain ⟨f,c,e⟩ := value_germ s.moment_mem m
  have r := true_columns m c e
  have u := column_sub c (main_smooth t b)
  have q : Line t x eq₁ := by refine ⟨s,h,?_,?_,?_,?_⟩ <;> norm_num [eq₁]
  have d : Line t x ed := by refine ⟨s,h,?_,?_,?_,?_⟩ <;> norm_num [ed]
  have z : Line t x ez := by refine ⟨s,h,?_,?_,?_,?_⟩ <;> norm_num [ez]
  have y : Line t x ((1/4:ℝ) • ey) := by refine ⟨s,h,?_,?_,?_,?_⟩ <;> norm_num [ey]
  have sz := a.linear z c e
  have sd := a.linear d c e
  have sq' := a.linear q c e
  have sy := a.linear y c e
  have dd' := a.cross d c e rfl rfl
  have dq' := a.cross q c e rfl rfl
  have cc : |(fderiv ℝ (bundle (f-main t)) x ez).2| ≤ 3/10^5 := by
    rw [read_column (f := f-main t) (c.sub (main_smooth t b))]
    exact (a.closed z c e).2 rfl
  rw [u,sub_apply,r.d_slope,main_z t b] at sz cc
  rw [u,sub_apply,r.d_chain,main_d t b] at sd dd'
  rw [u,sub_apply,r.d_gain,main_q t b] at sq' dq'
  refine ⟨sz.trans (by norm_num),cc.trans (by norm_num),sd.trans (by norm_num),
    sq'.trans (by norm_num),?_,dd',dq'⟩
  rw [map_smul,u,sub_apply,r.d_slow,Prod.smul_fst,Prod.fst_sub,main_y t b,
    smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/4)] at sy
  rw [← mul_div_cancel₀ (log_y _ _ _ _ _) b.ne',← mul_sub,abs_mul,abs_of_pos b]
  have k := mul_le_mul_of_nonneg_left sy b.le
  linarith only [k,show x.1.2 ≤ 10201/10000 from s.arg.2]

theorem accurate (m : t ∈ tRange) : Accuracy t := by
  refine ⟨m,?_,fun q d y s z h => a.close s h⟩
  intro q d y s z h
  have i := trial_error s (k_valid s.arg h)
  rw [inverse_z (argument_pos s.arg)] at i
  exact (abs_sub_le _ (trial q d t y z) _).trans ((add_le_add (a.value q d y s z h) i).trans
    (by norm_num))

theorem region (m : t ∈ tRange) : Region t := (a.accurate m).region

end Tracking

end Focus

end Inner

end
end RKPilot.Physical.Finite
