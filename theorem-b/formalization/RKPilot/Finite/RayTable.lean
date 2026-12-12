module
public import RKPilot.Finite.RayBounds

/-! Entrywise motion bounds for both original orientations, with fixed quadrature weights. -/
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
variable {x v : Point} {t : ℝ} {w : Wing} (l : Ray t x v)

open Line (Q D)
def delta (t : ℝ) (x v : Point) (w : Wing) (i j : Stage) (z : ℂ) :=
  (Flight.inward w (spec (Q x v z) (D x v z) t 0)).A i j - (RK.reference w i j:ℂ)

def entry (t : ℝ) (x v : Point) (w : Wing) (i j : Stage) (r : ℝ) :=
  (orient (Physical.lift (keep x v r).1.1 (keep x v r).2.1 t) w).1 i j

theorem entry_real (q d t : ℝ) (w : Wing) (i j : Stage) :
    (Flight.inward w (spec q d t 0)).A i j =
      ((orient (Physical.lift q d t) w).1 i j:ℂ) := by
  have k := Flight.frame_lift w q d t 0
  rw [mul_zero,Complex.ofReal_zero] at k
  rw [← k]; rfl

include l
theorem delta_bound (w : Wing) (i j : Stage) : Cauchy.Estimate (delta t x v w i j) (1/25)
    (1/10^5) := by
  refine ⟨by norm_num,?_,?_⟩
  · intro z _
    apply DifferentiableAt.differentiableWithinAt
    unfold delta
    cases w <;> simp only [Flight.inward,Flight.inverse,spec,setting,Data.sweep,Knobs.scheme,
      Line.Q,Line.D,along] <;> fun_prop
  intro z hz
  have u := Flight.correction ((l.panel hz).box.allowed (h := 0) (by norm_num)).table i j
  cases w
  · simp only [delta,Flight.inward,RK.reference,Complex.ofReal_div,Complex.ofReal_ofNat]
    exact u
  simp only [delta,Flight.inward,Flight.inverse,RK.reference,Complex.ofReal_div,Complex.ofReal_ofNat,
    Complex.ofReal_sub,sub_sub_sub_cancel_left,norm_sub_rev _ ((spec _ _ _ _).A _ _)]
  exact u

theorem entry_bound (w : Wing) (i j : Stage) : Motion.Bound (entry t x v w i j) 2 1 1 := by
  have g : Cauchy.Mirror (delta t x v w i j) (fun r => entry t x v w i j r-RK.reference w i j) := by
    filter_upwards [l.near] with r hr
    simp only [delta,entry,hr,Q_real,D_real,entry_real,Complex.ofReal_sub]
  obtain ⟨c,d,h⟩ := bound_center (l.delta_bound w i j) g
  refine ⟨c,?_,by rw [Real.norm_eq_abs]; exact d.trans (by norm_num),
    by rw [Real.norm_eq_abs]; exact h.trans (by norm_num)⟩
  rw [entry,keep_zero,Real.norm_eq_abs]
  exact (Finset.single_le_sum (f := fun j => |(orient (Physical.lift x.1.1 x.2.1 t) w).1 i j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (((RK.lift_nearby w l.valid.gain_mem l.valid.chain_mem l.valid.moment_mem).small i).le.trans
        (by norm_num))

theorem eta_bound : Motion.Bound (fun r => eta (keep x v r).1.2) (1/500000) (1/100000)
    (1/100000) := by
  have u := (Jet.const (1/2^19:ℝ)).mul (line_jet x.1.2 v.1.2)
  have e := u.congr (γ := fun r => eta (keep x v r).1.2) (by
    filter_upwards [l.near] with r hr
    simp only [hr,point,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,eta]
    ring)
  apply e.bound
  · rw [Real.norm_eq_abs,abs_of_pos (by have := l.positive; positivity)]
    linarith only [show x.1.2 ≤ 10201/10000 from l.valid.arg.2]
  · rw [zero_mul,zero_add,norm_mul,Real.norm_eq_abs,abs_of_pos (by norm_num),Real.norm_eq_abs]
    linarith only [l.y]
  norm_num
end Ray


end Focus

end Inner

end
end RKPilot.Physical.Finite
