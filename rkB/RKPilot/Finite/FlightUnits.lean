module
public import RKPilot.Finite.FlightTable

/-! Conversion factors between the selected affine variables and the inner stage coordinates. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Inner.Flight
open Series

open scoped Matrix.Norms.Elementwise
variable {w : Wing} {T : Method} {D z k η p : ℝ}

def axis (w : Wing) (D : ℂ) := -(5/3)*(w.sign:ℂ)*D
def chart (w : Wing) (D z : ℂ) : Pair := (axis w D,200/81*z)
def price (s p : ℂ) := s*p/(cp:ℂ)
def ratePair (w : Wing) (V : Plane) : Pair :=
  (100/27*(V.1:ℂ),-(500/243)*(w.sign:ℂ)*V.2)
def encode (w : Wing) (X : RK.Rate) : Rates := fun i => ratePair w (X i)
def clock (w : Wing) (k : ℝ) : ℂ := w.sign*(u:ℂ)*k
def frame (w : Wing) (T : Method) (k : ℝ) : Data ℂ :=
  ⟨1/4,clock w k,fun i j => (orient T w).1 i j⟩

theorem frame_lift (w : Wing) (q d t k : ℝ) :
    frame w (lift q d t) k = inward w (Focus.spec q d t (u*k:ℝ)) := by
  rw [← Focus.original]
  cases w <;> simp only [frame,inward,clock,orient,SmallStep.inverseTable,Focus.realData,
    Data.map,lift,inverse,Wing.sign,Complex.ofRealHom_eq_coe] <;> push_cast <;> simp [neg_mul]

theorem axis_le (w : Wing) {x : ℂ} (h : ‖x‖ ≤ 3/100) : ‖axis w x‖ ≤ 5/100 := by
  have k : ‖(w.sign:ℂ)‖ = 1 := by cases w <;> norm_num [Wing.sign]
  rw [axis,norm_mul,norm_mul,k,norm_neg,norm_div,Complex.norm_ofNat,Complex.norm_ofNat]
  linarith

theorem encode_bound {X : RK.Rate} (w : Wing) (h : ‖X‖ ≤ 3) : ‖encode w X‖ ≤ 12 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  have k := (norm_le_pi_norm X i).trans h
  have l : ‖(w.sign:ℂ)‖ = 1 := by cases w <;> norm_num [Wing.sign]
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at k
  simp only [encode,ratePair,Prod.norm_def,max_le_iff,norm_mul,l,norm_neg,norm_div,
    Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
  constructor <;> linarith

theorem combine_original (w : Wing) (k : ℝ) (v : RK.Vec) (X : RK.Rate) :
    combine (clock w k) (fun j => v j) (encode w X) = clock w k • ratePair w (RK.product v X) := by
  ext <;> simp only [combine,encode,ratePair,RK.product,RK.sumRow,Fin.sum_univ_three,Prod.fst_add,
    Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul] <;> ring

theorem advance_original (w : Wing) (η k D z : ℝ) (V : Plane) :
    advance (9/8*η) (chart w D z) (clock w k • ratePair w V) =
    chart w (D-η*k*V.1:ℝ) (RK.excess η k D z V.1 V.2) := by
  cases w <;> ext <;> simp only [advance,chart,axis,rise,clock,ratePair,u,RK.excess,
    Wing.sign,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> push_cast <;> ring

theorem mix_original (w : Wing) (T : Method) (η k D z : ℝ) (X : RK.Rate) (i : Stage) :
    stage (frame w T k) (9/8*η) (chart w D z) (encode w X) i =
    let v := RK.product ((orient T w).1 i) X
    chart w (D-η*k*v.1:ℝ) (RK.excess η k D z v.1 v.2) := by
  simp only [stage,mix,frame,combine_original,advance_original]

theorem output_original (w : Wing) (q d t η p k D z : ℝ) :
    let T := lift q d t
    output (frame w T k) (9/8*η) (chart w D z) (encode w (RK.solved w T η p k D z)) =
    chart w (RK.nextD w T η p k D z) (RK.nextZ w T η p k D z) := by
  simp only [output,total,frame,combine_original,advance_original,RK.nextD,RK.nextZ,RK.mean,lift]
end Inner.Flight


end
end RKPilot.Physical.Finite
