module
public import RKPilot.Finite.RKRows

/-! Resolvent estimates for the leading fast relaxation. These bounds retain the sign of the vertical multiplier even arbitrarily close to zero step. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace RK
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

def relax (w : Wing) (T : Method) (s : ℝ) : Vec :=
  Classical.epsilon fun x : Vec => x ∈ Icc 0 (fun _ => 105/100) ∧
    ∀ i, x i = 1 - s * row w T x i

def beta (w : Wing) (T : Method) (s : ℝ) := avg T (relax w T s)

variable {w : Wing} {T : Method} {s M : ℝ} {x : Vec}

theorem Table.inverse_est (h : Table w T) (hs : s ∈ Icc 0 (78/100)) (hm : 0 ≤ M)
    (hx : ∀ i, |x i + s * row w T x i| ≤ M) : ‖x‖ ≤ 2*M := by
  let c := 1+s/4
  have cp : 0 < c := by unfold c; linarith [hs.1]
  have up : ‖x‖ ≤ (M+s*(84/100*‖x‖))/c := by
    apply vec_le (div_nonneg (add_nonneg hm (mul_nonneg hs.1 (by positivity))) cp.le)
    intro i
    rw [le_div_iff₀ cp, ← abs_of_pos cp,← abs_mul]
    have e : x i * c = (x i+s*row w T x i) - s*(row w T x i-1/4*x i) := by unfold c; ring
    rw [e]
    refine (abs_sub ..).trans (add_le_add (hx i) ?_)
    rw [abs_mul,abs_of_nonneg hs.1]
    exact mul_le_mul_of_nonneg_left (h.shifted x i) hs.1
  rw [le_div_iff₀ cp] at up
  unfold c at up
  linarith only [up,mul_le_mul_of_nonneg_right hs.2 (norm_nonneg x),norm_nonneg x]

theorem Table.relax_spec (h : Table w T) (hs : s ∈ Icc 0 (78/100)) :
    (∀ i, relax w T s i ∈ Icc (17/100) (105/100)) ∧
    ∀ i, relax w T s i = 1-s*row w T (relax w T s) i := by
  let S := Icc (0:Vec) (fun _ => 105/100)
  let next := fun x : Vec => fun i => 1 - s*row w T x i
  have bound (x : S) (i) : next x.val i ∈ Icc (17/100) (105/100) := by
    have a := h.row_nonneg_data (x := x.val) (fun j => ⟨x.2.1 j,x.2.2 j⟩) i
    dsimp only [next]
    constructor <;> nlinarith [a.1,a.2,hs.1,hs.2]
  let F : S → S := fun x => ⟨next x.val,
    fun i => le_trans (by norm_num : (0:ℝ) ≤ 17/100) (bound x i).1,fun i => (bound x i).2⟩
  have cf : ContractingWith (8/10 : ℝ≥0) F := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (next x.val) (next y.val) ≤ ((8/10:ℝ≥0):ℝ)*dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm]
    norm_num
    apply vec_le (by positivity)
    intro i
    simp only [Pi.sub_apply,next,sub_sub_sub_cancel_left,← mul_sub,row,sumRow_sub,abs_mul,
      abs_of_nonneg hs.1]
    have a := mul_le_mul hs.2 (h.row_abs (vec_abs (y.val-x.val)) i)
      (abs_nonneg _) (by norm_num)
    rw [norm_sub_rev] at a
    exact a.trans (by linarith [norm_nonneg (x.val-y.val)])
  let : Nonempty S := ⟨⟨0,le_rfl,fun _ => by change (0:ℝ) ≤ 105/100; norm_num⟩⟩
  let z := cf.fixedPoint F
  have eq : ∀ i, z.val i = 1-s*row w T z.val i :=
    congrFun (congrArg Subtype.val cf.fixedPoint_isFixedPt.symm)
  have r : relax w T s ∈ S ∧ ∀ i, relax w T s i = 1-s*row w T (relax w T s) i :=
    Classical.epsilon_spec (show ∃ x : Vec, x ∈ S ∧ ∀ i, x i = 1-s*row w T x i from ⟨z.val,z.2,eq⟩)
  exact ⟨fun i => by rw [r.2 i]; exact bound ⟨_,r.1⟩ i,r.2⟩

theorem Table.avg_row_lower (h : Table w T) {a : ℝ}
    (hx : ∀ i, x i - a ∈ Icc 0 (105/100)) :
    a/2 - 45/1000 ≤ avg T (row w T x) := by
  have hm := h.avg_mem (x := row w T (fun i => x i-a)) (fun i => h.row_nonneg_data hx i)
  have e : row w T (fun i => x i - a) = fun i => 1 * row w T x i + (-a) * absc w T i := by
    have g : (fun i => x i-a) = fun i => 1*x i+(-a)*(1:Vec) i := by funext i; simp [sub_eq_add_neg]
    rw [g]
    exact funext (row_linear w T 1 (-a) x 1)
  rw [e,avg_linear,h.avg_absc] at hm
  linarith only [hm.1]

theorem Table.beta_eq (h : Table w T) (hs : s ∈ Icc 0 (78/100)) :
    beta w T s = 1 - s * avg T (row w T (relax w T s)) := by
  have e : relax w T s = fun i => 1 * (1:Vec) i + (-s) * row w T (relax w T s) i := by
    funext i
    simpa [sub_eq_add_neg] using (h.relax_spec hs).2 i
  unfold beta
  conv_lhs => rw [e,avg_linear]
  have a : avg T 1 = 1 := h.avg_const 1
  rw [a]
  ring

theorem Table.beta_mem (h : Table w T) (hs : s ∈ Icc 0 (78/100)) :
    beta w T s ∈ Icc (1-s*(57/100)) 1 := by
  have m := (h.relax_spec hs).1
  have a := h.avg_row_lower (x := relax w T s) (a := 17/100)
    (fun i => by constructor <;> linarith [(m i).1,(m i).2])
  have b := h.avg_row_lower (x := fun i => 105/100-relax w T s i) (a := 0)
    (fun i => by constructor <;> linarith [(m i).1,(m i).2])
  have e : row w T (fun i => 105/100-relax w T s i) =
      fun i => 105/100 * absc w T i + (-1) * row w T (relax w T s) i := by
    simpa [sub_eq_add_neg,absc] using funext (row_linear w T (105/100) (-1) 1 (relax w T s))
  rw [e,avg_linear,h.avg_absc] at b
  rw [h.beta_eq hs]
  exact ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith only [b]) hs.1) 1,
    sub_le_self _ (mul_nonneg hs.1 (by linarith only [a]))⟩

end RK
end
end RKPilot.Physical.Finite
