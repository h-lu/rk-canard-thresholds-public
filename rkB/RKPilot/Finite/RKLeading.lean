module
public import RKPilot.Finite.RKZone

/-! Exact centering of all stage and step rates at the frozen relaxation. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace RK
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

theorem Table.row_box {w : Wing} {T : Method} (h : Table w T) {H : ℚ}
    {x : Vec} {ok : -H ≤ H}
    (hx : ∀ i, x i ∈ box (-H) H ok) (i : Index) :
    row w T x i ∈ box (-(1001/1000*H)) (1001/1000*H)
      (by linarith) := by
  simp only [box,IntervalRat.mem_def,Rat.cast_neg,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] at hx ⊢
  exact abs_le.mp (h.row_abs (fun i => abs_le.mpr (hx i)) i)

theorem avg_sub (T : Method) (x y : Vec) :
    avg T (fun i => x i - y i) = avg T x - avg T y := (sumRow_sub _ _ _).symm

theorem row_sub (w : Wing) (T : Method) (x y : Vec) (i : Index) :
    row w T (fun j => x j - y j) i = row w T x i - row w T y i := (sumRow_sub _ _ _).symm

theorem avg_div (T : Method) (x : Vec) (a : ℝ) :
    avg T (fun i => x i/a) = avg T x/a := by
  simp only [avg,sumRow,Finset.sum_div,mul_div_assoc]
theorem row_div (w : Wing) (T : Method) (x : Vec) (a : ℝ) (i : Index) :
    row w T (fun j => x j/a) i = row w T x i/a := by
  simp only [row,sumRow,Finset.sum_div,mul_div_assoc]

namespace Zone
variable {w : Wing} {T : Method} {η k : ℝ} (r : Zone w T η k)

/-- Pᵢ−P and Gᵢ−2Dℓ are divisible by η with no loss as k goes to zero. -/
def Q (i : Index) := -w.sign*k*b*r.d i / ((b+r.Ui i)*(b+r.U))
def H (i : Index) := w.sign*(27/20*r.Q i + r.p*r.Pi i)*r.f +
    w.sign*(r.a*r.Pi i-m)*(r.z + k*r.g i)
def R (i : Index) := r.Q i * r.Zi i + r.P * (k * row w T r.H i + k*k*r.d i*r.d i)
def F0 (i : Index) := r.l + (r.P*r.z-r.l)*r.C i
def remF (i : Index) := (r.F i-r.F0 i)/η
def remZ := avg T r.H - 2*r.D*avg T r.remF + k*r.Fi*r.Fi

theorem Q_eq (i : Index) : r.Pi i - r.P = η*r.Q i := by
  have p0 : 0 < b+r.U := add_pos (by norm_num [b]) (lt_of_lt_of_le (by norm_num [box]) r.U_mem.1)
  have p1 : 0 < b+r.Ui i := add_pos (by norm_num [b])
    (lt_of_lt_of_le (by norm_num [box]) (r.Ui_mem i).1)
  unfold Pi P response Q
  field_simp
  unfold Ui
  ring

theorem H_eq (i : Index) : r.G i = 2*r.D*r.l + η*r.H i := by
  rw [r.G_eq,← r.G0,H,Yi,a,chartAttack]
  linear_combination (w.sign*(27/20)*r.f) * r.Q_eq i

theorem g_eq (i : Index) :
    r.g i = 2*r.D*r.l * absc w T i + η*row w T r.H i := by
  have e : r.G = fun j => 2*r.D*r.l * (1:Vec) j + η*r.H j := by
    funext j; simpa only [Pi.one_apply,mul_one] using r.H_eq j
  rw [g,e,row_linear]
  rfl

theorem Gi_eq : r.Gi = 2*r.D*r.l + η*avg T r.H := by
  have e : r.G = fun j => 2*r.D*r.l * (1:Vec) j + η*r.H j := by
    funext j; simpa only [Pi.one_apply,mul_one] using r.H_eq j
  rw [Gi,e,avg_linear,show avg T 1 = 1 from r.tab.avg_const 1,mul_one]

theorem row_F0 (i : Index) : row w T r.F0 i =
    r.l * absc w T i + (r.P*r.z-r.l)*row w T r.C i := by
  simpa only [absc,Pi.one_apply,mul_one] using! row_linear w T r.l (r.P*r.z-r.l) 1 r.C i

theorem avg_F0 : avg T r.F0 = r.l + (r.P*r.z-r.l)*r.B := by
  have a : avg T 1 = 1 := r.tab.avg_const 1
  have g := avg_linear T r.l (r.P*r.z-r.l) 1 r.C
  rw [a,mul_one] at g
  simpa only [Pi.one_apply,mul_one,B,beta,C] using! g

theorem F_center (i : Index) :
    r.F i + r.s*r.d i = r.P*r.z + r.s*r.l*absc w T i + η*r.R i := by
  rw [r.F_eq,R]
  have e : r.Pi i*r.Zi i = r.P*r.Zi i + η*(r.Q i*r.Zi i) := by
    linear_combination r.Zi i * r.Q_eq i
  rw [e,Zi,r.g_eq,s]
  ring

theorem F0_center (i : Index) :
    r.F0 i + r.s*row w T r.F0 i = r.P*r.z + r.s*r.l*absc w T i := by
  rw [r.row_F0,F0,r.C_eq i]
  ring

theorem remF_eq (i : Index) : r.remF i + r.s * row w T r.remF i = r.R i := by
  unfold remF
  rw [row_div,row_sub]
  have he := r.slow.1.ne'
  field_simp
  change r.F i - r.F0 i + r.s * (r.d i - row w T r.F0 i) = _
  linear_combination r.F_center i - r.F0_center i

theorem Fi_eq : r.Fi = r.l + (r.P*r.z-r.l)*r.B + η*avg T r.remF := by
  unfold remF
  rw [avg_div,avg_sub,r.avg_F0,mul_div_cancel₀ _ r.slow.1.ne']
  unfold Fi
  ring

theorem value_eq : r.value = -2*r.D*r.P*r.B*(r.z-r.h) + η*r.remZ := by
  unfold value remZ
  rw [r.Gi_eq]
  linear_combination -2*r.D * r.Fi_eq - 2*r.D*r.B * r.hP

theorem next_eq : r.Znext = (1-r.s*r.B)*r.z + r.s*r.B*r.h + η*k*r.remZ := by
  rw [Znext,r.value_eq,s]
  ring

end Zone

end RK
end
end RKPilot.Physical.Finite
