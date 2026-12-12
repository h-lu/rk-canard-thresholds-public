module
public import RKPilot.Finite.RKBounds

/-! Exact divided differences of the physical stage equations, including horizontal, vertical and attack variations. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace RK
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

structure Chord (w : Wing) (T : Method) (η k : ℝ) where
  r : Zone w T η k
  t : Zone w T η k
  q : ℝ
  ne : q ≠ 0

namespace Chord
variable {w : Wing} {T : Method} {η k : ℝ} (c : Chord w T η k)

def D := (c.t.D-c.r.D)/c.q
def z := (c.t.z-c.r.z)/c.q
def p := (c.t.p-c.r.p)/c.q
def F (i : Index) := (c.t.F i - c.r.F i)/c.q
def G (i : Index) := (c.t.G i - c.r.G i)/c.q
def d := row w T c.F
def g := row w T c.G
def Fi := avg T c.F
def Gi := avg T c.G
def V := (c.t.value - c.r.value)/c.q

def rho (i : Index) := b/((b+c.t.Ui i)*(b+c.r.Ui i))
def K (i : Index) := c.r.a*c.rho i*c.t.Yi i -
    w.sign*(c.r.a*c.r.Pi i-m)*(c.t.D+c.r.D)
def H (i : Index) := -c.r.a*c.rho i*k*c.d i*c.t.Yi i +
    w.sign*c.t.Pi i*c.t.Yi i*c.p + w.sign*(c.r.a*c.r.Pi i-m)*(c.z+k*c.g i)
def L (i : Index) := -w.sign*c.rho i*k*c.d i*c.t.Zi i +
    c.r.Q i*(c.z+k*c.g i-2*k*c.r.D*c.d i-2*k*c.t.d i*c.D) +
    c.r.Pi i*k*k*(c.t.d i+c.r.d i)*c.d i
def A (i : Index) := w.sign*c.rho i*c.t.Zi i - 2*k*c.r.P*c.t.d i
def W (i : Index) := k*c.r.P*row w T c.K i + c.A i
def R (i : Index) := c.L i + k*c.r.P*row w T c.H i

theorem d_eq (i : Index) : c.d i = (c.t.d i - c.r.d i)/c.q := by
  unfold d F
  rw [row_div,row_sub]; rfl
theorem g_eq (i : Index) : c.g i = (c.t.g i - c.r.g i)/c.q := by
  unfold g G
  rw [row_div,row_sub]; rfl
theorem Fi_eq : c.Fi = (c.t.Fi - c.r.Fi)/c.q := by
  unfold Fi F
  rw [avg_div,avg_sub]; rfl
theorem Gi_eq : c.Gi = (c.t.Gi - c.r.Gi)/c.q := by
  unfold Gi G
  rw [avg_div,avg_sub]; rfl

theorem P_eq (i : Index) : c.t.Pi i - c.r.Pi i =
    c.q * (w.sign * c.rho i * (c.D - η*k*c.d i)) := by
  have h₀ : 0 < b+c.r.Ui i := add_pos (by norm_num [b])
    (lt_of_lt_of_le (by norm_num [box]) (c.r.Ui_mem i).1)
  have h₁ : 0 < b+c.t.Ui i := add_pos (by norm_num [b])
    (lt_of_lt_of_le (by norm_num [box]) (c.t.Ui_mem i).1)
  have hq := c.ne
  rw [c.d_eq,D]
  unfold rho Zone.Pi response
  field_simp
  unfold Zone.Ui Zone.U startU
  ring

theorem Y_eq (i : Index) : c.t.Yi i - c.r.Yi i =
    c.q * (-(c.t.D+c.r.D)*c.D + η*(c.z+k*c.g i)) := by
  have hq := c.ne
  rw [c.g_eq,D,z]
  simp only [Zone.Yi,Zone.f,prey_eq,Zone.U,startU,add_sub_cancel_left,mul_pow,
    show w.sign^2 = 1 from (sq _).trans (sign_sq w)]
  field_simp
  ring

theorem Z_eq (i : Index) : c.t.Zi i - c.r.Zi i =
    c.q * (c.z+k*c.g i-2*k*c.r.D*c.d i-2*k*c.t.d i*c.D +
      η*k*k*(c.t.d i+c.r.d i)*c.d i) := by
  have hq := c.ne
  rw [c.g_eq,c.d_eq,D,z]
  unfold Zone.Zi
  field_simp
  ring

theorem G_eq (i : Index) : c.G i = c.K i*c.D + η*c.H i := by
  have ha : c.t.a-c.r.a = c.q*(η*c.p) := by
    have hq := c.ne
    unfold Zone.a chartAttack p
    field_simp; ring
  rw [G,c.t.G_eq,c.r.G_eq,div_eq_iff c.ne,K,H]
  have hw := sign_sq w
  linear_combination w.sign*c.t.Pi i*c.t.Yi i * ha + w.sign*c.r.a*c.t.Yi i * c.P_eq i +
    w.sign*(c.r.a*c.r.Pi i-m) * c.Y_eq i +
      (c.q*c.r.a*c.rho i*(c.D - η*k*c.d i)*c.t.Yi i) * hw

theorem F_eq (i : Index) :
    c.F i + c.r.s*c.d i = c.r.P*c.z + k*c.r.P*c.g i + c.A i*c.D + η*c.L i := by
  rw [F,c.t.F_eq,c.r.F_eq,A,L,Zone.s]
  rw [← eq_sub_iff_add_eq,div_eq_iff c.ne]
  linear_combination c.t.Zi i * c.P_eq i + c.r.Pi i * c.Z_eq i +
    (c.q*(c.z+k*c.g i-2*k*c.r.D*c.d i-2*k*c.t.d i*c.D)) * c.r.Q_eq i

theorem g_split (i : Index) : c.g i = c.D*row w T c.K i + η*row w T c.H i := by
  have e : c.G = fun j => c.D * c.K j + η*c.H j := funext fun j => by rw [c.G_eq,mul_comm c.D]
  rw [g,e,row_linear]
theorem Gi_split : c.Gi = c.D*avg T c.K + η*avg T c.H := by
  have e : c.G = fun j => c.D * c.K j + η*c.H j := funext fun j => by rw [c.G_eq,mul_comm c.D]
  rw [Gi,e,avg_linear]

theorem F_center (i : Index) :
    c.F i + c.r.s*c.d i = c.r.P*c.z + c.W i*c.D + η*c.R i := by
  rw [c.F_eq,c.g_split,W,R]
  ring

theorem V_eq : c.V = c.Gi - 2*c.r.D*c.Fi - 2*c.t.Fi*c.D +
    η*k*(c.t.Fi+c.r.Fi)*c.Fi := by
  have hq := c.ne
  rw [V,c.Fi_eq,c.Gi_eq,D]
  unfold Zone.value
  field_simp; ring

theorem next_eq : (c.t.Znext - c.r.Znext)/c.q = c.z + k*c.V := by
  unfold Zone.Znext z V
  ring

end Chord

end RK
end
end RKPilot.Physical.Finite
