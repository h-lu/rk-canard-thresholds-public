module
public import RKPilot.Finite.RKTrial

/-! First-order model of a step through a point of the trial curve. Exact cancellations use both the original field and the stage identity. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace RK
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

namespace Zone
variable {w : Wing} {T : Method} {η k : ℝ} (r : Zone w T η k)

def Close := r.D ≤ 1/20
structure OnTest : Prop where
  close : r.Close
  eq : r.z = target η k r.U

def tilt0 := w.sign*(27/20*r.P-m)
def constH := w.sign*r.p*r.P*r.f + r.tilt0*r.h
def nodeH := -2*r.l*r.l + 9/20*w.sign*r.D*r.l
def central := r.constH + w.sign*r.l*leadingD r.U
def main := w.sign*(r.p-pCenter)*r.P*r.f

def refd (i : Index) := absc w T i*r.l
def refg (i : Index) := absc w T i*(2*r.D*r.l)
def refQ (i : Index) := -w.sign*k*b*r.refd i / ((b+r.U)*(b+r.U))
def refH (i : Index) := r.constH + k*r.nodeH*absc w T i
def refR (i : Index) := r.refQ i*r.h + r.P*(k*row w T r.refH i+k*k*r.refd i*r.refd i)

def refF (i : Index) := k*r.P*r.central*row w T r.C i +
    9/40*w.sign*r.l*k*absc w T i + k*k*r.P*r.l*r.l*r.C i/24

theorem U_pos : 0 < r.U := lt_of_lt_of_le (by norm_num [box]) r.U_mem.1
theorem denom : 0 < b+r.U := add_pos (by norm_num [b]) r.U_pos

theorem central_eq : r.central = r.main + 2*r.D*r.P*correction r.U := by
  have a := r.U_pos
  have u := r.denom
  have eq : r.D = w.sign*(r.U-Physical.u) := by
    rw [U,startU,add_sub_cancel_left,← mul_assoc,sign_sq,one_mul]
  have t : r.tilt0 = r.P*(9/20*r.D/r.U) := by
    rw [eq,tilt0,P,response]
    field_simp
    unfold b Physical.u m; ring
  have d : 2*r.D*correction r.U = w.sign*pCenter*r.f +
      (9/20*r.D/r.U+w.sign*leadingD r.U)*r.h := by
    rw [eq]
    unfold correction f h leading leadingD
    field_simp
    unfold Physical.u b; ring
  rw [central,constH,t,← r.hP,main]
  linear_combination -r.P*d

theorem nodeH_eq :
    27/20*(b/((b+r.U)*(b+r.U)))*r.f - 2*r.D*r.tilt0 =
      2*r.l-9/20*w.sign*r.D := by
  have h := r.denom
  have eq : r.D = w.sign*(r.U-Physical.u) := by
    rw [U,startU,add_sub_cancel_left,← mul_assoc,sign_sq,one_mul]
  rw [eq,tilt0,l,f,P,prey,response]
  field_simp
  unfold b Physical.u m
  cases w <;> norm_num [Wing.sign] <;> ring

theorem refH_eq (i : Index) :
    r.refH i = w.sign*(27/20*r.refQ i + r.p*r.P)*r.f +
      r.tilt0*(r.h+k*r.refg i) := by
  rw [refH,refQ,refd,refg,constH,nodeH]
  linear_combination k*r.l*absc w T i * r.nodeH_eq +
    (27/20*k*b*absc w T i*r.l*r.f/((b+r.U)*(b+r.U))) * sign_sq w

theorem lead_slope :
    b*r.h/((b+r.U)*(b+r.U)) = -(9/40)-r.P*leadingD r.U := by
  have h := r.denom
  have g := r.U_pos
  unfold Zone.h P leading leadingD prey response
  field_simp
  ring

theorem refH_row (i : Index) :
    row w T r.refH i = r.constH * absc w T i + k*r.nodeH * row w T (absc w T) i := by
  simpa only [Pi.one_apply,mul_one] using!
    row_linear w T r.constH (k*r.nodeH) 1 (absc w T) i

theorem refH_avg : avg T r.refH = r.constH + k*r.nodeH/2 := by
  have g := avg_linear T r.constH (k*r.nodeH) 1 (absc w T)
  rw [show avg T 1 = 1 from r.tab.avg_const 1,mul_one,r.tab.avg_absc] at g
  simpa only [Pi.one_apply,mul_one,mul_one_div] using! g

theorem refR_eq (i : Index) :
    r.refR i = k*r.P*r.central*absc w T i +
      9/40*w.sign*r.l*k*(absc w T i+r.s*row w T (absc w T) i) +
      k*k*r.P*r.l*r.l*(absc w T i*absc w T i-2*row w T (absc w T) i) := by
  rw [refR,refQ,refd,r.refH_row,central,nodeH,s]
  linear_combination -w.sign*k*absc w T i*r.l*r.lead_slope

theorem refF_row (i : Index) :
    row w T r.refF i =
    k*r.P*r.central*row w T (row w T r.C) i +
    9/40*w.sign*r.l*k*row w T (absc w T) i + k*k*r.P*r.l*r.l*row w T r.C i/24 := by
  simp only [row,sumRow,refF,Fin.sum_univ_three]
  ring

theorem refF_eq (i : Index) :
    r.refR i - (r.refF i+r.s*row w T r.refF i) =
      k*k*r.P*r.l*r.l*(absc w T i*absc w T i-2*row w T (absc w T) i-1/24) := by
  have h : row w T r.C i + r.s*row w T (row w T r.C) i = absc w T i :=
    r.tab.transform_nodes r.s_mem i
  rw [r.refR_eq,r.refF_row,refF,r.C_eq i]
  linear_combination - k*r.P*r.central*h

theorem refF_avg :
    avg T r.refF = k*r.P*r.central*avg T (row w T r.C) +
      9/40*w.sign*r.l*k*(1/2) + k*k*r.P*r.l*r.l*r.B/24 := by
  rw [← r.tab.avg_absc]
  change _ = _ + k*k*r.P*r.l*r.l*avg T r.C/24
  simp only [avg,sumRow,refF,Fin.sum_univ_three]
  ring

theorem cancellation :
    -2*r.D*r.P*r.B*RK.coef k r.U + avg T r.refH - 2*r.D*avg T r.refF +
      k*r.l*r.l + w.sign*r.l*leadingD r.U = r.B*r.main := by
  have a : r.B = 1-r.s*avg T (row w T r.C) := r.tab.beta_eq r.s_mem
  have e : shape r.U = r.l := rfl
  rw [r.refF_avg,r.refH_avg,RK.coef,e,nodeH]
  have m : r.central = r.constH + w.sign*r.l*leadingD r.U := rfl
  have f := r.central_eq
  rw [s] at a
  linear_combination r.B*f - r.central*a - m

end Zone

end RK
end
end RKPilot.Physical.Finite
