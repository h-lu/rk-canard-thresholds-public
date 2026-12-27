module
public import RKPilot.Finite.RKRelax
public import RKPilot.Finite.TurnRates

/-! Variables on the physical step box. All rates refer to the selected solution of the original stage equations. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace RK
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

structure Zone (w : Wing) (T : Method) (η k : ℝ) where
  p : ℝ
  D : ℝ
  z : ℝ
  tab : Table w T
  slow : η ∈ Ioo 0 (1/500000)
  coef : p ∈ pBox
  step : k ∈ Icc 0 (5/2)
  loc : D ∈ Icc 0 (2055/10000)
  high : z ∈ Icc 0 (545/1000)

namespace Zone
variable {w : Wing} {T : Method} {η k : ℝ} (r : Zone w T η k)

def U := startU w r.D
def a := chartAttack η r.p
def P := response r.U
def f := prey r.U
def h := leading r.U
def l := 9/40*(1-r.U)
def s := 2*r.D*r.P*k
def C := relax w T r.s
def B := beta w T r.s
def X := solved w T η r.p k r.D r.z
def F : Vec := fun i => (r.X i).1
def G : Vec := fun i => (r.X i).2 / 30
def d := row w T r.F
def g := row w T r.G
def Fi := avg T r.F
def Gi := avg T r.G
def Ui (i : Index) := r.U - w.sign*η*k*r.d i
def Pi (i : Index) := response (r.Ui i)
def Yi (i : Index) := r.f + η * (r.z + k*r.g i)
def Zi (i : Index) := r.z + k*r.g i - 2*r.D*k*r.d i + η*k*k*r.d i*r.d i
def value := r.Gi - 2*r.D*r.Fi + η*k*r.Fi*r.Fi
def Dnext := r.D - η*k*r.Fi
def Znext := r.z + k*r.value

theorem dom : Domain w T η r.p k r.D r.z :=
  domain_of_box r.tab.near r.slow r.coef r.step r.loc r.high

theorem original (Y : Plane) :
    originalStep T w η r.a k (atSource w η r.p r.D r.z) Y ↔
    Y = atSource w η r.p r.Dnext r.Znext := by
  unfold a
  rw [r.dom.original r.step.1]
  have g : (mean w T η r.p k r.D r.z).2 / 30 = r.Gi := by
    simp only [Gi,avg,G,mean,X,product,sumRow,Finset.sum_div,mul_div_assoc]
  have e : nextZ w T η r.p k r.D r.z = r.Znext := by
    change r.z + k * (mean w T η r.p k r.D r.z).2/30 - 2*r.D*k*r.Fi +
      η*k*k*r.Fi*r.Fi = _
    rw [mul_div_assoc,g,Znext,value]
    ring
  rw [e]
  rfl

theorem prod (i : Index) :
    product ((orient T w).1 i) r.X = (r.d i,30*r.g i) := by
  ext
  · rfl
  · simp only [product,g,row,sumRow,G,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem rate_eq (i : Index) :
    r.X i = (r.Pi i * r.Zi i,30*w.sign*(r.a*r.Pi i-m)*r.Yi i) := by
  have e : iterate w T η r.p k r.D r.z r.X = r.X := r.dom.solution.2.1
  have z := (congrFun e i).symm
  simp only [iterate,r.prod,rate,stageY,stageU,excess] at z
  rw [z]
  simp only [Pi,Ui,Zi,U,a,Yi,f]
  congr 1 <;> ring

theorem F_eq (i : Index) : r.F i = r.Pi i * r.Zi i := by rw [F,r.rate_eq]

theorem G_eq (i : Index) : r.G i = w.sign*(r.a*r.Pi i-m)*r.Yi i := by
  rw [G,r.rate_eq]
  dsimp only
  ring

theorem hP : r.P * r.h = r.l := by
  have hu : 0 < r.U := lt_of_lt_of_le (by norm_num [box]) r.dom.start.1
  have hb : 0 < b + r.U := add_pos (by norm_num [b]) hu
  unfold P h l leading response prey
  field_simp

theorem G0 : w.sign*(27/20*r.P-m)*r.f = 2*r.D*r.l := by
  have hu : 0 < r.U := lt_of_lt_of_le (by norm_num [box]) r.dom.start.1
  have hb : 0 < b + r.U := add_pos (by norm_num [b]) hu
  unfold P f l response prey
  field_simp
  unfold U startU m u b
  cases w <;> norm_num [Wing.sign] <;> ring

include r in
theorem η_mem : η ∈ box 0 (1/500000) := r.dom.bounds.1
theorem p_mem : r.p ∈ box (2835/10000) (2861/10000) := p_rat r.coef
include r in
theorem k_mem : k ∈ box 0 (5/2) := by
  norm_num [box,IntervalRat.mem_def]; exact r.step
theorem D_mem : r.D ∈ box 0 (2055/10000) := by
  norm_num [box,IntervalRat.mem_def] at *
  exact ⟨r.loc.1,by linarith [r.loc.2]⟩
theorem z_mem : r.z ∈ box 0 (545/1000) := by
  norm_num [box,IntervalRat.mem_def]
  exact ⟨r.high.1,by linarith [r.high.2]⟩
theorem U_mem : r.U ∈ box (194/1000) (606/1000) := r.dom.start
theorem a_mem : r.a ∈ box (135/100) (1351/1000) := r.dom.attack
theorem f_mem : r.f ∈ box (31/100) (36/100) := r.dom.f_box
theorem P_mem : r.P ∈ box (49/100) (753/1000) := by
  have h := r.U_mem
  unfold P
  rw [response_eq (lt_of_lt_of_le (by norm_num [box]) h.1)]
  unfold b
  flow_bound

theorem l_mem : r.l ∈ box (88/1000) (182/1000) := by
  have hu := r.U_mem
  unfold l
  flow_bound
theorem h_mem : r.h ∈ box (11/100) (42/100) := by
  have hu := r.U_mem
  have hf := r.f_mem
  change 9/40 * r.f / r.U ∈ _
  flow_bound

theorem s_mem : r.s ∈ Icc 0 (78/100) := by
  have a := r.P_mem
  have b := r.D_mem
  have c := r.k_mem
  have e : r.s ∈ box 0 (78/100) := by unfold s; flow_bound
  norm_num [box,IntervalRat.mem_def] at e ⊢
  exact e

theorem C_mem (i : Index) : r.C i ∈ box (17/100) (105/100) := by
  have e := (r.tab.relax_spec r.s_mem).1 i
  norm_num [box,IntervalRat.mem_def] at e ⊢
  exact e
theorem C_eq (i : Index) : r.C i = 1-r.s*row w T r.C i :=
  (r.tab.relax_spec r.s_mem).2 i

theorem B_mem : r.B ∈ box (55/100) 1 := by
  have e := r.tab.beta_mem r.s_mem
  norm_num [box,IntervalRat.mem_def,B]
  exact ⟨by linarith [e.1,r.s_mem.2],e.2⟩

theorem Ui_mem (i : Index) : r.Ui i ∈ box (1939/10000) (6061/10000) :=
  r.dom.stage_U (dot_mem (r.dom.row r.dom.norm_solved.le i)).1
theorem Pi_mem (i : Index) : r.Pi i ∈ box (49/100) (753/1000) :=
  r.dom.stage_P (dot_mem (r.dom.row r.dom.norm_solved.le i)).1
theorem Yi_mem (i : Index) : r.Yi i ∈ box (309/1000) (361/1000) := by
  have e := r.dom.stage_Y (dot_mem (r.dom.row r.dom.norm_solved.le i)).2
  have m : stageY w η k r.D r.z (product ((orient T w).1 i) r.X).2 = r.Yi i := by
    rw [r.prod]; simp only [stageY,Yi,U,f]; ring
  exact m ▸ e

end Zone

end RK
end
end RKPilot.Physical.Finite
