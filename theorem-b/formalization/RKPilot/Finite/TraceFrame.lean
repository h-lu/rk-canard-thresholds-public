module
public import RKPilot.Finite.TraceTrees

/-! The stage system in the affine coordinates (U,aV). Scaling the second coordinate commutes with the original RK sums. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

abbrev Source := ℝ × Plane
abbrev Data := ℝ × Source

structure Frame where
  w : Wing
  T : Method
  η : ℝ
  δ : ℝ
  slow : η ∈ slowBox
  upper : η < 1/500000
  tab : RK.Table w T
  moments : Moments (orient T w) δ

def dynamics (η p : ℝ) (X : Plane) : Plane :=
  (response X.1 * (prey X.1-X.2), η * (chartAttack η p * response X.1-m) * X.2)

namespace Frame
variable (r : Frame) {a : Data} {s : Source} {p x k z : ℝ}

def lifted (w : Wing) {q d t y : ℝ} (hq : q ∈ qRange) (hd : d ∈ dRange)
    (ht : t ∈ tRange) (hy : y ∈ yRange) : Frame where
  w := w
  T := lift q d t
  η := eta y
  δ := δ₀*d
  slow := slow_mem hy
  upper := (RK.slow_strict hy).2
  tab := .lifted w hq hd ht
  moments := Trace.moments w q d t

def setup {k : ℝ} (hk : k ∈ stepRange) : Circle.Setup :=
  ⟨r.w,r.T,r.η,k,r.tab,r.slow,r.upper,hk⟩

theorem positive : 0 < r.η := slow_pos r.slow

def args (a : Data) : RK.Inp := RK.input r.T r.η a.2.1 a.1 (distU a.2.2.1) a.2.2.2
def domain (a : Data) := RK.admissible r.w (r.args a)
def base (s : Source) : Plane :=
  (sourceU r.w s.2.1,prey (sourceU r.w s.2.1)+r.η*s.2.2)
def physical (s : Source) (X : Plane) : Plane := r.w.sign • dynamics r.η s.1 X
def rescale (v : Plane) : Plane := (-r.w.sign*r.η*v.1,r.η*v.2/30)
def solved (a : Data) := RK.stages r.w (r.args a)
def rates (a : Data) : Rates := fun i => r.rescale (r.solved a i)
def avg := avgRate (orient r.T r.w) r.rates
def endpoint := endPoint r.avg r.base
def result := endRate (orient r.T r.w) r.physical r.base r.rates

theorem args_cont : ContDiff ℝ 2 r.args := by unfold args RK.input distU; fun_prop

theorem active_domain (hp : p ∈ pBox) (hx : x ∈ Circle.rawArc) (hz : z ∈ Circle.tube)
    (hk : k ∈ Icc 0 (5/2)) : r.domain (k,p,x,z) :=
  RK.domain_of_box (D := distU x) (z := z) r.tab.near ⟨r.positive,r.upper⟩ hp hk
    (by unfold distU width; constructor <;> linarith only [hx.1,hx.2])
    ⟨by linarith only [hz.1],hz.2⟩

theorem domain_near (h : r.domain a) : ∀ᶠ b in 𝓝 a, r.domain b :=
  r.args_cont.continuous.continuousAt.eventually (RK.Domain.nhds h)

theorem base_smooth : ContDiff ℝ 2 r.base := by unfold base prey sourceU; fun_prop

theorem rate_smooth (h : r.domain a) (i : Index) :
    ContDiffAt ℝ 2 (fun b => r.rates b i) a := by
  have c : ContDiffAt ℝ 2 r.solved a :=
    ((RK.Domain.smooth h).of_le (by decide)).comp a r.args_cont.contDiffAt
  have d : ContDiff ℝ 2 (fun v : Rates => r.rescale (v i)) := by unfold rescale; fun_prop
  exact d.contDiffAt.comp _ c

theorem avg_smooth (h : r.domain a) : ContDiffAt ℝ 2 r.avg a :=
  by
    unfold avg avgRate average
    apply ContDiffAt.sum
    exact fun i _ => (r.rate_smooth h i).const_smul _

theorem endpoint_smooth (h : r.domain a) : ContDiffAt ℝ 2 r.endpoint a :=
  (r.base_smooth.comp contDiff_snd).contDiffAt.add (contDiffAt_fst.smul (r.avg_smooth h))

theorem base_pos (h : r.domain (0,s)) : 0 < (r.base s).1 := by
  rw [base,source_eq]
  exact lt_of_lt_of_le (by norm_num [RKPilot.Enclosure.box]) (RK.Domain.start h).1

theorem field_smooth (h : r.domain (0,s)) : ContDiffAt ℝ 2 (r.physical s) (r.base s) := by
  have p := add_pos (by norm_num [b] : 0 < b) (r.base_pos h)
  unfold physical dynamics response prey
  fun_prop (disch := exact p.ne')

theorem result_smooth (h : r.domain (0,s)) : ContDiffAt ℝ 2 r.result (0,s) := by
  have a : ContDiffAt ℝ 2 (fun v : Source × Plane => r.physical v.1 v.2)
      (s,r.base s) := by
    have p := add_pos (by norm_num [b] : 0 < b) (r.base_pos h)
    unfold physical dynamics response prey chartAttack
    fun_prop (disch := exact p.ne')
  have z : r.endpoint (0,s) = r.base s := by simp [endpoint,endPoint]
  rw [← z] at a
  exact a.comp (f := fun v : Data => (v.2,r.endpoint v)) (0,s) (contDiffAt_snd.prodMk (r.endpoint_smooth h))

theorem avg_eq (b : Row) (a : Data) :
    average b (r.rates a) = r.rescale (RK.product b (r.solved a)) := by
  ext <;> simp only [average,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,rates,rescale,RK.product,RK.sumRow,Fin.sum_univ_three] <;> ring

theorem stage_eq (a : Data) (v : Plane) :
    r.rescale (RK.rate r.w r.η a.2.1 a.1 (distU a.2.2.1) a.2.2.2 v) =
      r.physical a.2 (r.base a.2 + a.1 • r.rescale v) := by
  let D := distU a.2.2.1
  let A := RK.stageU r.w r.η a.1 D v.1
  let B := RK.stageY r.w r.η a.1 D a.2.2.2 v.2
  have h : r.base a.2 + a.1 • r.rescale v = (A,B) := by
    ext <;> simp [A,B,D,base,rescale,RK.stageU,RK.stageY,RK.startU,source_eq] <;> ring
  have b : prey A - B = -r.η * RK.excess r.η a.1 D a.2.2.2 v.1 v.2 := by
    simp only [A,B,RK.stageU,RK.startU,RK.stageY,prey_eq,RK.excess,add_sub_cancel_left]
    cases r.w <;> simp only [Wing.sign] <;> ring
  rw [h]
  change r.rescale (response A * RK.excess r.η a.1 D a.2.2.2 v.1 v.2,
    30*r.w.sign*(chartAttack r.η a.2.1 * response A-m)*B) = _
  ext <;> simp only [rescale,physical,dynamics,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,b] <;> ring

theorem system (h : r.domain (0,s)) :
    StageSystem (orient r.T r.w) (r.physical s) (r.base s) (fun k => r.rates (k,s)) := by
  refine ⟨fun i => (r.rate_smooth h i).comp (f := fun t : ℝ => (t,s)) (0:ℝ)
    (by fun_prop : ContDiffAt ℝ 2 (fun t : ℝ => (t,s)) 0),r.field_smooth h,?_⟩
  have c : Continuous (fun t : ℝ => (t,s)) := by fun_prop
  filter_upwards [c.continuousAt.eventually (r.domain_near h)] with t ht
  funext i
  let v := RK.product ((orient r.T r.w).1 i) (r.solved (t,s))
  have b : r.solved (t,s) i = RK.rate r.w r.η s.1 t (distU s.2.1) s.2.2 v :=
    (congrFun (RK.Domain.solution ht).2.1 i).symm
  exact (congrArg r.rescale b).trans ((r.stage_eq (t,s) v).trans
    (by unfold stage; rw [r.avg_eq]))

theorem physical_limit (h : r.domain (0,s)) :
    Tendsto (fun a => (a.1^2)⁻¹ • defect r.avg r.result a)
      (near (𝓝 s)) (𝓝 (3 • tree (r.physical s) (r.base s) r.δ)) := by
  refine tree_limit r.moments ?_ (r.avg_smooth h) (r.result_smooth h)
  have c : Continuous (fun s : Source => ((0:ℝ),s)) := by fun_prop
  filter_upwards [c.continuousAt.eventually (r.domain_near h)] with q b
  exact r.system b

end Frame

end Trace

end
end RKPilot.Physical.Finite
