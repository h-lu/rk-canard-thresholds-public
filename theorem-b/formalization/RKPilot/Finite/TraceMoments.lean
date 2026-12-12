module
public import RKPilot.Finite.TraceJets

/-! Moment identities for the oriented tableau. The inverse is included before any limit is taken. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

abbrev Index := Fin 3
abbrev Rates := Index → Plane
abbrev Row := Index → ℝ

def nodesOf (T : Method) (i : Index) := ∑ j, T.1 i j
def mixed (T : Method) (i : Index) := ∑ j, T.1 i j * nodesOf T j

structure Moments (T : Method) (δ : ℝ) : Prop where
  total : ∑ i, T.2.1 i = 1
  linear : ∑ i, T.2.1 i * nodesOf T i = 1/2
  chain : ∑ i, T.2.1 i * mixed T i = 1/6+δ
  square : ∑ i, T.2.1 i * (nodesOf T i)^2 = 3/8

theorem moments (w : Wing) (q d t : ℝ) :
    Moments (orient (lift q d t) w) (δ₀*d) := by
  obtain ⟨nc,bs,bc,ba⟩ := lift_moments q d t
  have c : ∑ i, weights i * nodes i ^ 2 = 3/8 := by
    norm_num [Fin.sum_univ_three,nodes,weights,Matrix.cons_val]
  cases w
  · constructor <;> simp only [nodesOf,mixed,orient,lift,nc,bs,bc,ba,c]
  have n (i : Index) : nodesOf (orient (lift q d t) .repelling) i = 1-nodes i := by
    simp [nodesOf,orient,lift,SmallStep.inverseTable,Finset.sum_sub_distrib,bs,nc]
  have m (i : Index) : mixed (orient (lift q d t) .repelling) i =
      1/2 - nodes i + ∑ j, tableau q d t i j * nodes j := by
    unfold mixed
    simp only [n]
    simp only [orient,SmallStep.inverseTable,lift]
    simp only [mul_sub,sub_mul,mul_one,Finset.sum_sub_distrib,bs,bc,nc]
    ring
  refine ⟨bs,?_,?_,?_⟩
  · simp only [n]
    simp only [orient,SmallStep.inverseTable,lift,mul_sub,mul_one,Finset.sum_sub_distrib,bs,bc]
    norm_num
  · rw [show (orient (lift q d t) .repelling).2.1 = weights by rfl]
    simp only [m,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_mul,bs,bc,ba]
    ring
  rw [show (orient (lift q d t) .repelling).2.1 = weights by rfl]
  simp only [n,sub_sq,mul_one,one_pow,mul_add,mul_sub,
    show ∀ (a b : ℝ), a*(2*b)=2*(a*b) by intros; ring,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,bs,bc,c]
  norm_num

def average (b : Row) (v : Rates) := ∑ i, b i • v i
def stage (T : Method) (F : Plane → Plane) (X : Plane) (R : ℝ → Rates) (k : ℝ) (i : Index) :=
  F (X+k • average (T.1 i) (R k))

variable {T : Method} {F : Plane → Plane} {X : Plane} {R : ℝ → Rates}

structure StageSystem (T : Method) (F : Plane → Plane) (X : Plane) (R : ℝ → Rates) : Prop where
  smooth : ∀ i, ContDiffAt ℝ 2 (fun k => R k i) 0
  field : ContDiffAt ℝ 2 F X
  law : ∀ᶠ k in 𝓝 0, R k = stage T F X R k

namespace StageSystem
variable (h : StageSystem T F X R)
include h

theorem stage_zero (i : Index) : R 0 i = F X := by rw [h.law.self_of_nhds]; simp [stage]

theorem weighted (b : Row) : ContDiffAt ℝ 2 (fun k => average b (R k)) 0 :=
  ContDiffAt.sum fun i _ => (h.smooth i).const_smul _

theorem weighted_zero (b : Row) : average b (R 0) = (∑ i, b i) • F X := by
  simp only [average,h.stage_zero,Finset.sum_smul]

theorem jet_at (i : Index) {v : Plane}
    (a : HasDerivAt (fun k => average (T.1 i) (R k)) v 0) :
    Jet (fun k => R k i) (F X) (jacobian F X (nodesOf T i • F X))
      (hessian F X (nodesOf T i • F X) (nodesOf T i • F X) + jacobian F X (2 • v)) := by
  apply ((moved X (h.weighted (T.1 i)) (h.weighted_zero _) a).image h.field).congr
  filter_upwards [h.law] with k hk
  exact congrFun hk i

theorem stage_first (i : Index) :
    HasDerivAt (fun k => R k i) (nodesOf T i • jacobian F X (F X)) 0 := by
  have a := ((h.weighted (T.1 i)).differentiableAt (by decide)).hasDerivAt
  simpa only [map_smul] using (h.jet_at i a).first

theorem weighted_first (i : Index) :
    HasDerivAt (fun k => average (T.1 i) (R k)) (mixed T i • jacobian F X (F X)) 0 := by
  unfold mixed
  rw [Finset.sum_smul]
  simp only [mul_smul]
  exact HasDerivAt.fun_sum (A := fun j k => T.1 i j • R k j)
    (fun j _ => (h.stage_first j).const_smul (T.1 i j))

end StageSystem

end Trace

end
end RKPilot.Physical.Finite
