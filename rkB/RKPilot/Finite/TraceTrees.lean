module
public import RKPilot.Finite.TraceMoments

/-! The two third-order trees of the actual stage system, with the exact chain and bushy coefficients. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

def chain (V : Plane → Plane) (X : Plane) := jacobian V X (jacobian V X (V X))
def bush (V : Plane → Plane) (X : Plane) := hessian V X (V X) (V X)
def tree (V : Plane → Plane) (X : Plane) (δ : ℝ) :=
  δ • chain V X + ((1:ℝ)/48) • bush V X

variable {T : Method} {V : Plane → Plane} {X : Plane} {R : ℝ → Rates} {δ : ℝ}

namespace StageSystem
variable (h : StageSystem T V X R)
include h

theorem stage_jet (i : Index) :
    Jet (fun k => R k i) (V X) (nodesOf T i • jacobian V X (V X))
      ((nodesOf T i)^2 • bush V X + (2*mixed T i) • chain V X) := by
  have a := h.jet_at i (h.weighted_first i)
  simp only [map_nsmul,map_smul,smul_apply] at a
  have b : ∀ (u : ℝ) (x : Plane), 2 • (u • x) = (2*u) • x := by
    intro u x; rw [two_smul, two_mul, add_smul]
  simpa only [b,chain,bush,sq,← mul_smul] using! a

theorem mean_jet (m : Moments T δ) :
    Jet (fun k => average T.2.1 (R k)) (V X) ((1/2:ℝ) • jacobian V X (V X))
      ((3/8:ℝ) • bush V X + (2*(1/6+δ)) • chain V X) := by
  have a := jet_sum (b := fun i k => R k i) (x := fun _ => V X)
    (y := fun i => nodesOf T i • jacobian V X (V X))
    (z := fun i => (nodesOf T i)^2 • bush V X + (2*mixed T i) • chain V X)
    T.2.1 h.stage_jet
  simp only [smul_add,Finset.sum_add_distrib,← mul_smul,← Finset.sum_smul,
    m.total,m.linear,m.square,one_smul] at a
  rw [show (∑ i, T.2.1 i * (2*mixed T i)) = 2*(1/6+δ) by
        rw [← m.chain,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring] at a
  exact a

theorem end_jet (m : Moments T δ) :
    Jet (fun k : ℝ => V (X + k • average T.2.1 (R k))) (V X)
      (jacobian V X (V X)) (bush V X + chain V X) := by
  have b := h.mean_jet m
  have a := (moved X b.smooth b.value b.first).image h.field
  rw [two_smul,← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul] at a
  exact a

end StageSystem

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}
  {inputs : P → Plane} {field : P → Plane → Plane} {rates : ℝ × P → Rates}

def avgRate (T : Method) (R : ℝ × P → Rates) (v : ℝ × P) := average T.2.1 (R v)
def endPoint (A : ℝ × P → Plane) (X : P → Plane) (v : ℝ × P) := X v.2 + v.1 • A v

def endRate (T : Method) (V : P → Plane → Plane) (X : P → Plane) (R : ℝ × P → Rates)
    (v : ℝ × P) := V v.2 (endPoint (avgRate T R) X v)

theorem tree_limit (m : Moments T δ)
    (h : ∀ᶠ q in 𝓝 p, StageSystem T (field q) (inputs q) (fun k => rates (k,q)))
    (ca : ContDiffAt ℝ 2 (avgRate T rates) (0,p))
    (cb : ContDiffAt ℝ 2 (endRate T field inputs rates) (0,p)) :
    Tendsto (fun a => (a.1^2)⁻¹ • defect (avgRate T rates) (endRate T field inputs rates) a)
      (near (𝓝 p)) (𝓝 (3 • tree (field p) (inputs p) δ)) := by
  have l : ∀ᶠ q in 𝓝 p, avgRate T rates (0,q) = endRate T field inputs rates (0,q) ∧
      2 • dt (avgRate T rates) (0,q) = dt (endRate T field inputs rates) (0,q) := by
    filter_upwards [h] with q e
    have u := e.mean_jet m
    have v := e.end_jet m
    refine ⟨u.value.trans v.value.symm,?_⟩
    exact (congrArg (fun y : Plane => 2 • y) u.first.deriv).trans (by
      simp only [two_smul,← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
      exact v.first.deriv.symm)
  have a := (h.self_of_nhds.mean_jet m).second.deriv
  have b := (h.self_of_nhds.end_jet m).second.deriv
  change dt (dt (avgRate T rates)) (0,p) = _ at a
  change dt (dt (endRate T field inputs rates)) (0,p) = _ at b
  have j := defect_limit ca cb l
  rw [a,b] at j
  have u (V : Plane → Plane) (X : Plane) : (2:ℝ)⁻¹ •
      (3 • ((3/8:ℝ) • bush V X + (2*(1/6+δ)) • chain V X) - (bush V X + chain V X)) =
        3 • tree V X δ := by
    have three (x : Plane) : 3 • x = x+x+x := by rw [show 3 = 2+1 by rfl,add_smul,one_smul,two_smul]
    ext <;> simp [tree,three] <;> ring
  rw [u] at j
  exact j

end Trace

end
end RKPilot.Physical.Finite
