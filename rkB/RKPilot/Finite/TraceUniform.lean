module
public import RKPilot.Finite.TraceVary

/-! The linear correction equation cancels the third order residual uniformly on compact arcs. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

theorem compact_right {K : Set ℝ} {B : Plane → Prop} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∀ᶠ v in near (𝓝 x), B v) : ∀ᶠ k in 𝓝[>] (0:ℝ), ∀ x ∈ K, B (k,x) := by
  have a : {v | B v} ∈ near (𝓝ˢ K) := hK.mem_prod_nhdsSet_of_forall h
  obtain ⟨t,ht,e⟩ := mem_prod_iff_right.mp a
  exact e.mono fun _ g x hx => g x (subset_of_mem_nhdsSet ht hx)

structure Consistent (f : Data → Plane) (p c : ℝ) (Z W : ℝ → ℝ) (x : ℝ) : Prop where
  base : ContinuousAt Z x
  correction : ContinuousAt W x
  valid : warm (src p Z x)
  smooth : ContDiffAt ℝ 2 f (0,src p Z x)
  law : Tendsto (fun v => gap f p c Z W v/v.1^3) (near (𝓝 x)) (𝓝 0)

variable {V : Source → Plane} {f : Data → Plane} {x p : ℝ} {Z S : ℝ → ℝ} {E : Plane}
variable (z : Profile V p Z S x) (h : Motion V f (src p Z x) E)
variable {W : ℝ → ℝ} {c w : ℝ} (m : HasStrictDerivAt W w x)

theorem consistent {A : Plane} (z : Profile V p Z S x) (u : warm (src p Z x))
    (h : Motion V f (src p Z x) (3 • A)) (m : HasStrictDerivAt W w x)
    (j : normal (S x) A + normal (S x) (jac V p c Z W x) = (V (src p Z x)).1*w) :
    Consistent f p c Z W x := by
  refine ⟨z.strict.hasDerivAt.continuousAt,m.hasDerivAt.continuousAt,u,h.smooth,?_⟩
  have e := z.gap_limit h m c
  have t : 3 • A = A+A+A := by rw [show 3 = 2+1 by rfl,add_smul,one_smul,two_smul]
  have d : normal (S x) (3 • A)/3 = normal (S x) A := by
    rw [t]
    simp only [normal,Prod.snd_add,Prod.fst_add]
    ring
  rw [d,j,sub_self] at e
  exact e

def Ready (f : Data → Plane) (p c : ℝ) (Z W : ℝ → ℝ) (ε : ℝ) (v : Plane) : Prop :=
  warm (feed p c Z W v) ∧ ContDiffAt ℝ 2 f (v.1,feed p c Z W v) ∧
    |gap f p c Z W v| ≤ ε*v.1^3

theorem Consistent.ready {ε : ℝ} (e : 0 < ε) (a : Consistent f p c Z W x) :
    ∀ᶠ v in near (𝓝 x), Ready f p c Z W ε v := by
  have i : ContinuousAt (feed p c Z W) (0,x) := by
    have u := a.base
    have d := a.correction
    unfold feed shiftP src trial
    fun_prop
  have t : Tendsto (feed p c Z W) (near (𝓝 x)) (𝓝 (src p Z x)) := by
    simpa [feed,shiftP,src,trial] using i.tendsto.comp tends_input
  filter_upwards [t.eventually (warm_near a.valid),
    ((tends_zero (𝓝 x)).prodMk_nhds t).eventually (a.smooth.eventually (by decide)),
    a.law.eventually (ball_mem_nhds _ e),positive (𝓝 x)] with v u d b j
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (pow_pos j _),div_lt_iff₀ (pow_pos j _)] at b
  exact ⟨u,d,b.le⟩

theorem ready_arc {K : Set ℝ} {ε : ℝ} (e : 0 < ε) (hK : IsCompact K)
    (a : ∀ x ∈ K, Consistent f p c Z W x) :
    ∀ᶠ k in 𝓝[>] (0:ℝ), ∀ x ∈ K, Ready f p c Z W ε (k,x) :=
  compact_right hK fun y hy => (a y hy).ready e

theorem shift_in (hp : p ∈ interior pBox) (c : ℝ) :
    ∀ᶠ k in 𝓝[>] (0:ℝ), shiftP p c k ∈ interior pBox := by
  have d : Continuous (shiftP p c) := by unfold shiftP; fun_prop
  exact (d.continuousWithinAt (x := 0) (s := Ioi (0:ℝ))).eventually
    (isOpen_interior.mem_nhds (by simpa [shiftP] using hp))

end Trace

end
end RKPilot.Physical.Finite
