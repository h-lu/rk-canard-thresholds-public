module
public import RKPilot.Finite.TraceDenominator

/-! The affine right trace in the physical attack units. Its coefficients are independent of the gain and centered moment. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

structure Family (η p : ℝ) where
  attack : ∀ w, Column w η p control
  bush : ∀ w, Column w η p fitted
  tree : ∀ w, Column w η p unitChain

namespace Family
variable {η p q d t y : ℝ} (S : Family η p)

def choose (he : η ∈ slowBox) (hp : p ∈ pBox) : Family η p where
  attack := fun w => Classical.choice (Column.existsColumn w he hp _)
  bush := fun w => Classical.choice (Column.existsColumn w he hp _)
  tree := fun w => Classical.choice (Column.existsColumn w he hp _)

def denom := (S.attack .attracting).path 0 - (S.attack .repelling).path 0
def offset := (S.bush .repelling).path 0 - (S.bush .attracting).path 0
def tiltGap := (S.tree .repelling).path 0 - (S.tree .attracting).path 0
def B := η*S.offset/S.denom
def T := η*S.tiltGap/S.denom
def move (δ : ℝ) := (S.offset + δ*S.tiltGap)/S.denom

theorem denominator (he : η ∈ slowBox) (hp : p ∈ pBox) :
    2/10^7 ≤ S.denom ∧ S.denom ≤ 64 := by
  have t := right_mem_Icc.mpr last_order.le
  have a := (S.attack .attracting).control_low he hp
  have r := (S.attack .repelling).control_low he hp
  have b := (S.attack .attracting).control_high he hp t
  have s := (S.attack .repelling).control_high he hp t
  simp only [Wing.sign] at a r b s
  unfold denom
  constructor <;> linarith only [a,r,b,s]

theorem denom_pos (he : η ∈ slowBox) (hp : p ∈ pBox) : 0 < S.denom :=
  lt_of_lt_of_le (by norm_num) (S.denominator he hp).1

def column (δ : ℝ) (w : Wing) :=
  (S.attack w).combine (S.bush w) (S.tree w) (S.move δ) δ

theorem same (he : η ∈ slowBox) (hp : p ∈ pBox) (δ : ℝ) :
    (S.column δ .attracting).path 0 = (S.column δ .repelling).path 0 := by
  have e := div_mul_cancel₀ (S.offset + δ*S.tiltGap) (S.denom_pos he hp).ne'
  change S.move δ*S.denom = S.offset + δ*S.tiltGap at e
  unfold denom offset tiltGap at e
  change S.move δ*(S.attack .attracting).path 0 + (S.bush .attracting).path 0 +
      δ*(S.tree .attracting).path 0 =
    S.move δ*(S.attack .repelling).path 0 + (S.bush .repelling).path 0 +
      δ*(S.tree .repelling).path 0
  linarith only [e]

theorem limit (hy : y ∈ yRange) (S : Family (eta y) (selected y)) (hq : q ∈ qRange)
    (hd : d ∈ dRange) (ht : t ∈ tRange) :
    Tendsto (fun k => displacement (lift q d t) y k / k^2) (𝓝[>] 0) (𝓝 (S.B+δ₀*d*S.T)) := by
  have e : S.B+δ₀*d*S.T = eta y*S.move (δ₀*d) := by unfold B T move; ring
  rw [e]
  refine trace_of_response (z := finalExcess .repelling (eta y) (selected y))
    (w := (S.column (δ₀*d) .repelling).path 0) hq hd ht hy ?_
  intro i
  have r := Column.response (Frame.lifted i hq hd ht hy) (selected_valid hy) (S.column (δ₀*d) i)
  cases i with
  | repelling => exact r
  | attracting =>
    rw [selected_eq hy,← S.same (slow_mem hy) (interior_subset (selected_valid hy))]
    exact r

end Family

def solutions (y : ℝ) (h : y ∈ yRange) :=
  Family.choose (slow_mem h) (interior_subset (selected_valid h))

theorem affine_right_trace :
    ∃ B T : ℝ → ℝ, ∀ y ∈ yRange, ∀ q ∈ qRange, ∀ d ∈ dRange, ∀ t ∈ tRange,
      Tendsto (fun k => displacement (lift q d t) y k/k^2) (𝓝[>] 0)
        (𝓝 (B (eta y)+δ₀*d*T (eta y))) := by
  classical
  let f := fun x => if h : x ∈ yRange then (solutions x h).B else 0
  let g := fun x => if h : x ∈ yRange then (solutions x h).T else 0
  refine ⟨fun η => f (2^19*η),fun η => g (2^19*η),?_⟩
  intro y hy q hq d hd t ht
  have i : 2^19*eta y = y := by unfold eta; ring
  simp only [i,f,g,hy,↓reduceDIte]
  exact Family.limit hy (solutions y hy) hq hd ht

end Trace

end
end RKPilot.Physical.Finite
