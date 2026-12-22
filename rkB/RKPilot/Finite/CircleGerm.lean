module
public import RKPilot.Finite.CircleBackward

/-! The actual inlet admits a common smooth representative at each admissible query, even at a parameter face. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

open Backward

structure Models (w : Wing) (a : Params) (s : Setup) (p : ℝ) : Prop where
  wing : s.w = w
  param : p ∈ pBox
  data : s.params p = a

namespace Setup
variable (r : Setup) {p : ℝ}

theorem models (hp : p ∈ pBox) : Models r.w (r.params p) r p := ⟨rfl,hp,rfl⟩

theorem inlet_germ (hp : p ∈ pBox) (x : ℝ) :
    ∃ g : Query → ℝ, ContDiffAt ℝ 2 g (r.query p x) ∧
      ∀ᶠ a in 𝓝 (r.query p x), ∀ s q, Models r.w a.1 s q → g a = s.inlet q a.2 := by
  obtain ⟨u,h⟩ := contract_smooth target r.step (isCompact_Icc.prod isCompact_Icc)
    (show (0:Plane) ∈ fullTurn ×ˢ fullTurn from
      ⟨by constructor <;> norm_num,by constructor <;> norm_num⟩)
    (dynamical_reduces r.w) (r.dynamical_smooth hp x) (r.light_ok hp x) (r.heavy_ok hp x)
  let g := fun a => (dynamical r.w (a,u a 0)).2
  have d := h.self_of_nhds.1 0
  have j := r.dynamical_smooth hp x (u (r.query p x) 0)
  have c := j.comp (r.query p x) (contDiffAt_id.prodMk d)
  refine ⟨g,c.snd,?_⟩
  filter_upwards [h] with a ha
  intro s q b
  obtain ⟨w,e,t,M,hm,hx⟩ := s.backward_history b.param a.2
  have v : s.query q a.2 = a := Prod.ext b.data rfl
  rw [v,b.wing] at e t
  have eq := ha.2 w (weighted r.step hm hx) e
  unfold g; rw [eq,t]
end Setup

end Circle

end
end RKPilot.Physical.Finite
