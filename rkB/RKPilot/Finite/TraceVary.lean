module
public import RKPilot.Finite.TraceGraph

/-! Variation of the local residual for a second-order displaced graph and control. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

def trial (Z W : ℝ → ℝ) (k x : ℝ) := Z x + k^2*W x
def shiftP (p c k : ℝ) := p + k^2*c
def feed (p c : ℝ) (Z W : ℝ → ℝ) (v : Plane) := src (shiftP p c v.1) (trial Z W v.1) v.2
def advance (f : Data → Plane) (p c : ℝ) (Z W : ℝ → ℝ) (v : Plane) := f (v.1,feed p c Z W v)
def jac (V : Source → Plane) (p c : ℝ) (Z W : ℝ → ℝ) (x : ℝ) :=
  fderiv ℝ V (src p Z x) (c,0,W x)
def gap (f : Data → Plane) (p c : ℝ) (Z W : ℝ → ℝ) (v : Plane) :=
  (advance f p c Z W v).2 - trial Z W v.1 (advance f p c Z W v).1

theorem secant_scalar {P : Type} {a b k : P → ℝ} {l : Filter P} {x v w : ℝ} {Z : ℝ → ℝ}
    (z : HasStrictDerivAt Z w x) (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 x))
    (e : Tendsto (fun u => (a u-b u)/k u) l (𝓝 v)) :
    Tendsto (fun u => (Z (a u)-Z (b u))/k u) l (𝓝 (v*w)) := by
  have m := scaled_secant (k := fun u => (k u)⁻¹) (v := v) z.hasStrictFDerivAt ha hb
    (by simpa only [div_eq_inv_mul,smul_eq_mul] using e)
  simpa only [div_eq_inv_mul,smul_eq_mul,ContinuousLinearMap.toSpanSingleton_apply] using m

namespace Profile

variable {V : Source → Plane} {f : Data → Plane} {x p : ℝ} {Z S : ℝ → ℝ} {E : Plane}
variable (z : Profile V p Z S x) (h : Motion V f (src p Z x) E)
variable {W : ℝ → ℝ} {c w : ℝ} (m : HasStrictDerivAt W w x)

include z m

theorem feed_tends (c : ℝ) : Tendsto (feed p c Z W) (near (𝓝 x)) (𝓝 (src p Z x)) := by
  have b : ContinuousAt (feed p c Z W) (0,x) := by
    have u := z.strict.hasDerivAt.continuousAt
    have d := m.hasDerivAt.continuousAt
    unfold feed shiftP src trial
    fun_prop
  simpa [feed,shiftP,src,trial] using b.tendsto.comp tends_input

include h

theorem vary (c : ℝ) :
    Tendsto (fun v : Plane => (v.1^3)⁻¹ •
      (advance f p c Z W v-f (run p Z v)-(0,v.1^2*W v.2)))
      (near (𝓝 x)) (𝓝 (jac V p c Z W x)) := by
  have a := z.feed_tends m c
  have b := z.source.tendsto.comp (tendsto_snd (f := 𝓝[>] (0:ℝ)))
  have d : Tendsto (fun v : Plane => (v.1^2)⁻¹ • (feed p c Z W v - src p Z v.2))
      (near (𝓝 x)) (𝓝 ((c,0,W x) : Source)) := by
    apply (tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (m.hasDerivAt.continuousAt.tendsto.comp tendsto_snd))).congr'
    filter_upwards [positive (𝓝 x)] with v hv
    ext <;> simp [feed,shiftP,src,trial,hv.ne']
  have e := h.shift a b d tendsto_fst
  apply e.congr'
  filter_upwards with v
  rw [smul_smul,show v.1⁻¹*(v.1^2)⁻¹ = (v.1^3)⁻¹ by ring]
  simp [advance,run,feed,src,trial,Prod.mk_sub_mk]

theorem adv_x (c : ℝ) :
    Tendsto (fun v => ((advance f p c Z W v).1 - (f (run p Z v)).1)/v.1^3)
      (near (𝓝 x)) (𝓝 (jac V p c Z W x).1) := by
  simpa [div_eq_inv_mul,Function.comp_def] using continuous_fst.continuousAt.tendsto.comp (z.vary h m c)

theorem adv_z (c : ℝ) :
    Tendsto (fun v => ((advance f p c Z W v).2 - (f (run p Z v)).2 - v.1^2*W v.2)/v.1^3)
      (near (𝓝 x)) (𝓝 (jac V p c Z W x).2) := by
  simpa [div_eq_inv_mul,Function.comp_def] using continuous_snd.continuousAt.tendsto.comp (z.vary h m c)

theorem adv_speed (c : ℝ) :
    Tendsto (fun v => ((advance f p c Z W v).1 - v.2)/v.1)
      (near (𝓝 x)) (𝓝 (V (src p Z x)).1) := by
  have d := (((tends_zero (𝓝 x)).pow 2).mul (z.adv_x h m c)).add (z.speed h)
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,zero_add] at d
  apply d.congr'
  filter_upwards [positive (𝓝 x)] with v hv
  field_simp
  ring

theorem adv_tends (c : ℝ) : Tendsto (fun v => (advance f p c Z W v).1) (near (𝓝 x)) (𝓝 x) :=
  continuous_fst.continuousAt.tendsto.comp (h.tends.comp (tendsto_fst.prodMk (z.feed_tends m c)))

theorem gap_limit (c : ℝ) :
    Tendsto (fun v => gap f p c Z W v/v.1^3) (near (𝓝 x))
      (𝓝 (normal (S x) E/3 + normal (S x) (jac V p c Z W x) - (V (src p Z x)).1*w)) := by
  have a := secant_scalar z.strict (z.adv_tends h m c) (z.x_out h) (z.adv_x h m c)
  have b := secant_scalar m (z.adv_tends h m c) tendsto_snd (z.adv_speed h m c)
  have e := ((z.miss_cubic h).add ((z.adv_z h m c).sub a)).sub b
  rw [mul_comm (jac V p c Z W x).1] at e
  apply e.congr'
  filter_upwards [positive (𝓝 x)] with v hv
  simp only [gap,miss,trial]
  field_simp
  ring


end Profile

end Trace

end
end RKPilot.Physical.Finite
