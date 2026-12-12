module
public import RKPilot.Finite.MapGerm
public import RKPilot.Finite.MapMatch

/-! Smooth germs of each map reading and the matched physical parameter. The common germs allow arbitrary nearby order-two methods. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

open scoped Matrix.Norms.Elementwise

namespace Circle.Setup
variable (r : Setup) {p : ℝ}

theorem terminal_germ (hp : p ∈ pBox) :
    ∃ f : Params → ℝ, ContDiffAt ℝ 2 f (r.params p) ∧
      ∀ᶠ a in 𝓝 (r.params p), ∀ s q, Models r.w a s q → f a = s.terminal q := by
  obtain ⟨_,e⟩ := r.covered hp
  have z : (0:ℝ) ∈ corridor := by constructor <;> norm_num
  obtain ⟨g,c,h⟩ := (e 0 z).smooth
  let t := fun a : Params => (a,(0:ℝ))
  have a : ContDiff ℝ 2 t := by unfold t; fun_prop
  have d := c.comp (r.params p) a.contDiffAt
  refine ⟨g ∘ t,d,?_⟩
  filter_upwards [a.continuous.continuousAt.eventually h] with b hb
  exact fun _ _ m => hb _ _ m z

end Circle.Setup

abbrev TestPoint := Method × ℝ × ℝ
def position (T : Method) (y k : ℝ) : TestPoint := (T,y,k)
def mapParameters (a : TestPoint × ℝ) : Circle.Params :=
  (a.1.1,eta a.1.2.1,cp*a.2,a.1.2.2)

variable {T : Method} {y k L : ℝ}

theorem window_near (h : L ∈ Ioo (3/8-radius y) (3/8+radius y)) :
    ∀ᶠ v : ℝ × ℝ in 𝓝 (y,L), v.2 ∈ window v.1 := by
  have a : Continuous (fun v : ℝ × ℝ => 3/8-radius v.1) := by unfold radius; fun_prop
  have b : Continuous (fun v : ℝ × ℝ => 3/8+radius v.1) := by unfold radius; fun_prop
  filter_upwards [a.continuousAt.eventually_lt continuous_snd.continuousAt h.1,
    continuous_snd.continuousAt.eventually_lt b.continuousAt h.2] with x l u
  exact ⟨l.le,u.le⟩

namespace Model
variable (M : Model T y k)

def Represents {T : Method} {y k : ℝ} (g : TestPoint × ℝ → ℝ) (L : ℝ) :=
  ContDiffAt ℝ 2 g (position T y k,L) ∧
    ∀ᶠ a in 𝓝 (position T y k,L), ∀ N : Model a.1.1 a.1.2.1 a.1.2.2,
      a.2 ∈ window a.1.2.1 → g a = N.split (cp*a.2)

include M in
theorem split_germ (h : L ∈ window y) :
    ∃ g : TestPoint × ℝ → ℝ, Represents (T := T) (y := y) (k := k) g L := by
  have m := capture_map M.arg h
  obtain ⟨R,cR,eR⟩ := (M.setup .repelling).terminal_germ m
  obtain ⟨A,cA,eA⟩ := (M.setup .attracting).terminal_germ m
  have f : ContDiff ℝ 2 mapParameters := by unfold mapParameters eta; fun_prop
  let a := (position T y k,L)
  have b := (cR.comp a f.contDiffAt).sub (cA.comp a f.contDiffAt)
  refine ⟨fun x => R (mapParameters x)-A (mapParameters x),b,?_⟩
  filter_upwards [f.continuous.continuousAt.eventually eR,f.continuous.continuousAt.eventually eA]
    with x xr xa
  intro N hx
  have q := capture_map N.arg hx
  exact congrArg₂ (· - ·) (xr _ _ ((N.setup .repelling).models q))
    (xa _ _ ((N.setup .attracting).models q))

variable {M} {g : TestPoint × ℝ → ℝ}

theorem Represents.restrict (h : Represents (T := T) (y := y) (k := k) g L)
    (M : Model T y k) (hl : L ∈ Ioo (3/8-radius y) (3/8+radius y)) :
    ∀ᶠ t in 𝓝 L, g (position T y k,t) = M.split (cp*t) := by
  have c : Continuous (fun t : ℝ => (position T y k,t)) := continuous_const.prodMk continuous_id
  filter_upwards [c.continuousAt.eventually h.2,isOpen_Ioo.mem_nhds hl] with t ht h'
  exact ht M (Ioo_subset_Icc_self h')

theorem Represents.deriv_neg (h : Represents (T := T) (y := y) (k := k) g L)
    (M : Model T y k) (hl : L ∈ Ioo (3/8-radius y) (3/8+radius y)) :
    deriv (fun t => g (position T y k,t)) L < 0 := by
  have d := (h.1.comp L (by fun_prop : ContDiffAt ℝ 2
    (fun t => (position T y k,t)) L)).differentiableAt (by decide)
  have b : deriv (fun t => g (position T y k,t)) L ≤ -(1/10)*eta y*cp := by
    apply slope_upper d
    have a := h.restrict M hl
    filter_upwards [a.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hl)] with t ht lt hx
    have e := M.compare (capture_map M.arg (Ioo_subset_Icc_self hl))
      (capture_map M.arg (Ioo_subset_Icc_self hx)) (mul_lt_mul_of_pos_left lt scale_pos)
    change g (position T y k,t)-g (position T y k,L) ≤ _
    rw [ht,a.self_of_nhds]
    linarith only [e]
  exact b.trans_lt (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) (slow_pos (slow_mem M.arg))) scale_pos)

variable (M)

include M in
theorem smooth_root :
    ∃ g : TestPoint → ℝ, g (position T y k) = Lh T y k ∧ ContDiffAt ℝ 2 g (position T y k) ∧
      ∀ᶠ x in 𝓝 (position T y k), Model x.1 x.2.1 x.2.2 → g x = Lh x.1 x.2.1 x.2.2 := by
  let a := position T y k
  let L := Lh T y k
  obtain ⟨f,h⟩ := M.split_germ (Ioo_subset_Icc_self M.interior)
  have e : f (a,L) = 0 := (h.restrict M M.interior).self_of_nhds.trans M.selected_zero
  obtain ⟨g,b,c,d,_⟩ := local_root (by decide) h.1 e (h.deriv_neg M M.interior).ne
  have v : ContinuousAt (fun x => (x,g x)) a := continuousAt_id.prodMk c.continuousAt
  have w : ContinuousAt (fun x : TestPoint => (x.2.1,g x)) a :=
    (continuous_fst.comp continuous_snd).continuousAt.prodMk c.continuousAt
  have v' := h.2
  have w' := window_near M.interior
  rw [← b] at v' w'
  refine ⟨g,b,c,?_⟩
  filter_upwards [d,v.eventually v',w.eventually w'] with x hx vx wx
  intro N
  have eq : N.split (cp*g x) = 0 := (vx N wx).symm.trans hx
  exact N.root.unique (N.match_iff.mpr ⟨wx,eq⟩) N.selected

include M in
theorem simple : simpleReadings (fun w a V => mapReading T w (eta y) a k V) y (Lh T y k) := by
  let L := Lh T y k
  have hl := Ioo_subset_Icc_self M.interior
  obtain ⟨g,h⟩ := M.split_germ hl
  have c := h.1.comp L (by fun_prop : ContDiffAt ℝ 2 (fun t => (position T y k,t)) L)
  have d := (c.differentiableAt (by decide)).hasDerivAt
  have he := slow_pos (slow_mem M.arg)
  have ha := Section.positive_attack M.arg hl
  have da : HasDerivAt (attack (eta y)) (eta y*cp) L := by
    unfold attack
    simpa only [mul_one] using ((hasDerivAt_id' L).const_mul (eta y * cp)).const_add (27/20)
  have s := h.restrict M M.interior
  have z : g (position T y k,L) = 0 := s.self_of_nhds.trans M.selected_zero
  have a := (d.const_mul (eta y)).fun_div da ha.ne'
  simp only [Function.comp_apply,z,mul_zero,zero_mul,sub_zero] at a
  refine ⟨M.heights,fun w _ h => M.reading w h,_,div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg he (h.deriv_neg M M.interior)) ha)
    (sq_pos_of_pos ha),HasDerivAt.hasDerivWithinAt (a.congr_of_eventuallyEq ?_)⟩
  filter_upwards [s,isOpen_Ioo.mem_nhds M.interior] with t ht u
  exact (M.units (Ioo_subset_Icc_self u)).trans (by rw [ht])
end Model

/-- Both clauses of the frozen realization, with the actual physical derivative. -/
theorem physical_realization : realization := by
  refine ⟨flow_realization,?_⟩
  intro q hq d hd t ht y hy k hk
  have m := Model.lifted hq hd ht hy hk
  exact ⟨m.root,m.simple⟩

end
end RKPilot.Physical.Finite
