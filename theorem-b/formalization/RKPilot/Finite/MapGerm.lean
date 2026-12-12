module
public import RKPilot.Finite.CircleGerm
public import RKPilot.Finite.MapCover
public import RKPilot.Finite.ScalarLocal

/-! Transport of the smooth inlet to the fixed target distance. All equalities are required for every nearby admitted method and source. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Circle
open RKPilot.Enclosure LeanCert.Core
open scoped Matrix.Norms.Elementwise ContDiff

namespace Setup
variable (r : Setup) {x y z v p q : ℝ} {X Y : Plane}

variable {D d : ℝ} {n m : ℕ}

def SheetSmooth (p D : ℝ) :=
  ∃ G : Query → ℝ, ContDiffAt ℝ 2 G (r.query p D) ∧
    ∀ᶠ a in 𝓝 (r.query p D), ∀ s q, Models r.w a.1 s q → a.2 ∈ corridor →
      G a = s.sheet q a.2

def OutputSmooth (p D : ℝ) (f : Query → Plane) :=
  ContDiffAt ℝ 2 f (r.query p D) ∧
    ∀ᶠ a in 𝓝 (r.query p D), ∀ s q, Models r.w a.1 s q → a.2 ∈ corridor →
      f a = (s.landing q a.2,s.rise q a.2 (s.sheet q a.2))

theorem entry_smooth (hp : p ∈ pBox) (hd : 418/10000 < D) : r.SheetSmooth p D := by
  obtain ⟨g,c,a⟩ := r.inlet_germ hp (angle D)
  let v := fun x : Query => (x.1,angle x.2)
  have t : ContDiff ℝ 2 v := by unfold v angle; fun_prop
  have n := c.comp (r.query p D) t.contDiffAt
  refine ⟨g ∘ v,n,?_⟩
  have u : ∀ᶠ x in 𝓝 (r.query p D), 418/10000 < x.2 :=
    continuous_snd.continuousAt.eventually (lt_mem_nhds hd)
  filter_upwards [t.continuous.continuousAt.eventually a,u] with x h b
  intro s q m l
  rw [s.sheet_entry m.param ⟨b,l.2⟩]
  exact h s q m

theorem output_smooth (hp : p ∈ pBox) (hd : D ∈ corridor) (h : r.SheetSmooth p D) :
    ∃ f, r.OutputSmooth p D f := by
  obtain ⟨G,c,a⟩ := h
  let v := fun x : Query => (x.1,x.2,G x)
  have t : ContDiffAt ℝ 2 v (r.query p D) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.prodMk c)
  have e : G (r.query p D) = r.sheet p D := a.self_of_nhds r p (r.models hp) hd
  have m : ContDiffAt ℝ 2 (rawStep r.w) (v (r.query p D)) := by
    unfold v
    rw [e]
    exact rawStep_smooth (r.source hp (wide hd) (r.sheet_track hp hd).high).dom
  refine ⟨rawStep r.w ∘ v,m.comp _ t,?_⟩
  filter_upwards [a] with x hx
  intro s q b l
  simp only [Function.comp_apply,v,hx s q b l,← b.wing,← b.data]
  rfl

variable {r}
namespace OutputSmooth
variable {f : Query → Plane} (h : r.OutputSmooth p D f)
include h

theorem self (hp : p ∈ pBox) (hd : D ∈ corridor) :
    (f (r.query p D)).1 = r.landing p D :=
  congrArg Prod.fst (h.2.self_of_nhds r p (r.models hp) hd)

theorem solve (hp : p ∈ pBox) (hd : D ∈ Ioo 0 (1/20)) :
    ∃ v : Query → ℝ, v (r.query p (r.landing p D)) = D ∧
      ContDiffAt ℝ 2 v (r.query p (r.landing p D)) ∧
      ∀ᶠ q in 𝓝 (r.query p (r.landing p D)), (f (q.1,v q)).1 = q.2 := by
  let b := r.query p (r.landing p D)
  let F := fun z : Query × ℝ => (f (z.1.1,z.2)).1-z.1.2
  have e := h.self hp (Ioo_subset_Icc_self hd)
  have a : F (b,D) = 0 := sub_eq_zero.mpr e
  have v : ContDiff ℝ 2 (fun z : Query × ℝ => (z.1.1,z.2)) := by fun_prop
  have c := h.1.comp (b,D) v.contDiffAt
  have d : ContDiffAt ℝ 2 F (b,D) :=
    c.fst.sub (contDiffAt_snd.comp _ contDiffAt_fst)
  have g : ContDiffAt ℝ 2 (fun t => F (b,t)) D := d.comp D
    (contDiffAt_const.prodMk contDiffAt_id)
  have m : 98/100 ≤ deriv (fun t => F (b,t)) D := by
    apply slope_lower (g.differentiableAt (by decide))
    have cont : Continuous (r.query p) := by unfold query; fun_prop
    have t : ∀ᶠ x in 𝓝 D, ∀ s q, Models r.w (r.query p x).1 s q →
        (r.query p x).2 ∈ corridor →
        f (r.query p x) = (s.landing q (r.query p x).2,
          s.rise q (r.query p x).2 (s.sheet q (r.query p x).2)) :=
      cont.continuousAt.eventually h.2
    filter_upwards [self_mem_nhdsWithin,t.filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hd)] with x hx h' hx'
    have l := Ioo_subset_Icc_self hx'
    have xeq : (f (r.query p x)).1 = r.landing p x :=
      congrArg Prod.fst (h' _ _ (r.models hp) l)
    change 98/100*(x-D) ≤ ((f (r.query p x)).1-r.landing p D) - F (b,D)
    rw [xeq,a,sub_zero]
    exact (r.landing_bound hp l (Ioo_subset_Icc_self hd) (le_of_lt hx)).1
  obtain ⟨g,e',c',j,_⟩ := local_root (by decide) d a (by linarith)
  exact ⟨g,e',c',j.mono fun _ hv => sub_eq_zero.mp hv⟩

theorem next_smooth (hp : p ∈ pBox) (hd : D ∈ Ioo 0 (1/20)) :
    r.SheetSmooth p (r.landing p D) := by
  obtain ⟨v,e,c,g⟩ := h.solve hp hd
  let b := r.query p (r.landing p D)
  let j := fun q : Query => (q.1,v q)
  have jb : j b = r.query p D := Prod.ext rfl e
  have a : ContDiffAt ℝ 2 j b := contDiffAt_fst.prodMk c
  have u := h.1
  have w := h.2
  rw [← jb] at u w
  have l : ∀ᶠ x in 𝓝 b, v x ∈ Ioo 0 (1/20) :=
    c.continuousAt.eventually (isOpen_Ioo.mem_nhds (e.symm ▸ hd))
  refine ⟨fun x => (f (j x)).2,(u.comp b a).snd,?_⟩
  filter_upwards [a.continuousAt.eventually w,l,g] with x hx tx gx
  intro s q m hq
  have t := Ioo_subset_Icc_self tx
  have eq : f (j x) = (s.landing q (v x),s.rise q (v x) (s.sheet q (v x))) := hx s q m t
  have d : s.landing q (v x) = x.2 := (congrArg Prod.fst eq).symm.trans gx
  have z := s.sheet_step m.param t (d.symm ▸ hq.1)
  rw [d] at z
  exact (congrArg Prod.snd eq).trans z.symm
end OutputSmooth

theorem Reach.smooth (h : r.Reach p n D z) : r.SheetSmooth p D := by
  induction n generalizing D z with
  | zero =>
    cases h with
    | seed _ hp hd => exact r.entry_smooth hp hd.1
  | succ n ih =>
    rcases lt_or_ge (418/10000) D with a|a
    · exact r.entry_smooth h.param a
    obtain ⟨d,v,g,e,_⟩ := h.pre (by linarith)
    have hd : d ∈ Ioo 0 (1/20) :=
      ⟨by linarith [g.progress.2.1,h.loc.1],by linarith [g.progress.2.2]⟩
    have t : r.landing p d = D := by rw [landing,g.sheet_eq,e]
    obtain ⟨_,m⟩ := r.output_smooth h.param g.loc (ih g)
    exact t ▸ m.next_smooth h.param hd

end Setup

end Circle

end
end RKPilot.Physical.Finite
