module
public import RKPilot.Finite.TraceInput

/-! Linear spatial equations on a closed arc. The coefficients need only be continuous on that arc. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Trace
open scoped Matrix.Norms.Elementwise ContDiff

def LinSol (a b : ℝ) (A B g : ℝ → ℝ) := Solves a b (fun x v => -A x*v+B x) g
namespace LinSol
variable {a b c d s : ℝ} {A B f g : ℝ → ℝ}

theorem cont (h : LinSol a b A B f) : ContinuousOn f (Icc a b) := Solves.cont h

theorem restrict (h : LinSol a b A B f) (h₁ : a ≤ c) (h₂ : d ≤ b) :
    LinSol c d A B f := Solves.restrict h h₁ h₂

theorem extended (ha : a ≤ b) (c : ContinuousOn A (Icc a b)) :
    ∃ u : Unit → ℝ → ℝ, Continuous (Function.uncurry u) ∧ EqOn (u ()) A (Icc a b) :=
  ⟨fun _ x => A (clip ha x),c.comp_continuous ((clip_cont ha).comp continuous_snd)
    (fun _ => clip_mem _ _),fun _ hx => congrArg A (clip_id _ hx)⟩

theorem construct (ha : a ≤ b) (c : ContinuousOn A (Icc a b)) (d : ContinuousOn B (Icc a b)) (z : ℝ) :
    ∃ f : ℝ → ℝ, f a = z ∧ LinSol a b A B f := by
  obtain ⟨u,i,e⟩ := extended ha c
  obtain ⟨v,j,h⟩ := extended ha d
  obtain ⟨f,_,n⟩ := linear_columns i j a (continuous_const (y := z))
  refine ⟨f (),(n ()).1,?_⟩
  intro t ht
  have k := (n ()).2 t
  rw [e ht,h ht] at k
  exact k.hasDerivWithinAt

theorem periodic (ha : a < b) (c : ContinuousOn A (Icc a b)) (d : ContinuousOn B (Icc a b))
    (pos : ∀ x ∈ Icc a b, 0 < A x) :
    ∃ f : ℝ → ℝ, f a = f b ∧ LinSol a b A B f := by
  obtain ⟨u,i,e⟩ := extended ha.le c
  obtain ⟨v,j,h⟩ := extended ha.le d
  obtain ⟨f,_,n⟩ := linear_periodic i j ha (fun _ t ht => by rw [e ht]; exact pos _ ht)
  refine ⟨f (),(n ()).1,?_⟩
  intro t ht
  have k := (n ()).2 t
  rw [e ht,h ht] at k
  exact k.hasDerivWithinAt

theorem unique (ha : a ≤ b) (c : ContinuousOn A (Icc a b))
    (h : LinSol a b A B f) (k : LinSol a b A B g) (e : f a = g a) :
    EqOn f g (Icc a b) := by
  obtain ⟨u,i,r⟩ := extended ha c
  have t : Solves a b (fun x y => -u () x*y) (fun x => f x-g x) := by
    intro x hx
    dsimp only
    rw [r hx]
    apply ((h x hx).sub (k x hx)).congr_deriv
    ring
  exact fun x hx => sub_eq_zero.mp (zero_homogeneous i t (sub_eq_zero.mpr e) x hx)

end LinSol

structure Column (w : Wing) (η p : ℝ) (H : Input) where
  loop : ℝ → ℝ
  path : ℝ → ℝ
  closed : loop (-1) = loop 1
  periodic : LinSol (-1) 1 (loopD w η p) (loopQ w η p H) loop
  start : path beginRaw = loop beginRaw
  sol : LinSol beginRaw 0 (pathD w η p) (pathQ w η p H) path

namespace Column
variable {w : Wing} {η p x : ℝ} {H : Input}

theorem existsColumn (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (H : Input) :
    Nonempty (Column w η p H) := by
  obtain ⟨l,e,m⟩ := LinSol.periodic (by norm_num) (loopD_cont w he hp)
    (loopQ_cont w he hp H) (fun _ hx => loopD_pos w he hp hx)
  obtain ⟨f,u,d⟩ := LinSol.construct (by norm_num [beginRaw]) (pathD_cont w he hp)
    (pathQ_cont w he hp H) (l beginRaw)
  exact ⟨l,f,e,m,u,d⟩

theorem coincide (C : Column w η p H) (he : η ∈ slowBox) (hp : p ∈ pBox)
    (hx : x ∈ Ico beginRaw (-11/100)) : C.path x = C.loop x := by
  have t : x ≤ 0 := by linarith [hx.2]
  have a := C.sol.restrict le_rfl t
  have b : LinSol beginRaw x (pathD w η p) (pathQ w η p H) C.loop := by
    intro u hu
    have k : u ∈ Circle.plateau := ⟨hu.1,by linarith [hu.2,hx.2]⟩
    have e : joined w η p u = incident w η p u := by
      rcases le_total u handoff with i|i
      · exact join_in w η p i
      exact join_overlap w he hp ⟨lt_of_lt_of_le (by norm_num [handoff]) i,hu.2.trans_lt hx.2⟩
    have z := plateau_eq w η p (incident w η p u) k
    simp only [pathD,pathQ,e,← z.2.1,← z.2.2,ramp_equal (hu.2.trans hx.2.le)]
    exact C.periodic.restrict (by norm_num [beginRaw]) (t.trans zero_le_one) u hu
  exact LinSol.unique hx.1 ((pathD_cont w he hp).mono (Icc_subset_Icc_right t))
    a b C.start (right_mem_Icc.mpr hx.1)

end Column

end Trace

end
end RKPilot.Physical.Finite
