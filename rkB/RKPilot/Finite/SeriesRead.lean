module
public import RKPilot.Finite.SeriesOrderTwo

/-! Scalar outputs commute with every change of coefficient ring. This transfers regularity from the inputs without differentiating the recursion. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra

variable {K : Type} [CommRing K] {p q d : Poly K} {a : Data K} {b : Vector K} {n m : ℕ}

namespace Data
variable (a : Data K)

def value (n : ℕ) (x s : K) := (a.trial n).map (atPoint x s)

theorem map_value {L : Type} [CommRing L] (f : K →+* L) (n : ℕ) (x s : K) :
    (a.value n x s).map f = (a.map f).value n (f x) (f s) := by
  rw [value,value,← trial_map]
  simp only [State.map,at_lift]

def graph (x s : K) := (a.value depth x s).V
def column (s : K) := (a.value depth 0 s).B
def height (x s : K) := (a.c+a.c)+((a.c+a.c)+a.c)*x+a.graph x s

theorem graph_eq (x s : K) : a.graph x s = atPoint x s (a.trial depth).V := rfl
theorem column_eq (x s : K) : a.column s = atPoint x s (a.trial depth).B := by
  rw [← a.axis_trial depth,at_axis]
  rfl

theorem height_eq (x s : K) :
    a.height x s = atPoint x s ((a.rule depth).W (a.trial depth)) := by
  rw [Rule.W,Rule.line,Rule.half,map_add,map_add,map_mul,map_add,map_add]
  simp only [rule,map,embed_apply,at_C,at_X,map_add]; rfl

variable {L : Type} [CommRing L] (f : K →+* L)
theorem map_graph (x s : K) :
    f (a.graph x s) = (a.map f).graph (f x) (f s) :=
  congrArg State.V (a.map_value f depth x s)
theorem map_column (s : K) : f (a.column s) = (a.map f).column (f s) := by
  have e := congrArg State.B (a.map_value f depth 0 s)
  rw [map_zero] at e
  exact e
theorem map_height (x s : K) :
    f (a.height x s) = (a.map f).height (f x) (f s) := by
  rw [height,height,map_add,map_graph,map_add,map_add,map_mul,map_add,map_add]; rfl

theorem values {ι : Type} (L : Subring (ι → K)) (k : ι → Data K) (X S : ι → K)
    (c : (fun i => (k i).c) ∈ L) (h : (fun i => (k i).h) ∈ L)
    (A : ∀ j l, (fun i => (k i).A j l) ∈ L) (x : X ∈ L) (s : S ∈ L) :
    (fun i => (k i).height (X i) (S i)) ∈ L ∧ (fun i => (k i).column (S i)) ∈ L := by
  let b : Data L := ⟨⟨_,c⟩,⟨_,h⟩,fun j l => ⟨_,A j l⟩⟩
  let ev := fun i => (Pi.evalRingHom (fun _ : ι => K) i).comp L.subtype
  have e (i : ι) : b.map (ev i) = k i := rfl
  have p : (b.height ⟨X,x⟩ ⟨S,s⟩).1 = fun i => (k i).height (X i) (S i) := by
    funext i
    exact (b.map_height (ev i) _ _).trans (by rw [e]; rfl)
  have q : (b.column ⟨S,s⟩).1 = fun i => (k i).column (S i) := by
    funext i
    exact (b.map_column (ev i) _).trans (by rw [e]; rfl)
  rw [← p,← q]
  exact ⟨Subtype.property _,Subtype.property _⟩

end Data

end Series

end
end RKPilot.Physical.Finite
