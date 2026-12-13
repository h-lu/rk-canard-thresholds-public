module
public import RKPilot.Finite.PackLookup

/-! Canonical natural indices for sharing repeated scalar convolutions during kernel reduction. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Pack
open AddMonoidAlgebra

def lookup {α : Type} (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | 1 => f 1
  | 2 => f 2
  | 3 => f 3
  | 4 => f 4
  | 5 => f 5
  | 6 => f 6
  | 7 => f 7
  | 8 => f 8
  | 9 => f 9
  | 10 => f 10
  | 11 => f 11
  | 12 => f 12
  | k+13 => f (k+13)

theorem lookup_eq {α : Type} (f : ℕ → α) (k : ℕ) : lookup f k = f k := by
  fun_cases lookup <;> rfl

def canonical (f : Key → ℕ) (i : Key) :=
  lookup (fun a => lookup (fun b => lookup (fun c => lookup (fun d => lookup
    (fun e => f (a,b,c,d,e)) i.2.2.2.2) i.2.2.2.1) i.2.2.1) i.2.1) i.1

theorem canonical_eq (f : Key → ℕ) : canonical f = f := by
  funext i
  simp only [canonical,lookup_eq]

theorem Fits.cache {p : Form} {f : Code} (h : Fits p f) : Fits p (canonical f) := by
  rwa [canonical_eq]

end Pack

end
end RKPilot.Physical.Finite
