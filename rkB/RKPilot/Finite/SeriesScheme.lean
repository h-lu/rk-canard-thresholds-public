module
public import RKPilot.Finite.SeriesShift

/-! The inner stage system. In the variables x and s, the height is proportional to W = 1/2 + 3x/4 + V, the attack column is sL and the stage unknown U is the normal rate 2xF − G. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Series
open AddMonoidAlgebra

abbrev Stage := Fin 3

structure Data (K : Type) where
  c : K
  h : K
  A : Stage → Stage → K

structure State (K : Type) where
  V : K
  B : K
  U : Stage → K
  F : Stage → K

variable {K L : Type} [CommRing K] [CommRing L]

def Data.map (a : Data K) (f : K →+* L) : Data L := ⟨f a.c,f a.h,fun i j => f (a.A i j)⟩
def State.map (b : State K) (f : K →+* L) : State L := ⟨f b.V,f b.B,fun i => f (b.U i),fun i => f (b.F i)⟩

def embed : K →+* Poly K where
  toFun := C
  map_one' := C_one
  map_zero' := C_zero
  map_add' := C_add
  map_mul' := C_mul
@[simp] theorem embed_apply (x : K) : embed x = C x := rfl

structure Rule (R : Type) extends Data R where
  x : R
  s : R
  reciprocal : R → R
  divided : R → R → R

def Data.rule (a : Data K) (n : ℕ) : Rule (Poly K) where
  toData := a.map embed
  x := X
  s := S
  reciprocal := inv n
  divided := diff

namespace Rule
variable (a : Rule K) (b : State K)
def mean (f : Stage → K) := a.c * (f 0 + f 1 + f 1 + f 2)
def mix (f : Stage → K) (i : Stage) := a.h * ∑ j, a.A i j * f j
def half := a.c+a.c
def line := a.half + (a.half+a.c)*a.x
def W := a.line+b.V
def pace := a.mean b.F
def advance := a.s*(a.h*a.pace b)
def shift (i : Stage) := a.x+a.s*a.mix b.F i
def J (i : Stage) := a.shift b i * a.reciprocal (a.shift b i)
def drift (i : Stage) := a.s*a.mix b.F i*a.reciprocal a.x*a.reciprocal (a.shift b i)
def gain (i : Stage) := 1-a.half*a.J b i
def gap (i : Stage) := a.mix b.U i+a.s*(a.mix b.F i)^2
def slow (i : Stage) := (a.x+a.x)*b.F i-b.U i
def fast (i : Stage) := a.gain b i * (a.W b + a.gap b i)

def rem (i : Stage) :=
  -((1+a.c)*a.x^3*a.reciprocal a.x)
  - a.x*a.drift b i*a.line
  - a.x*a.J b i*b.V
  + (a.x+a.x)*a.gain b i*a.gap b i
  - a.drift b i*(1-a.x^2)
  + b.B*(-(a.half*a.J b i)-a.gain b i*a.x^2)
  - a.s*(a.J b i-b.B*a.gain b i)*(a.W b-a.mix (a.slow b) i)

def normal (i : Stage) := (a.x+a.x)*b.V+b.B+a.rem b i
def descent :=
  a.s*a.pace b*((a.half+a.c)+a.divided b.V (a.advance b)-a.h*a.pace b)
def source := a.descent b-a.mean (a.rem b)

end Rule

abbrev Vector (K : Type) [Semiring K] := State (Poly K)
def init (K : Type) [CommRing K] : Vector K := ⟨0,0,fun _ => 0,fun _ => 0⟩

namespace Data
variable (a : Data K) (n : ℕ) (b : Vector K)

def push : Vector K :=
  let r := a.rule n
  let p := trim n (r.source b)
  ⟨C (a.c+a.c)*tail p,axis p,fun i => trim n (r.normal b i),fun i => trim n (r.fast b i)⟩

def solve : ℕ → Vector K
  | 0 => init K
  | j+1 => a.push n (solve j)

def trial : Vector K := a.solve n (2*n+30)

end Data

end Series

end
end RKPilot.Physical.Finite
