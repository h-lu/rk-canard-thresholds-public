module
public import RKPilot.Finite.PackCache

/-! Arithmetic operations paired with their sound integer encodings. The step and slow factors in these equations are in scaled integer coordinates. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

namespace Pack
open AddMonoidAlgebra

structure Checked where
  f : Form
  code : Code
  proof : Fits f code

namespace Checked
def input (b : Book) : Checked := ⟨Book.form b,canonical (Book.code b),(Book.fits b).cache⟩
def num (k : ℕ) : Checked := ⟨k,Code.atom 0 k,Fits.number k⟩
def plus (p q : Checked) : Checked :=
  ⟨p.f+q.f,canonical (p.code.add q.code),(p.proof.add q.proof).cache⟩
def minus (p q : Checked) : Checked :=
  ⟨p.f-q.f,canonical (p.code.sub q.code),(p.proof.sub q.proof).cache⟩
def prod (p q : Checked) : Checked :=
  ⟨p.f*q.f,canonical (p.code.mul q.code),(p.proof.mul q.proof).cache⟩
def times (n : ℕ) (p : Checked) : Checked :=
  ⟨(n:Form)*p.f,canonical (Code.scale n p.code),(p.proof.scale_nat n).cache⟩
def move (i : Key) (p : Checked) : Checked :=
  ⟨single (i,0,0) 1*p.f,canonical (Code.shift i 1 p.code),
    (Fits.shift (a := 1) (by simp [digit]) p.proof).cache⟩
def xmul (p : Checked) : Checked :=
  ⟨single (0,1,0) 1*p.f,canonical (Code.scale (radix^26) p.code),(p.proof.scale_at 1 0).cache⟩
def hmul (p : Checked) : Checked :=
  ⟨single (0,0,1) 1*p.f,canonical (Code.scale radix p.code),by
    simpa using (p.proof.scale_at 0 1).cache⟩

instance : Add Checked := ⟨plus⟩
instance : Sub Checked := ⟨minus⟩
instance : Mul Checked := ⟨prod⟩
@[simp] theorem f_add (p q : Checked) : (p+q).f = p.f+q.f := rfl
@[simp] theorem f_sub (p q : Checked) : (p-q).f = p.f-q.f := rfl
@[simp] theorem f_mul (p q : Checked) : (p*q).f = p.f*q.f := rfl
@[simp] theorem f_num (k : ℕ) : (num k).f = k := rfl
@[simp] theorem f_times (k : ℕ) (p : Checked) : (times k p).f = (k:Form)*p.f := rfl
@[simp] theorem f_hmul (p : Checked) : (hmul p).f = single (0,0,1) 1*p.f := rfl
@[simp] theorem f_xmul (p : Checked) : (xmul p).f = single (0,1,0) 1*p.f := rfl
@[simp] theorem f_move (i : Key) (p : Checked) : (move i p).f = single (i,0,0) 1*p.f := rfl
end Checked

abbrev sKey : Key := (1,0,0,0,0)
abbrev pKey : Key := (0,1,0,0,0)
abbrev tKey : Key := (0,0,1,0,0)
abbrev rKey : Key := (0,0,0,1,0)
abbrev rrKey : Key := (0,0,0,2,0)
abbrev dKey : Key := (0,0,0,0,1)

structure Triple (α : Type) where
  a : α
  b : α
  c : α

namespace Triple
variable {α : Type}
def get (t : Triple α) (i : Fin 3) : α := ![t.a,t.b,t.c] i
def map {β : Type} (f : α → β) (t : Triple α) : Triple β := ⟨f t.a,f t.b,f t.c⟩
end Triple

open Checked
abbrev Rates := Triple Checked
def sum3 (p : Rates) := p.a+times 2 p.b+p.c
def sk (p : Rates) := p.c-p.a
def se (p : Rates) := p.a-times 2 p.b+p.c
def dev (p : Rates) := move dKey (sk p) + move pKey (se p)
def edge (p : Rates) := move tKey (sk p)+times 6321 (move rrKey (se p))

def rows (p : Rates) : Rates :=
  ⟨times 2 p.a-times 2 p.b+times 48 (dev p+edge p),
    times 13 p.a+times 12 p.b-p.c+times 48 (dev p+times 43 (move rKey (se p))),
    times 12 p.a+times 26 p.b+times 10 p.c+times 48 (dev p-edge p)⟩

structure Input where
  w : Book
  B : Book
  F : Triple Book
  U : Triple Book

namespace Input
variable (q : Input)
def height := input q.w
def attack := input q.B
def f := q.F.map input
def u := q.U.map input
def a (i : Fin 3) := hmul ((rows q.f).get i)
def z (i : Fin 3) := hmul ((rows q.u).get i)
def base := xmul (num 1)
def shift (i : Fin 3) := base+move sKey (q.a i)
def den (i : Fin 3) := num 1-times 2 (q.shift i)
def top (i : Fin 3) := num 1-times 3 (q.shift i)
def delta (i : Fin 3) := q.z i + move sKey (q.a i*q.a i)
def gap (i : Fin 3) := times 2 q.height + q.delta i
def slow (i : Fin 3) := times 2 (xmul (q.f.get i))-q.u.get i
def factor (i : Fin 3) :=
  num 1-times 4 (xmul base)+
    move sKey (times 8 q.height-times 8 (xmul (q.a i))+times 4 (q.z i))
def checkF (i : Fin 3) := times 2 (q.den i*q.f.get i)-q.top i*q.gap i
def checkG (i : Fin 3) := q.den i*q.slow i-(times 2 (q.shift i)-q.attack*q.top i)*q.factor i
def jump := times 12 (move sKey (hmul (sum3 q.f)))
def nextX := base+q.jump
def change :=
  times 6 (hmul (sum3 q.u)) + times 72 (move sKey (hmul (hmul (sum3 q.f*sum3 q.f))))

end Input

end Pack

end
end RKPilot.Physical.Finite
