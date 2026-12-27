module
public import RKPilot.Finite.PackResidues
meta import Lean.Meta.LitValues

/-!
An untrusted size reduction at elaboration time. Group the entries of a
row by spatial degree and add their shifted signed coefficients. The new
trees are only witnesses. Their codes must pass a kernel equality test
against the original on every admissible key.
-/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Residues

open Lean Meta in
private meta def groupRow (xs : Array Nat) : MetaM Expr := do
  let mut columns := Array.replicate 32 (0 : Int)
  for u in xs do
    let j := u / 32 % 32
    let a : Int := Int.ofNat ((u / 2048) <<< (240 * (u % 32)))
    columns := columns.set! j (columns[j]! + if u / 1024 % 2 == 0 then a else -a)
  let mut words := []
  for j in [:32] do
    let c := columns[j]!
    if c != 0 then
      let w := c.natAbs * 2048 + (if c < 0 then 1024 else 0) + 32*j
      words := mkRawNatLit w :: words
  mkListLit (mkConst ``Nat) words

open Lean Meta in
private meta partial def groupTree (t : Expr) : MetaM Expr := do
  if t.isAppOfArity ``Tree.leaf 2 then
    let mut l := t.appArg!
    let mut xs := #[]
    while true do
      let e ← whnf l
      if e.isAppOfArity ``List.nil 1 then break
      unless e.isAppOfArity ``List.cons 3 do throwError "Expected a list of records"
      let some u ← getNatValue? e.appFn!.appArg! | throwError "Expected a natural number"
      xs := xs.push u
      l := e.appArg!
    return mkApp t.appFn! (← groupRow xs)
  if t.isAppOfArity ``Tree.branch 3 then
    return mkApp2 t.appFn!.appFn! (← groupTree t.appFn!.appArg!) (← groupTree t.appArg!)
  throwError "Expected a literal tree"

open Lean Elab Term in
elab "rk_group_rows " t:ident : term => do
  let name ← resolveGlobalConstNoOverload t
  let some value := (← getConstInfo name).value? | throwError "Missing tree definition"
  groupTree value

noncomputable section

def sameRows (a b : Book) : Bool :=
  keys.all fun i => input a i == input b i

theorem input_outside (b : Book) (i : Key) (h : i ∉ keys) : input b i = 0 := by
  rw [keys_mem] at h
  have e : modulus i = 1 := by
    simp [modulus, length, Nat.sub_eq_zero_of_le (le_of_not_gt h)]
  simp only [input, keyed_eq, low_eq, e, Nat.mod_one]

theorem sameRows_eq {a b : Book} (h : sameRows a b = true) : input a = input b := by
  funext i
  by_cases e : i ∈ keys
  · exact eq_of_beq (List.all_eq_true.mp h i e)
  · rw [input_outside _ _ e, input_outside _ _ e]

end
end RKPilot.Physical.Finite.Pack.Residues
