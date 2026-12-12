module
public import LeanCert.Core.IntervalRat.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKPilot.Enclosure
open LeanCert.Core
open IntervalRat

def box (l h : ℚ) (ok : l ≤ h := by decide +kernel) : IntervalRat := ⟨l,h,ok⟩

theorem ofNat_mem (n : ℕ) : (n : ℝ) ∈ singleton (n : ℚ) := by
  simpa only [Rat.cast_natCast] using mem_singleton (n : ℚ)

theorem mem_div {x y : ℝ} {I J : IntervalRat} (hx : x ∈ I) (hy : y ∈ J)
    (safe : ¬J.containsZero) :
    x/y ∈ mulFast I (invNonzero ⟨J,safe⟩) := by
  have nonzero : y ≠ 0 := by
    rintro rfl
    apply safe
    exact_mod_cast (mem_def _ _).mp hy
  rw [div_eq_mul_inv]
  exact mem_mulFast hx (mem_invNonzero (I := ⟨J,safe⟩) hy nonzero)

theorem contains {x : ℝ} {I : IntervalRat} {l h : ℚ}
    (hx : x ∈ I) (check : l ≤ I.lo ∧ I.hi ≤ h) :
    x ∈ box l h (check.1.trans (I.le.trans check.2)) := by
  exact ⟨le_trans (by exact_mod_cast check.1) hx.1, hx.2.trans (by exact_mod_cast check.2)⟩

theorem strictly {x : ℝ} {I : IntervalRat} {l h : ℚ}
    (hx : x ∈ I) (check : l < I.lo ∧ I.hi < h) :
    (l : ℝ) < x ∧ x < (h : ℝ) :=
  ⟨lt_of_lt_of_le (by exact_mod_cast check.1) hx.1,
    lt_of_le_of_lt hx.2 (by exact_mod_cast check.2)⟩

open Lean Meta Elab Tactic in
/-- Build the LeanCert membership proof bottom up, so every intermediate box
is inferred from its operands. A quotient requires a kernel proof of separation. -/
private meta partial def membershipProof (x : Expr) : TacticM Expr := do
  for localDecl in ← getLCtx do
    let type ← instantiateMVars localDecl.type
    if type.isAppOfArity ``Membership.mem 5 &&
        type.getAppArgs[1]!.isConstOf ``IntervalRat then
      if ← withReducible (isDefEq type.appArg! x) then
        return localDecl.toExpr
  if x.isAppOfArity ``OfNat.ofNat 3 then
    let castProof ← mkAppM ``ofNat_mem #[x.getAppArgs[1]!]
    let expected := mkApp (← inferType castProof).appFn! x
    return ← elabTerm (← `(by norm_num [IntervalRat.mem_def, IntervalRat.singleton])) (some expected)
  if x.isAppOf ``Neg.neg then
    return ← mkAppM ``IntervalRat.mem_neg #[← membershipProof x.appArg!]
  let operation := x.getAppFn.constName?
  let rules := [(``HAdd.hAdd, ``IntervalRat.mem_add), (``HSub.hSub, ``IntervalRat.mem_sub),
    (``HMul.hMul, ``IntervalRat.mem_mulFast), (``HDiv.hDiv, ``mem_div)]
  for (op, rule) in rules do
    if operation == some op then
      let left ← membershipProof x.appFn!.appArg!
      let right ← membershipProof x.appArg!
      if op == ``HDiv.hDiv then
        let interval := (← inferType right).appFn!.appArg!
        let condition := mkNot (← mkAppM ``IntervalRat.containsZero #[interval])
        let safe ← elabTerm (← `(by decide +kernel)) (some condition)
        return ← mkAppM rule #[left, right, safe]
      return ← mkAppM rule #[left, right]
  throwError "No interval hypothesis or arithmetic rule for {x}"

open Lean Meta Elab Tactic in
elab "rk_enclose" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.isAppOfArity ``Membership.mem 5 do throwError "Expected interval membership"
  let proof ← membershipProof target.appArg!
  let inferred ← inferType proof
  let expectedBox ← instantiateMVars target.appFn!.appArg!
  if expectedBox.isMVar then expectedBox.mvarId!.assign inferred.appFn!.appArg!
  unless ← isDefEq inferred target do throwError "The enclosure does not match {target.appArg!}"
  closeMainGoalUsing `rk_enclose fun _ _ => pure proof

end RKPilot.Enclosure
