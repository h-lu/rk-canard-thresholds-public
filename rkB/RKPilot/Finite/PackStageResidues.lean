module
public import RKPilot.Finite.PackCachedInput

/-!
Evaluation of the six stage residuals. The equations at the end identify
the resulting functions with the original stage codes on every key.
-/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Residues
noncomputable section

def table (b : Triple Book) : Triple Code :=
  let x := input b.a
  let y := input b.b
  let z := input b.c
  let k := sub z x
  let e := add (sub x (times 2 y)) z
  let d := add (move dKey k) (move pKey e)
  let t := add (move tKey k) (times 6321 (move rrKey e))
  ⟨add (sub (times 2 x) (times 2 y)) (times 48 (add d t)),
   add (sub (add (times 13 x) (times 12 y)) z) (times 48 (add d (times 43 (move rKey e)))),
   add (add (add (times 12 x) (times 26 y)) (times 10 z)) (times 48 (sub d t))⟩

def field (b : Triple Book) (i : Fin 3) := input (b.get i)
def row (b : Triple Book) (i : Fin 3) := place 1 ((table b).get i)
def unit := Code.atom 0 1
def base := place 26 unit
def shift (q : Input) (i : Fin 3) := add base (move sKey (row q.F i))
def den (q : Input) (i : Fin 3) := sub unit (times 2 (shift q i))
def top (q : Input) (i : Fin 3) := sub unit (times 3 (shift q i))

/-- A shifted product only needs the precision at the destination. -/
def moveMul (k : Key) (v w : Code) : Code := fun i =>
  if k ≤ i then productAt (length i) v w (i-k) else 0

theorem move_mul_eq (k : Key) (v w : Code) : move k (mul v w) = moveMul k v w := by
  funext i
  simp only [move, mul, moveMul, low_eq, productAt_eq]
  split
  · rename_i h; exact Nat.mod_mod_of_dvd _ (modulus_div (cost_sub h))
  · rfl

def gap (q : Input) (i : Fin 3) :=
  add (times 2 (input q.w)) (add (row q.U i) (moveMul sKey (row q.F i) (row q.F i)))

def slow (q : Input) (i : Fin 3) := sub (times 2 (place 26 (field q.F i))) (field q.U i)

def factor (q : Input) (i : Fin 3) :=
  add (sub unit (times 4 (place 26 base)))
    (move sKey (add (sub (times 8 (input q.w)) (times 8 (place 26 (row q.F i))))
      (times 4 (row q.U i))))

def checkF (q : Input) (i : Fin 3) :=
  sub (times 2 (mul (den q i) (field q.F i))) (mul (top q i) (gap q i))

def checkG (q : Input) (i : Fin 3) :=
  sub (mul (den q i) (slow q i))
    (mul (sub (times 2 (shift q i)) (mul (input q.B) (top q i))) (factor q i))

theorem table_eq (b : Triple Book) :
    (rows (b.map Checked.input)).map Checked.code = table b := by
  simp only [rows, dev, edge, sk, se, Triple.map, table,
    add_eq, sub_eq, move_eq, times_eq, input_eq]

theorem get_map {α β : Type} (b : Triple α) (f : α → β) (i : Fin 3) :
    f (b.get i) = (b.map f).get i := by
  fin_cases i <;> rfl

theorem row_eq (b : Triple Book) (i : Fin 3) :
    (Checked.hmul ((rows (b.map Checked.input)).get i)).code = row b i := by
  rw [hmul_eq, get_map _ Checked.code, table_eq]
  rfl

theorem field_eq (b : Triple Book) (i : Fin 3) :
    ((b.map Checked.input).get i).code = field b i := by
  rw [← get_map, input_eq]
  rfl

theorem unit_eq : (Checked.num 1).code = unit := rfl

theorem shift_eq (q : Input) (i : Fin 3) : (q.shift i).code = shift q i := by
  simp only [Input.shift, Input.base, Input.a, Input.f, add_eq, xmul_eq, unit_eq, move_eq,
    row_eq, shift, base]

theorem den_eq (q : Input) (i : Fin 3) : (q.den i).code = den q i := by
  simp only [Input.den, sub_eq, times_eq, unit_eq, shift_eq, den]

theorem top_eq (q : Input) (i : Fin 3) : (q.top i).code = top q i := by
  simp only [Input.top, sub_eq, times_eq, unit_eq, shift_eq, top]

theorem gap_eq (q : Input) (i : Fin 3) : (q.gap i).code = gap q i := by
  simp only [Input.gap, Input.height, Input.delta, Input.a, Input.z, Input.f, Input.u,
    add_eq, times_eq, input_eq, move_eq, mul_eq, move_mul_eq, row_eq, gap]

theorem slow_eq (q : Input) (i : Fin 3) : (q.slow i).code = slow q i := by
  simp only [Input.slow, Input.f, Input.u, sub_eq, times_eq, xmul_eq, field_eq, slow]

theorem factor_eq (q : Input) (i : Fin 3) : (q.factor i).code = factor q i := by
  simp only [Input.factor, Input.base, Input.height, Input.a, Input.z, Input.f, Input.u,
    add_eq, sub_eq, times_eq, unit_eq, move_eq, xmul_eq, input_eq, row_eq, factor, base]

theorem checkF_eq (q : Input) (i : Fin 3) : (q.checkF i).code = checkF q i := by
  simp only [Input.checkF, Input.f, sub_eq, times_eq, mul_eq, den_eq, top_eq, field_eq,
    gap_eq, checkF]

theorem checkG_eq (q : Input) (i : Fin 3) : (q.checkG i).code = checkG q i := by
  simp only [Input.checkG, Input.attack, sub_eq, mul_eq, times_eq, den_eq, slow_eq, shift_eq,
    input_eq, top_eq, factor_eq, checkG]

open Certificate

theorem field_congr {a b : Triple Book} (e : a.map input = b.map input) (i : Fin 3) :
    field a i = field b i := by
  rw [field, field, get_map a input, get_map b input, e]

theorem row_congr {a b : Triple Book} (e : a.map input = b.map input) (i : Fin 3) :
    row a i = row b i := by
  have ha : input a.a = input b.a := congrArg Triple.a e
  have hb : input a.b = input b.b := congrArg Triple.b e
  have hc : input a.c = input b.c := congrArg Triple.c e
  simp only [row, table, ha, hb, hc]

theorem cachedF (i : Fin 3) : (data.checkF i).code = checkF cache i := by
  have hw : input data.w = input cache.w := rowsW_eq
  simp only [checkF_eq, checkF, den, shift, top, gap, hw, field_congr fast_eq,
    row_congr fast_eq, row_congr normal_eq]

theorem cachedG (i : Fin 3) : (data.checkG i).code = checkG cache i := by
  have hw : input data.w = input cache.w := rowsW_eq
  have hb : data.B = cache.B := rfl
  simp only [checkG_eq, checkG, den, shift, slow, top, factor, hw, hb, field_congr fast_eq,
    field_congr normal_eq, row_congr fast_eq, row_congr normal_eq]

end
end RKPilot.Physical.Finite.Pack.Residues
