module
public import RKPilot.Finite.PackCachedInput
public import RKPilot.Finite.PackPartition

/-!
Horner evaluation with increasing precision. After reading n columns, each
row i needs at most n - cost i spatial digits, each consisting of 26 radix
digits. Multiplication by X advances one spatial digit. The other summand
in the translation advances the slow index, which costs two. Thus neither
can expose a discarded digit. At n = 25 this gives the original modulus.
-/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Residues
noncomputable section

def digits (n : ℕ) (i : Key) := 26 * (n - cost i)
def precision (n : ℕ) (i : Key) := radix ^ digits n i

def Agree (n : ℕ) (v w : Code) := ∀ i, v i ≡ w i [MOD precision n i]

def cut (n : ℕ) (v : Code) : Code := keyed fun i =>
  if cost i < n then takeLow (digits n i) (v i) else 0

def shortMul (n : ℕ) (u v : Code) : Code := fun i =>
  productAt (digits n i) u v i

theorem precision_dvd {n : ℕ} (hn : n ≤ 25) (i : Key) : precision n i ∣ modulus i :=
  pow_dvd_pow _ (by unfold digits length; omega)

theorem low_congr {n : ℕ} (hn : n ≤ 25) {i : Key} {x y : ℕ}
    (h : x ≡ y [MOD precision n i]) : low i x ≡ low i y [MOD precision n i] := by
  rw [low_eq, low_eq]
  exact ((Nat.mod_modEq _ _).of_dvd (precision_dvd hn i)).trans
    (h.trans ((Nat.mod_modEq _ _).of_dvd (precision_dvd hn i)).symm)

namespace Agree
variable {n : ℕ} {v w v' w' : Code}

theorem keep (h : Agree n v w) : Agree n v (cut n w) := by
  intro i
  rw [cut, keyed_eq]
  split
  · rw [takeLow_eq]
    exact (h i).trans (Nat.mod_modEq _ _).symm
  · rename_i e
    rw [show precision n i = 1 by simp [precision, digits, Nat.sub_eq_zero_of_le (le_of_not_gt e)]]
    exact Nat.modEq_one

theorem plus (hn : n ≤ 25) (h : Agree n v w) (g : Agree n v' w') :
    Agree n (add v v') (add w w') :=
  fun i => low_congr hn ((h i).add (g i))

theorem scale (hn : n ≤ 25) (k : ℕ) (h : Agree n v w) :
    Agree n (times k v) (times k w) :=
  fun i => low_congr hn ((h i).mul_left k)

theorem step (hn : n ≤ 25) (h : Agree n v w) :
    Agree n (place 1 v) (place 1 w) := by
  intro i
  apply low_congr hn
  simp only [Nat.shiftLeft_eq]
  exact (h i).mul_right _

theorem spatial (hn : n+1 ≤ 25) (h : Agree n v w) :
    Agree (n+1) (place 26 v) (place 26 w) := by
  intro i
  apply low_congr hn
  simp only [Nat.shiftLeft_eq, pow_mul]
  apply ((h i).mul_right' (radix ^ 26)).of_dvd
  rw [precision, precision, ← pow_add]
  exact pow_dvd_pow _ (by unfold digits; omega)

theorem weaken (h : Agree n v w) : Agree (n-1) v w := by
  intro i
  exact (h i).of_dvd (pow_dvd_pow _ (by unfold digits; omega))

theorem slowShift (hn : n+1 ≤ 25) (h : Agree (n-1) v w) :
    Agree (n+1) (move sKey v) (move sKey w) := by
  intro i
  simp only [move]
  split
  · rename_i e
    apply low_congr hn
    apply (h (i-sKey)).of_dvd
    have a : 2 + cost (i-sKey) = cost i := by
      rw [← show cost sKey = 2 from rfl, ← cost_add, key_sum e]
    exact pow_dvd_pow _ (by unfold digits; omega)
  · exact Nat.ModEq.rfl

theorem convolve (hn : n ≤ 25) (u : Code) (h : Agree n v w) :
    Agree n (mul u v) (shortMul n u w) := by
  intro i
  simp only [mul, shortMul, productAt_eq]
  refine ((Nat.mod_modEq _ _).of_dvd (precision_dvd hn i)).trans ?_
  apply Nat.ModEq.trans _ (Nat.mod_modEq _ _).symm
  suffices ∀ l : List Key, l ⊆ below i →
      (l.map (fun j => u j * v (i-j))).sum ≡
      (l.map (fun j => u j * w (i-j))).sum [MOD precision n i] from
    this _ (List.Subset.refl _)
  intro l
  induction l with
  | nil => exact fun _ => Nat.ModEq.rfl
  | cons j l ih =>
    intro hsub
    have a := cost_sub (below_mem.mp (hsub List.mem_cons_self))
    have d : precision n i ∣ precision n (i-j) :=
      pow_dvd_pow _ (by unfold digits; omega)
    simp only [List.map_cons, List.sum_cons]
    exact (((h (i-j)).of_dvd d).mul_left _).add
      (ih (fun _ e => hsub (List.mem_cons_of_mem _ e)))

theorem subtract (h : Agree 25 v w) (u : Code) : sub v u = sub w u := by
  funext i
  simp only [sub, low_eq]
  exact (h i).add_right _

end Agree

def total (b : Triple Book) := add (add (input b.a) (times 2 (input b.b))) (input b.c)

theorem total_eq (b : Triple Book) : (sum3 (b.map Checked.input)).code = total b := by
  simp only [sum3, Triple.map, add_eq, times_eq, input_eq, total]

/-- At step `n+1`, the convolution is followed by a shift of cost two.
It therefore suffices to compute it at precision `n-1`, with truncated subtraction. -/
def suffix (b : Book) (f : Code) : ℕ → Code
  | 0 => fun _ => 0
  | n+1 =>
    let v := suffix b f n
    cut (n+1) (add (input (Book.column b (24-n)))
      (add (place 26 v) (times 12 (move sKey (place 1 (shortMul (n-1) f v))))))

theorem suffix_agree (q : Input) (n : ℕ) (hn : n ≤ 25) :
    Agree n (q.translated n).code (suffix q.w (total q.F) n) := by
  induction n with
  | zero =>
    intro i
    change Code.atom 0 0 i ≡ 0 [MOD precision 0 i]
    simp [Code.atom, Nat.ModEq]
  | succ n ih =>
    have e := ih (by omega)
    rw [Input.translated, add_eq, input_eq, Input.extend, add_eq, xmul_eq,
      times_eq, move_eq, hmul_eq, mul_eq, Input.f, total_eq, suffix]
    exact Agree.keep (Agree.plus hn (fun _ => Nat.ModEq.rfl)
      (Agree.plus hn (e.spatial hn)
        (Agree.scale hn 12 (Agree.slowShift hn
          (Agree.step (by omega) (e.weaken.convolve (by omega) _))))))

def changeCode (q : Input) :=
  add (times 6 (place 1 (total q.U)))
    (times 72 (move sKey (place 1 (place 1 (mul (total q.F) (total q.F))))))

theorem change_eq (q : Input) : q.change.code = changeCode q := by
  simp only [Input.change, Input.u, Input.f, add_eq, times_eq, hmul_eq,
    move_eq, mul_eq, total_eq, changeCode]

def checkW (b : Book) (q : Input) := sub (sub (suffix b (total q.F) 25) (input q.w)) (changeCode q)

theorem checkW_eq (q : Input) : q.checkW.code = checkW q.w q := by
  rw [Input.checkW, sub_eq, sub_eq, Input.height, input_eq, change_eq,
    (suffix_agree q 25 le_rfl).subtract]
  rfl

theorem total_congr {a b : Triple Book} (e : a.map input = b.map input) :
    total a = total b := by
  have ha : input a.a = input b.a := congrArg Triple.a e
  have hb : input a.b = input b.b := congrArg Triple.b e
  have hc : input a.c = input b.c := congrArg Triple.c e
  simp only [total, ha, hb, hc]

open Certificate in
/-- Column extraction still reads the original book. Equality of the packed
values alone would not justify substituting inside `Book.column`. -/
theorem cachedW : data.checkW.code = checkW data.w cache := by
  have hw : input data.w = input cache.w := rowsW_eq
  simp only [checkW_eq, checkW, changeCode, total_congr fast_eq, total_congr normal_eq, hw]

theorem graphBatch_of_zeroOn {v w : Code} {j : Fin 32} (e : v = w)
    (h : zeroOn (keys.filter fun i => graphSlice i == j) w = true) : graphBatch v j = true := by
  rwa [zeroOn_eq, ← e] at h

end
end RKPilot.Physical.Finite.Pack.Residues
