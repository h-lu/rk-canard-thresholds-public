module
public import RKPilot.Finite.PackBatch

/-!
The digit radix is a power of two. At a given output key, only the low
bits of each operand of a convolution can affect the answer. These lemmas
give an alternative evaluator for the original, unmodified `Code` operations.
All the equalities hold for arbitrary inputs.
-/
@[expose] public section
namespace RKPilot.Physical.Finite.Pack.Residues
noncomputable section

def limit (d : ℕ) : ℕ := 1 <<< (240 * d)
def takeLow (d x : ℕ) : ℕ := x &&& (limit d - 1)
def bound (i : Key) := limit (length i)
def low (i : Key) := takeLow (length i)

theorem limit_eq (d : ℕ) : limit d = radix^d := by
  rw [limit, Nat.shiftLeft_eq, one_mul, radix, pow_mul]

theorem takeLow_eq (d x : ℕ) : takeLow d x = x % radix^d := by
  rw [takeLow, limit_eq, radix, ← pow_mul, Nat.and_two_pow_sub_one_eq_mod]

theorem bound_eq (i : Key) : bound i = modulus i := by
  exact limit_eq _

theorem low_eq (i : Key) (n : ℕ) : low i n = n % modulus i := by
  exact takeLow_eq _ _

/-- The signed row uses the same two accumulators as `Book.signedSum`. -/
def sums (l : List ℕ) : ℕ × ℕ :=
  l.foldr (fun u r =>
    let x := (u >>> 11) <<< (240 * (26 * ((u >>> 5) &&& 31) + (u &&& 31)))
    if ((u >>> 10) &&& 1) == 0 then (x + r.1, r.2) else (r.1, x + r.2)) (0,0)

theorem sums_eq (l : List ℕ) : sums l = Book.signedSum l := by
  have mask₅ (u : ℕ) : u &&& 31 = u % 32 := Nat.and_two_pow_sub_one_eq_mod u 5
  have mask₁ (u : ℕ) : u &&& 1 = u % 2 := Nat.and_two_pow_sub_one_eq_mod u 1
  simp only [sums, mask₅, mask₁, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, pow_mul,
    Book.signedSum, Book.part, Book.mag, Book.degX, Book.degH, Book.positive, radix]
  rfl

/-- Evaluate each coordinate to a numeral before looking up a shared row. -/
def force (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | k+1 => f (k+1)

theorem force_eq (f : ℕ → ℕ) (k : ℕ) : force f k = f k := by
  cases k <;> rfl

def keyed (f : Code) (i : Key) :=
  force (fun a => force (fun b => force (fun c => force (fun d => force
    (fun e => f (a,b,c,d,e)) i.2.2.2.2) i.2.2.2.1) i.2.2.1) i.2.1) i.1

theorem keyed_eq (f : Code) : keyed f = f := by
  funext i
  simp only [keyed, force_eq]

def input (b : Book) : Code := keyed fun i =>
  let s := sums (b i)
  low i (s.1 + (bound i - low i s.2))

def add (v w : Code) : Code := fun i => low i (v i + w i)
def sub (v w : Code) : Code := fun i => low i (v i + (bound i - low i (w i)))
def times (a : ℕ) (v : Code) : Code := fun i => low i (a * v i)
def place (a : ℕ) (v : Code) : Code := fun i => low i (v i <<< (240 * a))
def move (j : Key) (v : Code) : Code := fun i => if j ≤ i then low i (v (i-j)) else 0

/-- A zero left residue needs no right residue. -/
def term (d x y : ℕ) :=
  let r := takeLow d x
  if r == 0 then 0 else r * takeLow d y

def productAt (d : ℕ) (v w : Code) (i : Key) : ℕ :=
  takeLow d (((below i).map fun j => term d (keyed v j) (keyed w (i-j))).sum)

def mul (v w : Code) : Code := fun i => productAt (length i) v w i

theorem term_eq (d x y : ℕ) : term d x y = x % radix^d * (y % radix^d) := by
  simp only [term, takeLow_eq, beq_iff_eq]
  split
  · rename_i h; rw [h, zero_mul]
  · rfl

theorem sum_eq (d : ℕ) (i : Key) (v w : Code) (l : List Key) :
    (l.map (fun j => term d (v j) (w (i-j)))).sum % radix^d =
    (l.map (fun j => v j * w (i-j))).sum % radix^d := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod, ih, term_eq, Nat.mod_mul_mod, Nat.mul_mod_mod,
      Nat.add_mod_mod, Nat.mod_add_mod]

theorem productAt_eq (d : ℕ) (v w : Code) (i : Key) :
    productAt d v w i = ((below i).map (fun j => v j * w (i-j))).sum % radix^d := by
  simp only [productAt, keyed_eq, takeLow_eq, sum_eq]

theorem input_eq (b : Book) : (Checked.input b).code = input b := by
  change canonical (Book.code b) = _
  funext i
  simp only [input, canonical_eq, keyed_eq, sums_eq, low_eq, bound_eq, Book.code, Book.read]

theorem add_eq (p q : Checked) : (p+q).code = add p.code q.code := by
  change canonical (Code.add p.code q.code) = _
  funext i
  simp only [canonical_eq, add, low_eq, Code.add]

theorem sub_eq (p q : Checked) : (p-q).code = sub p.code q.code := by
  change canonical (Code.sub p.code q.code) = _
  funext i
  simp only [canonical_eq, sub, low_eq, bound_eq, Code.sub, Code.neg]

theorem times_eq (a : ℕ) (p : Checked) : (Checked.times a p).code = times a p.code := by
  change canonical (Code.scale a p.code) = _
  funext i
  simp only [canonical_eq, times, low_eq, Code.scale]

theorem place_eq (a : ℕ) (v : Code) : canonical (Code.scale (radix^a) v) = place a v := by
  rw [canonical_eq]
  funext i
  rw [place, low_eq, Code.scale, Nat.shiftLeft_eq, pow_mul, radix, mul_comm]

theorem xmul_eq (p : Checked) : (Checked.xmul p).code = place 26 p.code :=
  place_eq 26 _

theorem hmul_eq (p : Checked) : (Checked.hmul p).code = place 1 p.code := by
  change canonical (Code.scale radix p.code) = _
  simpa only [pow_one] using place_eq 1 p.code

theorem move_eq (j : Key) (p : Checked) : (Checked.move j p).code = move j p.code := by
  change canonical (Code.shift j 1 p.code) = _
  funext i
  simp only [canonical_eq, move, low_eq, Code.shift, one_mul]

theorem mul_eq (p q : Checked) : (p*q).code = mul p.code q.code := by
  change canonical (Code.mul p.code q.code) = _
  funext i
  simp only [canonical_eq, mul, productAt_eq, Code.mul, modulus]

/-- Use a single reduction for a set of output rows. -/
def zeroOn (l : List Key) (v : Code) : Bool :=
  l.all fun i => low i (v i) == 0

theorem zeroOn_eq (l : List Key) (v : Code) :
    zeroOn l v = (l.all fun i => v i % modulus i == 0) := by
  simp only [zeroOn, low_eq]

theorem batch_of_zeroOn {v w : Code} {j : Fin 16} (e : v = w)
    (h : zeroOn (keys.filter fun i => bucket i == j) w = true) : batch v j = true := by
  rwa [zeroOn_eq, ← e] at h

end
end RKPilot.Physical.Finite.Pack.Residues
