module
public import RKPilot.GeneralTableau.NumericRootScales

/-! Polynomial Gaussian summability and localization on the actual mesh.
In contrast to an absolute section estimate, the suffix estimate keeps the
terminal term separate at each retained node. It never divides that term
by a step size. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Finset ParallelWeightedTransport
noncomputable section

def gaussianBudget (a : ℝ) (p : ℕ) : ℝ :=
  2^(p+2)*(1+(Nat.factorial (p+2):ℝ)/a^(p+2))

theorem gaussianBudget_pos {a : ℝ} (ap : 0 < a) (p : ℕ) :
    0 < gaussianBudget a p := by
  unfold gaussianBudget
  positivity

/-- A single inverse-square summable majorant for any fixed polynomial
degree. The degree and the Gaussian exponent do not depend on H. -/
theorem gaussian_poly_bound {a z : ℝ} (ap : 0 < a) (z0 : 0 ≤ z) (p : ℕ) :
    Real.exp (-a*z^2)*(1+z)^p ≤ gaussianBudget a p/(1+z)^2 := by
  have b : 0 < 1+z := by positivity
  apply (le_div_iff₀ (sq_pos_of_pos b)).mpr
  rw [mul_assoc, ← pow_add]
  let n := p+2
  change Real.exp (-a*z^2)*(1+z)^n ≤ gaussianBudget a p
  by_cases hz : z ≤ 1
  · have e : Real.exp (-a*z^2) ≤ 1 := by
      rw [show (1:ℝ) = Real.exp 0 by simp]; exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg ap.le (sq_nonneg z)])
    have pow : (1+z)^n ≤ (2:ℝ)^n := pow_le_pow_left₀ b.le (by linarith) n
    refine (mul_le_mul e pow (by positivity) zero_le_one).trans ?_
    unfold gaussianBudget
    rw [one_mul]
    have h : 0 ≤ (Nat.factorial (p+2):ℝ)/a^(p+2) := by positivity
    exact le_mul_of_one_le_right (by positivity) (by linarith only [h])
  · have hz : 1 ≤ z := le_of_lt (lt_of_not_ge hz)
    have e := Real.pow_div_factorial_le_exp (a*z^2) (by positivity) n
    have q : (1+z)^n ≤ 2^n*(z^2)^n := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ b.le
      nlinarith only [hz,mul_le_mul_of_nonneg_left hz z0]
    have t : (2:ℝ)^n*(z^2)^n ≤ 2^n*((Nat.factorial n:ℝ)/a^n)*Real.exp (a*z^2) := by
      have m := mul_le_mul_of_nonneg_left e
        (show 0 ≤ (2:ℝ)^n*((Nat.factorial n:ℝ)/a^n) by positivity)
      rw [mul_pow] at m
      calc
        _ = (2:ℝ)^n*((Nat.factorial n:ℝ)/a^n)*((a^n*(z^2)^n)/(Nat.factorial n:ℝ)) := by
          field_simp
        _ ≤ _ := m
    rw [show -a*z^2 = -(a*z^2) by ring, Real.exp_neg, inv_mul_eq_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    exact (q.trans t).trans (mul_le_mul_of_nonneg_right
      (by unfold gaussianBudget; change (2:ℝ)^n*_ ≤ _; gcongr; linarith) (Real.exp_pos _).le)

theorem mesh_mono {H : ℝ} {z : ℕ → ℝ} {N : ℕ} (Hp : 0 < H)
    (mesh : ∀ j < N, z (j+1)-z j ∈ Icc (H/8) (3*H))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : z i ≤ z j := by
  apply sub_nonneg.mp
  rw [← sum_Ico_sub z hij]
  exact sum_nonneg fun k hk => (by positivity : 0 ≤ H/8).trans
    (mesh k ((mem_Ico.mp hk).2.trans_le hj)).1

/-- The comparison product from node i to node j, with the actual factors. -/
def segmentWeight (A : ℕ → ℝ) (i j : ℕ) : ℝ := ∏ k ∈ Ico i j,A k

def momentBudget (a : ℝ) (p : ℕ) : ℝ := 32*4^p*gaussianBudget a p

theorem momentBudget_pos {a : ℝ} (ap : 0 < a) (p : ℕ) :
    0 < momentBudget a p := by
  have := gaussianBudget_pos ap p
  unfold momentBudget
  positivity

/-- Quantitative summability on *any suffix*, including an arbitrarily
short suffix. A polynomial in the starting abscissa survives; the
constant is independent of the number of cells. -/
theorem mesh_gaussian_suffix {a H : ℝ} {z : ℕ → ℝ} {N i : ℕ}
    (ap : 0 < a) (Hp : 0 < H) (H1 : H ≤ 1) (hi : i ≤ N)
    (nodes : ∀ j ≤ N, 0 ≤ z j)
    (mesh : ∀ j < N, z (j+1)-z j ∈ Icc (H/8) (3*H)) (p : ℕ) :
    H*∑ j ∈ Ico i N, Real.exp (-a*(z j^2-z i^2))*(1+z (j+1))^p ≤
      momentBudget a p*(1+z i)^p := by
  let t := fun j => z (i+j)-z i
  have t0 : t 0 = 0 := by simp [t]
  have tn (j : ℕ) (hj : j ≤ N-i) : 0 ≤ t j :=
    sub_nonneg.mpr (mesh_mono Hp mesh (by omega) (by omega))
  have tm (j : ℕ) (hj : j < N-i) : t (j+1)-t j ∈ Icc (H/8) (3*H) := by
    have eq : t (j+1)-t j = z (i+j+1)-z (i+j) := by
      dsimp [t]; rw [← Nat.add_assoc]; ring
    rw [eq]; exact mesh _ (by omega)
  have count := reciprocal_mesh_sum Hp H1 t0 tn tm
  have zi := nodes i hi
  have cell (j : ℕ) (hj : j ∈ range (N-i)) :
      Real.exp (-a*(z (i+j)^2-z i^2))*(1+z (i+j+1))^p ≤
        4^p*(1+z i)^p*gaussianBudget a p*(1/(1+t j)^2) := by
    have hj' := mem_range.mp hj
    have tj := tn j hj'.le
    have zj := nodes (i+j) (by omega)
    have zn := nodes (i+j+1) (by omega)
    have exp : Real.exp (-a*(z (i+j)^2-z i^2)) ≤ Real.exp (-a*(t j)^2) := by
      apply Real.exp_le_exp.mpr
      have e : (t j)^2 ≤ z (i+j)^2-z i^2 := by
        dsimp [t]
        nlinarith only [mul_nonneg zi tj]
      exact mul_le_mul_of_nonpos_left e (by linarith only [ap])
    have x : 1+z (i+j+1) ≤ 4*(1+z i)*(1+t j) := by
      have mm := (mesh (i+j) (by omega)).2
      dsimp [t] at *
      nlinarith only [mm,H1,zi,tj,mul_nonneg zi tj]
    calc
      _ ≤ Real.exp (-a*(t j)^2)*(4*(1+z i)*(1+t j))^p :=
        mul_le_mul exp (pow_le_pow_left₀ (by linarith only [zn]) x p) (by positivity) (by positivity)
      _ = 4^p*(1+z i)^p*(Real.exp (-a*(t j)^2)*(1+t j)^p) := by simp only [mul_pow]; ring
      _ ≤ _ := by
        have b := mul_le_mul_of_nonneg_left (gaussian_poly_bound ap tj p)
          (show 0 ≤ (4:ℝ)^p*(1+z i)^p by positivity)
        exact b.trans_eq (by ring)
  rw [sum_Ico_eq_sum_range]
  have su := sum_le_sum cell
  rw [← mul_sum] at su
  calc
    _ ≤ H*(4^p*(1+z i)^p*gaussianBudget a p*∑ j ∈ range (N-i),1/(1+t j)^2) :=
      mul_le_mul_of_nonneg_left su Hp.le
    _ = (4^p*(1+z i)^p*gaussianBudget a p)*(H*∑ j ∈ range (N-i),1/(1+t j)^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left count (by have := (gaussianBudget_pos ap p).le; positivity)).trans_eq
      (by unfold momentBudget; ring)

theorem mesh_gaussian_sum {a H : ℝ} {z : ℕ → ℝ} {N : ℕ}
    (ap : 0 < a) (Hp : 0 < H) (H1 : H ≤ 1) (zero : z 0 = 0)
    (nodes : ∀ j ≤ N, 0 ≤ z j)
    (mesh : ∀ j < N, z (j+1)-z j ∈ Icc (H/8) (3*H)) (p : ℕ) :
    H*∑ j ∈ range N, Real.exp (-a*(z j)^2)*(1+z (j+1))^p ≤ momentBudget a p := by
  have e := mesh_gaussian_suffix ap Hp H1 (Nat.zero_le N) nodes mesh p
  simpa [Nat.Ico_zero_eq_range,zero] using e

/-- A genuinely local Green identity at any node of the same retained
chain, not at a newly chosen terminal. -/
theorem suffix_green {N i : ℕ} {A rho e : ℕ → ℝ} (hi : i ≤ N)
    (cell : ∀ j < N, e j = A j*e (j+1)+rho j) :
    e i = segmentWeight A i N*e N+
      ∑ j ∈ Ico i N, segmentWeight A i j*rho j := by
  let t := fun j => e (i+j)
  let m := fun j => A (i+j)
  let s := fun j => rho (i+j)
  have c (j : ℕ) (hj : j < N-i) : t j = m j*t (j+1)+s j := by
    dsimp [t,m,s]
    rw [← Nat.add_assoc]
    exact cell (i+j) (by omega)
  have eq := endpoint_green c
  have last : i+(N-i) = N := Nat.add_sub_of_le hi
  rw [show t 0 = e i by simp [t],show t (N-i) = e N by simp [t,last]] at eq
  rw [segmentWeight,prod_Ico_eq_prod_range,sum_Ico_eq_sum_range]
  rw [eq]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [segmentWeight,prod_Ico_eq_prod_range,show i+j-i = j by omega]

/-- The absolute comparison localized along the actual chain. A term
depending on the endpoint remains, separately from the H² bulk. -/
theorem suffix_error {a H C T amp : ℝ} {N i : ℕ} {z A rho e : ℕ → ℝ}
    (ap : 0 < a) (Hp : 0 < H) (H1 : H ≤ 1) (C0 : 0 ≤ C) (_T0 : 0 ≤ T)
    (amp0 : 0 ≤ amp) (hi : i ≤ N)
    (nodes : ∀ j ≤ N, 0 ≤ z j)
    (mesh : ∀ j < N, z (j+1)-z j ∈ Icc (H/8) (3*H))
    (cell : ∀ j < N, e j = A j*e (j+1)+rho j)
    (weights : ∀ j ∈ Set.Icc i N, |segmentWeight A i j| ≤ amp*Real.exp (-a*(z j^2-z i^2)))
    (res : ∀ j < N, |rho j| ≤ C*(1+z (j+1))^5*H^3)
    (terminal : |e N| ≤ T) :
    |e i| ≤ C*amp*momentBudget a 5*H^2*(1+z i)^5+
      T*amp*Real.exp (-a*(z N^2-z i^2)) := by
  rw [suffix_green hi cell]
  have term : |segmentWeight A i N*e N| ≤ T*amp*Real.exp (-a*(z N^2-z i^2)) := by
    rw [abs_mul]
    exact (mul_le_mul (weights N ⟨hi,le_rfl⟩) terminal (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have bound (j : ℕ) (hj : j ∈ Finset.Ico i N) :
      |segmentWeight A i j*rho j| ≤ C*amp*H^3*(Real.exp (-a*(z j^2-z i^2))*(1+z (j+1))^5) := by
    rw [abs_mul]
    exact (mul_le_mul (weights j ⟨(Finset.mem_Ico.mp hj).1,(Finset.mem_Ico.mp hj).2.le⟩)
      (res j (Finset.mem_Ico.mp hj).2) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have su := sum_le_sum bound
  rw [← mul_sum] at su
  have total := mesh_gaussian_suffix ap Hp H1 hi nodes mesh 5
  have b := mul_le_mul_of_nonneg_left total (show 0 ≤ C*amp*H^2 by positivity)
  have sumBound : ∑ j ∈ Ico i N, |segmentWeight A i j*rho j| ≤ C*amp*momentBudget a 5*H^2*(1+z i)^5 :=
    su.trans (by nlinarith only [b])
  exact ((abs_add_le ..).trans (add_le_add term ((abs_sum_le_sum_abs ..).trans sumBound))).trans_eq (by ring)

/-- An absolute terminal discrepancy contributes O(r²) to a polynomial
majorant of *local states*. This is not a relative estimate of the
section displacement. It is used only when state errors are multiplied
by independent local powers of H. -/
theorem localized_terminal_poly {a r b t Z : ℝ}
    (ap : 0 < a) (rp : 0 < r) (bp : 0 < b)
    (t0 : 0 ≤ t) (tZ : t ≤ Z) (Zmin : b/r ≤ Z) :
    Real.exp (-a*(Z^2-t^2)) ≤ (4/b^2+2/(a*b^2))*r^2*(1+t)^2 := by
  have Zp := (div_pos bp rp).trans_le Zmin
  have ab := sq_pos_of_pos bp
  have E : Real.exp (-a*(Z^2-t^2)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg ap.le (sub_nonneg.mpr (mul_le_mul tZ tZ t0 Zp.le))])
  by_cases h : Z/2 ≤ t
  · have h1 : b ≤ 2*r*t := by
      have z := (div_le_iff₀ rp).mp Zmin
      nlinarith only [z,mul_le_mul_of_nonneg_right h rp.le]
    have hsq := pow_le_pow_left₀ bp.le h1 2
    have c : 1 ≤ (4/b^2)*r^2*(1+t)^2 := by
      have m := pow_le_pow_left₀ t0 (show t ≤ 1+t by linarith) 2
      have v := mul_le_mul_of_nonneg_left m (show 0 ≤ 4*r^2 by positivity)
      have eq : (4/b^2)*r^2*(1+t)^2 = (4*r^2*(1+t)^2)/b^2 := by ring
      rw [eq,le_div_iff₀ ab]
      nlinarith only [hsq,v]
    have v : 0 ≤ 2/(a*b^2) := by positivity
    exact E.trans (c.trans (by gcongr; linarith only [v]))
  · have tt : t ≤ Z/2 := (lt_of_not_ge h).le
    have e : a*b^2/(2*r^2) ≤ a*(Z^2-t^2) := by
      have p := pow_le_pow_left₀ (by positivity : 0 ≤ b/r) Zmin 2
      have q := pow_le_pow_left₀ t0 tt 2
      have b' : (b/r)^2 = b^2/r^2 := by ring
      rw [b'] at p
      have c := mul_le_mul_of_nonneg_left p ap.le
      have d := mul_le_mul_of_nonneg_left q ap.le
      have eq : a*b^2/(2*r^2) = a*(b^2/r^2)/2 := by ring
      rw [eq] 
      nlinarith only [c,d,mul_nonneg ap.le (sq_nonneg Z)]
    have b' := Real.add_one_le_exp (a*b^2/(2*r^2))
    have e' : a*b^2/(2*r^2) ≤ Real.exp (a*(Z^2-t^2)) := by
      exact (by linarith only [b'] : a*b^2/(2*r^2) ≤ Real.exp (a*b^2/(2*r^2))).trans (Real.exp_le_exp.mpr e)
    have inv : Real.exp (-a*(Z^2-t^2)) ≤ 2*r^2/(a*b^2) := by
      rw [show -a*(Z^2-t^2) = -(a*(Z^2-t^2)) by ring,Real.exp_neg,← one_div]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      have m := mul_le_mul_of_nonneg_left e' (show 0 ≤ 2*r^2/(a*b^2) by positivity)
      exact (show 1 = (2*r^2/(a*b^2))*(a*b^2/(2*r^2)) by field_simp) |>.trans_le m
    refine inv.trans ?_
    have q : 1 ≤ (1+t)^2 := by nlinarith only [sq_nonneg t,t0]
    calc
      _ = (2/(a*b^2))*r^2 := by ring
      _ ≤ (4/b^2+2/(a*b^2))*r^2 := by
        have v : 0 ≤ 4/b^2 := by positivity
        gcongr
        linarith only [v]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) q

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
