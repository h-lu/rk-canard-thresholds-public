module
public import RKPilot.GeneralTableau.NumericCellConsistency

/-! Second-order spatial quadrature of an actual tangent graph on a
closed interval. It uses only exact tangency and first-order Taylor
estimates of the vector field, not an enhanced flow extension. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot
open Set
noncomputable section

def chordSlopeBudget (U : ℝ) : ℝ := 8*(1+U)*U^2

def chordTaylorBudget (U M : ℝ) : ℝ :=
  8*((1+U)*(M*U^2+U*chordSlopeBudget U)+U^2*chordSlopeBudget U)

/-- The graph chord and endpoint slope differences at fixed spatial
endpoints, with no differentiation of the RK stopping index. -/
theorem flow_chord_trapezoid {t s U M : ℝ} {v p : ℝ → ℝ} {F : Plane → Plane}
    {D : Plane →L[ℝ] Plane}
    (ts : t ≤ s) (U1 : 1 ≤ U) (M0 : 0 ≤ M)
    (der : ∀ z ∈ Icc t s, HasDerivWithinAt v (p z) (Icc t s) z)
    (size : ∀ z ∈ Icc t s, |p z| ≤ U)
    (speed : ∀ z ∈ Icc t s, 1/8 ≤ (F (z,v z)).1)
    (tangent : ∀ z ∈ Icc t s, (F (z,v z)).2 = p z*(F (z,v z)).1)
    (lip : ∀ z ∈ Icc t s, ∀ y ∈ Icc t s,
      ‖F (z,v z)-F (y,v y)‖ ≤ U*‖((z,v z):Plane)-(y,v y)‖)
    (db : ‖D‖ ≤ U)
    (tay : ∀ z ∈ Icc t s,
      ‖F (z,v z)-F (t,v t)-D (((z,v z):Plane)-(t,v t))‖ ≤ M*‖((z,v z):Plane)-(t,v t)‖^2) :
    |p s-p t| ≤ chordSlopeBudget U*(s-t) ∧
      |v s-v t-(s-t)/2*(p t+p s)| ≤ 2*chordTaylorBudget U M*(s-t)^3 := by
  let I := Icc t s
  let q := fun z => ((z,v z):Plane)
  let A := fun z => (F (q z)).1
  let b := fun z => (F (q z)).2
  let C := chordSlopeBudget U
  let E := chordTaylorBudget U M
  have U0 := zero_le_one.trans U1
  have C0 : 0 ≤ C := by dsimp [C,chordSlopeBudget]; positivity
  have E0 : 0 ≤ E := by dsimp [E,chordTaylorBudget,chordSlopeBudget]; positivity
  have ht : t ∈ I := ⟨le_rfl,ts⟩
  have hs : s ∈ I := ⟨ts,le_rfl⟩
  have graphLip (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) :
      ‖q y-q x‖ ≤ U*|y-x| := by
    have e := (convex_Icc t s).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (der z hz).hasFDerivWithinAt)
      (fun z hz => by simpa only [ContinuousLinearMap.norm_toSpanSingleton,Real.norm_eq_abs] using size z hz) hx hy
    rw [show ‖q y-q x‖ = max |y-x| |v y-v x| by rfl,max_le_iff]
    exact ⟨(one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right U1 (abs_nonneg _)),e⟩
  have rateLip (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) :
      ‖F (q y)-F (q x)‖ ≤ U^2*|y-x| :=
    (lip y hy x hx).trans ((mul_le_mul_of_nonneg_left (graphLip x hx y hy) U0).trans_eq (by ring))
  have slopeLip (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) :
      |p y-p x| ≤ C*|y-x| := by
    have a := (norm_fst_le (F (q y)-F (q x))).trans (rateLip x hx y hy)
    have f := (norm_snd_le (F (q y)-F (q x))).trans (rateLip x hx y hy)
    change |A y-A x| ≤ _ at a
    change |b y-b x| ≤ _ at f
    have pos : 0 < A y := (by norm_num : 0 < (1/8:ℝ)).trans_le (speed y hy)
    have eq : A y*(p y-p x) = (b y-b x)-p x*(A y-A x) := by
      rw [show b x = p x*A x from tangent x hx,show b y = p y*A y from tangent y hy]; ring
    have e := (abs_sub (b y-b x) (p x*(A y-A x))).trans
      (add_le_add f (show |p x*(A y-A x)| ≤ U*(U^2*|y-x|) by
        rw [abs_mul]; exact mul_le_mul (size x hx) a (abs_nonneg _) U0))
    rw [← eq,abs_mul,abs_of_pos pos] at e
    have b := mul_le_mul_of_nonneg_right (speed y hy) (abs_nonneg (p y-p x))
    change (1/8:ℝ)*|p y-p x| ≤ A y*|p y-p x| at b
    dsimp [C,chordSlopeBudget]
    nlinarith only [b,e]
  have first (x : ℝ) (hx : x ∈ I) : |v x-v t-p t*(x-t)| ≤ C*(x-t)^2 := by
    let f := fun x => v x-p t*(x-t)
    have sub : Icc t x ⊆ I := Icc_subset_Icc le_rfl hx.2
    have d (z : ℝ) (hz : z ∈ Icc t x) :
        HasDerivWithinAt f (p z-p t) (Icc t x) z := by
      unfold f
      simpa only [mul_one] using ((der z (sub hz)).mono sub).fun_sub
        ((((hasDerivAt_id' z).sub_const t).const_mul (p t)).hasDerivWithinAt)
    have e := (convex_Icc t x).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (d z hz).hasFDerivWithinAt)
      (fun z hz => by
        rw [ContinuousLinearMap.norm_toSpanSingleton,Real.norm_eq_abs]
        exact (slopeLip t ht z (sub hz)).trans
          (mul_le_mul_of_nonneg_left (show |z-t| ≤ x-t by
            rw [abs_of_nonneg (sub_nonneg.mpr hz.1)]
            exact sub_le_sub_right hz.2 t) C0))
      (x := t) (y := x) ⟨le_rfl,hx.1⟩ ⟨hx.1,le_rfl⟩
    simpa only [f,sub_self,mul_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx.1),
      pow_two,mul_assoc,sub_right_comm] using e
  let V := D ((1,p t):Plane)
  let R := M*U^2+U*C
  have R0 : 0 ≤ R := by dsimp [R]; positivity
  have rateTaylor (x : ℝ) (hx : x ∈ I) :
      ‖F (q x)-F (q t)-(x-t) • V‖ ≤ R*(x-t)^2 := by
    have e : q x-q t-(x-t) • ((1,p t):Plane) = (0,v x-v t-p t*(x-t)) := by
      ext <;> simp [q, mul_comm]
    have err : ‖q x-q t-(x-t) • ((1,p t):Plane)‖ ≤ C*(x-t)^2 := by
      rw [e]
      change max |(0:ℝ)| |v x-v t-p t*(x-t)| ≤ _
      rw [abs_zero,max_eq_right (abs_nonneg _)]
      exact first x hx
    have b := graphLip t ht x hx
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at b
    have s := (mul_le_mul b b (norm_nonneg _) (mul_nonneg U0 (sub_nonneg.mpr hx.1)))
    have rem := (tay x hx).trans (show M*‖q x-q t‖^2 ≤ M*U^2*(x-t)^2 by
      nlinarith only [mul_le_mul_of_nonneg_left s M0])
    have id : F (q x)-F (q t)-(x-t) • V =
        (F (q x)-F (q t)-D (q x-q t))+D (q x-q t-(x-t) • (1,p t)) := by
      simp only [V,map_sub,map_smul]; abel
    rw [id]
    exact ((norm_add_le ..).trans (add_le_add rem
      ((D.le_of_opNorm_le db _).trans (mul_le_mul_of_nonneg_left err U0)))).trans_eq (by dsimp [R]; ring)
  let g := (V.2-p t*V.1)/A t
  have Apos : 0 < A t := (by norm_num : 0 < (1/8:ℝ)).trans_le (speed t ht)
  have slopeTaylor (x : ℝ) (hx : x ∈ I) : |p x-p t-g*(x-t)| ≤ E*(x-t)^2 := by
    let d := x-t
    have dp : 0 ≤ d := sub_nonneg.mpr hx.1
    have a := (norm_fst_le (F (q x)-F (q t)-(x-t) • V)).trans (rateTaylor x hx)
    have f := (norm_snd_le (F (q x)-F (q t)-(x-t) • V)).trans (rateTaylor x hx)
    change |A x-A t-d*V.1| ≤ R*d^2 at a
    change |b x-b t-d*V.2| ≤ R*d^2 at f
    have aa := (norm_fst_le (F (q x)-F (q t))).trans (rateLip t ht x hx)
    change |A x-A t| ≤ U^2*|d| at aa
    have pp := slopeLip t ht x hx
    change |p x-p t| ≤ C*|d| at pp
    rw [abs_of_nonneg dp] at aa pp
    have eq : A t*(p x-p t-g*d) =
        (b x-b t-d*V.2)-p t*(A x-A t-d*V.1)-(A x-A t)*(p x-p t) := by
      have k : A t*g = V.2-p t*V.1 := by dsimp [g]; field_simp [Apos.ne']
      have bx : b x = p x*A x := tangent x hx
      have bt : b t = p t*A t := tangent t ht
      rw [bx,bt]
      nlinarith only [congrArg (fun v : ℝ => v*d) k]
    have e := (abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add f (show |p t*(A x-A t-d*V.1)| ≤ U*(R*d^2) by
        rw [abs_mul]; exact mul_le_mul (size t ht) a (abs_nonneg _) U0)))
      (show |(A x-A t)*(p x-p t)| ≤ (U^2*d)*(C*d) by
        rw [abs_mul]; exact mul_le_mul aa pp (abs_nonneg _) (by positivity)))
    rw [← eq,abs_mul,abs_of_pos Apos] at e
    have low := mul_le_mul_of_nonneg_right (speed t ht) (abs_nonneg (p x-p t-g*d))
    change (1/8:ℝ)*|p x-p t-g*d| ≤ A t*|p x-p t-g*d| at low
    change |p x-p t-g*d| ≤ E*d^2
    dsimp [E,chordTaylorBudget,R]
    nlinarith only [low,e]
  have second :
      |v s-v t-p t*(s-t)-g*(s-t)^2/2| ≤ E*(s-t)^3 := by
    let f := fun x => v x-p t*(x-t)-g*(x-t)^2/2
    have d (z : ℝ) (hz : z ∈ I) : HasDerivWithinAt f (p z-p t-g*(z-t)) I z := by
      unfold f
      convert ((der z hz).sub ((((hasDerivAt_id' z).sub_const t).const_mul (p t)).hasDerivWithinAt)).sub
        (((((hasDerivAt_id' z).sub_const t).pow 2).const_mul g).div_const (2:ℝ)).hasDerivWithinAt using 1
      ring
    have e := (convex_Icc t s).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (d z hz).hasFDerivWithinAt)
      (fun z hz => by
        rw [ContinuousLinearMap.norm_toSpanSingleton,Real.norm_eq_abs]
        have b : z-t ≤ s-t := sub_le_sub_right hz.2 t
        have sq : (z-t)^2 ≤ (s-t)^2 := by
          nlinarith only [mul_le_mul b b (sub_nonneg.mpr hz.1) (sub_nonneg.mpr ts)]
        exact (slopeTaylor z hz).trans (mul_le_mul_of_nonneg_left sq E0))
      (x := t) (y := s) ht hs
    simpa only [f,sub_self,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,sub_zero,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ts),sub_right_comm,pow_succ (s-t) 2,mul_assoc] using e
  refine ⟨by simpa [abs_of_nonneg (sub_nonneg.mpr ts),C] using slopeLip t ht s hs,?_⟩
  have id : v s-v t-(s-t)/2*(p t+p s) =
      (v s-v t-p t*(s-t)-g*(s-t)^2/2)-(s-t)/2*(p s-p t-g*(s-t)) := by ring
  rw [id]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (s-t)/2)]
  exact (add_le_add second (mul_le_mul_of_nonneg_left (slopeTaylor s hs) (by positivity))).trans
    (by nlinarith only [mul_nonneg E0 (pow_nonneg (sub_nonneg.mpr ts) 3)])

end
end RKPilot.SmallStep.CompactFold.NumericRoot
