module
public import RKPilot.GeneralTableau.SharpChain

/-! The Gaussian comparison with its actual mesh. The normal rate 2z is
per unit inner time. The limiting speed is 1/2, hence the spatial
Gaussian is exp(-2 z^2), not exp(-z^2). -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Finset ParallelWeightedTransport
noncomputable section

theorem small_log_error {x : ℝ} (hx : |x| ≤ 1/2) :
    |Real.log (1+x)-x| ≤ 2*x^2 := by
  have lo : 1/2 ≤ 1+x := by linarith only [(abs_le.mp hx).1]
  have pos : 0 < 1+x := by linarith only [lo]
  have up : Real.log (1+x) ≤ x := (Real.log_le_sub_one_of_pos pos).trans_eq (by ring)
  have down := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [Real.log_inv] at down
  have d : x-Real.log (1+x) ≤ x^2/(1+x) := by
    have e : x-1+1/(1+x) = x^2/(1+x) := by field_simp [pos.ne']; ring
    rw [← e,one_div]
    linarith only [down]
  rw [abs_of_nonpos (sub_nonpos.mpr up),neg_sub]
  have e := mul_le_mul_of_nonneg_left lo (show 0 ≤ 2*x^2 by positivity)
  exact d.trans ((div_le_iff₀ pos).mpr (by nlinarith only [e]))

/-- Compare the two positive exponentials without requiring a uniform
smallness of their log difference near the outer endpoint. -/
theorem exp_abs_difference (x y : ℝ) :
    |Real.exp x-Real.exp y| ≤ |x-y| *max (Real.exp x) (Real.exp y) := by
  have one (a b : ℝ) (ab : a ≤ b) :
      Real.exp b-Real.exp a ≤ (b-a)*Real.exp b := by
    have e := Real.add_one_le_exp (a-b)
    rw [Real.exp_sub] at e
    have f := (le_div_iff₀ (Real.exp_pos b)).mp e
    nlinarith only [f]
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h)),neg_sub,
      abs_of_nonpos (sub_nonpos.mpr h),neg_sub,max_eq_right (Real.exp_le_exp.mpr h)]
    exact one x y h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h),max_eq_left (Real.exp_le_exp.mpr h)]
    exact one y x h

theorem aligned_log_comparison {H r t s u v C V : ℝ} {p : ℕ}
    (Hp : 0 < H) (Hr : H ≤ r) (t0 : 0 ≤ t) (ts : t ≤ s)
    (C0 : 0 ≤ C) (V0 : 0 ≤ V)
    (smallu : |H*u/2| ≤ 1/2) (smallv : |H*v/2| ≤ 1/2)
    (ub : |u| ≤ V*(1+t)) (vb : |v| ≤ V*(1+s))
    (uj : |u-2*t| ≤ C*r*(1+t)^p) (vj : |v-2*s| ≤ C*r*(1+s)^p)
    (meshJet : |s-t-H/2| ≤ C*H*r*(1+s)^p) :
    |Real.log (alignedFactor H u v)+2*(s^2-t^2)| ≤
      (5*C+V^2)*H*r*(1+s)^(p+2) := by
  let x := H*u/2
  let y := -H*v/2
  have x1 : 0 < 1+x := by dsimp [x]; linarith only [(abs_le.mp smallu).1]
  have y1 : 0 < 1+y := by dsimp [y]; linarith only [(abs_le.mp smallv).2]
  have hlog : Real.log (alignedFactor H u v) = Real.log (1+y)-Real.log (1+x) := by
    unfold alignedFactor
    rw [show 1-H*v/2 = 1+y by dsimp [y]; ring,show 1+H*u/2 = 1+x by rfl,
      Real.log_div y1.ne' x1.ne']
  have ey := small_log_error (x := y) (by dsimp [y]; rw [neg_mul,neg_div,abs_neg]; exact smallv)
  have ex : |Real.log (1+x)-x| ≤ 2*x^2 := small_log_error smallu
  have eq : Real.log (alignedFactor H u v)+2*(s^2-t^2) =
      (Real.log (1+y)-y)-(Real.log (1+x)-x)+
      ((-H/2)*(u-2*t)+(-H/2)*(v-2*s))+(s+t)*(2*(s-t-H/2)) := by
    rw [hlog]; dsimp [x,y]; ring
  have rp : 0 < r := Hp.trans_le Hr
  have s0 := t0.trans ts
  have s1 : 1 ≤ 1+s := by linarith
  have t1 : 0 ≤ 1+t := by positivity
  have cr : 0 ≤ C*r := mul_nonneg C0 (Hp.le.trans Hr)
  have grow : (1+t)^p ≤ (1+s)^p := pow_le_pow_left₀ t1 (by linarith) p
  have sqgrow : (1+s)^2 ≤ (1+s)^(p+2) :=
    pow_le_pow_right₀ s1 (by omega)
  have pgrow : (1+s)^p ≤ (1+s)^(p+2) := pow_le_pow_right₀ s1 (by omega)
  have pgrow1 : (1+s)^(p+1) ≤ (1+s)^(p+2) := pow_le_pow_right₀ s1 (by omega)
  have dx : |x| ≤ H*V*(1+s)/2 := by
    dsimp [x]; rw [abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ)),abs_mul,abs_of_pos Hp]
    have q := ub.trans (mul_le_mul_of_nonneg_left (show 1+t ≤ 1+s by linarith) V0)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left q Hp.le) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  have dy : |y| ≤ H*V*(1+s)/2 := by
    dsimp [y]; rw [abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ)),abs_mul,abs_neg,abs_of_pos Hp]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left vb Hp.le) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  have sxy : 2*x^2+2*y^2 ≤ V^2*H*r*(1+s)^(p+2) := by
    have x := pow_le_pow_left₀ (abs_nonneg _) dx 2
    have y := pow_le_pow_left₀ (abs_nonneg _) dy 2
    rw [sq_abs] at x y
    have e : V^2*H^2*(1+s)^2 ≤ V^2*H*r*(1+s)^(p+2) := by
      calc
        _ ≤ V^2*(H*r)*(1+s)^2 := by
          have e := mul_le_mul_of_nonneg_left Hr Hp.le
          nlinarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ V^2*(1+s)^2 by positivity)]
        _ ≤ _ := by
          exact (mul_le_mul_of_nonneg_left sqgrow (by positivity : 0 ≤ V^2*(H*r))).trans_eq (by ring)
    nlinarith only [x,y,e]
  have rate : |(-H/2)*(u-2*t)+(-H/2)*(v-2*s)| ≤ C*H*r*(1+s)^(p+2) := by
    have a := uj.trans (mul_le_mul_of_nonneg_left grow cr)
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,show |(-H/2)| = H/2 by
      rw [abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ)),abs_neg,abs_of_pos Hp]]
    have b := add_le_add (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ H/2))
      (mul_le_mul_of_nonneg_left vj (by positivity : 0 ≤ H/2))
    have g := mul_le_mul_of_nonneg_left pgrow (show 0 ≤ C*H*r by positivity)
    nlinarith only [b,g]
  have mesh : |(s+t)*(2*(s-t-H/2))| ≤ 4*C*H*r*(1+s)^(p+2) := by
    rw [abs_mul,abs_of_nonneg (add_nonneg s0 t0),abs_mul,show |(2:ℝ)| = 2 by norm_num]
    have a := mul_le_mul (show s+t ≤ 2*(1+s) by linarith)
      (mul_le_mul_of_nonneg_left meshJet (by norm_num : 0 ≤ (2:ℝ))) (by positivity) (by positivity)
    have eq : 2*(1+s)*(2*(C*H*r*(1+s)^p)) = 4*C*H*r*(1+s)^(p+1) := by rw [pow_succ]; ring
    rw [eq] at a
    exact a.trans (mul_le_mul_of_nonneg_left pgrow1 (by positivity))
  rw [eq]
  have b := (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add ((abs_sub ..).trans (add_le_add ey ex)) rate)) mesh)
  nlinarith only [b,sxy]

/-- Quantitative actual-product comparison, given estimates of the
individual log increments. It uses the genuine products rather than
replacing them inside an identity. -/
theorem prefix_weight_comparison {r H a amp C : ℝ} {p N : ℕ}
    {z M : ℕ → ℝ} (rp : 0 < r) (Hp : 0 < H) (_ap : 0 < a) (a2 : a ≤ 2)
    (amp1 : 1 ≤ amp) (C0 : 0 ≤ C)
    (zero : z 0 = 0) (nodes : ∀ j ≤ N, 0 ≤ z j)
    (mesh : ∀ j < N, z (j+1)-z j ∈ Icc (H/8) (3*H))
    (pos : ∀ j < N, 0 < M j)
    (damping : ∀ j ≤ N, (∏ k ∈ range j,M k) ≤ amp*Real.exp (-a*(z j)^2))
    (cellError : ∀ j < N, |Real.log (M j)+2*(z (j+1)^2-z j^2)| ≤ C*H*r*(1+z (j+1))^p) :
    ∀ j ≤ N, |(∏ k ∈ range j,M k)-Real.exp (-2*(z j)^2)| ≤
      8*C*amp*r*(1+z j)^(p+1)*Real.exp (-a*(z j)^2) := by
  intro j hj
  let P := ∏ k ∈ range j, M k
  let Cj := C*r*(1+z j)^p
  have Pp : 0 < P := prod_pos fun k hk => pos k ((mem_range.mp hk).trans_le hj)
  have n := nodes j hj
  have logP : Real.log P = ∑ k ∈ range j, Real.log (M k) :=
    Real.log_prod fun k hk => (pos k ((mem_range.mp hk).trans_le hj)).ne'
  have count : H*(j:ℝ) ≤ 8*z j := by
    have h : (∑ k ∈ range j,H/8) ≤ ∑ k ∈ range j,(z (k+1)-z k) :=
      sum_le_sum fun k hk => (mesh k ((mem_range.mp hk).trans_le hj)).1
    rw [sum_const,card_range,nsmul_eq_mul,sum_range_sub,zero] at h
    linarith only [h]
  have id : Real.log P+2*(z j)^2 = ∑ k ∈ range j,(Real.log (M k)+2*(z (k+1)^2-z k^2)) := by
    rw [sum_add_distrib,← mul_sum,sum_range_sub (fun k => z k^2),zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,logP]
  have absLog : |Real.log P+2*(z j)^2| ≤ 8*C*r*(1+z j)^(p+1) := by
    rw [id]
    have each (k : ℕ) (hk : k ∈ range j) :
        |Real.log (M k)+2*(z (k+1)^2-z k^2)| ≤ H*Cj := by
      have b := cellError k ((mem_range.mp hk).trans_le hj)
      have zle := mesh_mono Hp mesh (show k+1 ≤ j by have := mem_range.mp hk; omega) hj
      have zp := nodes (k+1) (by have := mem_range.mp hk; omega : k+1 ≤ N)
      have q := pow_le_pow_left₀ (show 0 ≤ 1+z (k+1) by linarith) (by linarith : 1+z (k+1) ≤ 1+z j) p
      have v := mul_le_mul_of_nonneg_left q (show 0 ≤ C*H*r by positivity)
      exact b.trans (by dsimp [Cj]; nlinarith only [v])
    have e := (abs_sum_le_sum_abs ..).trans (sum_le_sum each)
    rw [sum_const,card_range,nsmul_eq_mul] at e
    have a := mul_le_mul_of_nonneg_right count (show 0 ≤ Cj by dsimp [Cj]; positivity)
    have b : 8*z j*Cj ≤ 8*C*r*(1+z j)^(p+1) := by
      rw [pow_succ]; dsimp [Cj]
      nlinarith only [mul_nonneg (show 0 ≤ 8*C*r by positivity) (show 0 ≤ (1+z j)^p by positivity)]
    linarith only [e,a,b]
  have ad := mul_le_mul_of_nonneg_right a2 (sq_nonneg (z j))
  have G := Real.exp_le_exp.mpr (show -2*z j^2 ≤ -a*z j^2 by nlinarith only [ad])
  have G' := G.trans (le_mul_of_one_le_left (Real.exp_pos _).le amp1)
  have v := exp_abs_difference (Real.log P) (-2*(z j)^2)
  rw [Real.exp_log Pp,show Real.log P-(-2*(z j)^2) = Real.log P+2*(z j)^2 by ring] at v
  exact v.trans ((mul_le_mul absLog (max_le (damping j hj) G') ((Real.exp_pos _).le.trans (le_max_right ..))
    (by positivity)).trans_eq (by ring))

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
