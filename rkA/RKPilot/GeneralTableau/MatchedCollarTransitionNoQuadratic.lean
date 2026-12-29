module
public import RKPilot.GeneralTableau.MatchedCollarTransitionReference

/-! An on-graph obstruction, as opposed to an ambient time-map test:
a quadratic residual cannot be absorbed by a globally O(h²) height
difference of two uniformly high-jet graphs of this completion.
The estimate below is not asserted on the physical collar alone. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.MatchedCollar
open Set Filter Metric Physical ReferenceJets AdmissionJets BridgeDetuning
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem slice_iterated_bound {n k : ℕ} {B : ℝ} {g : Plane→ℝ}
    (jet : boundedJointJet n B g) (hk : k≤n) (x L : ℝ) :
    |iteratedDeriv k (fun t => g (t,L)) x|≤B := by
  let ins : ℝ →L[ℝ] Plane := (ContinuousLinearMap.id ℝ ℝ).prod (0:ℝ→L[ℝ]ℝ)
  let a : Plane := (0,L)
  let shift := fun p : Plane => g (p+a)
  have sr : ContDiff ℝ (n:ℕ∞ω) shift := jet.1.comp (contDiff_id.add contDiff_const)
  have eq : (fun t => g (t,L))=shift ∘ ins := by funext t; simp [shift,ins,a]
  have base : ins x+a=(x,L) := by simp [ins,a]
  have direction : ‖ins 1‖=1 := by simp [ins,Prod.norm_def]
  rw [eq,iteratedDeriv_eq_iteratedFDeriv,ins.iteratedFDeriv_comp_right sr x (by exact_mod_cast hk)]
  change |iteratedFDeriv ℝ k shift (ins x) (fun _ => ins 1)|≤B
  rw [show iteratedFDeriv ℝ k shift (ins x)=iteratedFDeriv ℝ k g (ins x+a) from
    iteratedFDeriv_comp_add_right k a (ins x),base,← Real.norm_eq_abs]
  have bd := (iteratedFDeriv ℝ k g (x,L)).le_opNorm (fun _ => ins 1)
  exact (by simpa only [direction,Finset.prod_const_one,mul_one] using bd :
    ‖iteratedFDeriv ℝ k g (x,L) (fun _ => ins 1)‖≤‖iteratedFDeriv ℝ k g (x,L)‖).trans (jet.2 _ k hk)

/-- Centered secant interpolation. Third derivatives, rather than merely
second derivatives, give the strict gain over order h in the derivative
when the height itself is postulated to be order h². -/
private theorem centered_derivative_bound {f : ℝ→ℝ} {A K η : ℝ}
    (reg : ContDiff ℝ 3 f) (_A0 : 0≤A) (K0 : 0≤K) (ep : 0<η)
    (third : ∀ x, |iteratedDeriv 3 f x|≤K)
    (x : ℝ) (vp : |f (x+η)|≤A) (vm : |f (x-η)|≤A) : |deriv f x|≤A/η+K*η^2/2 := by
  let g := fun t : ℝ => f (x+t)
  have gr : ContDiff ℝ 3 g := reg.comp (contDiff_const.add contDiff_id)
  have gjet (t : ℝ) : ContDiffAt ℝ 3 g t ∧ ‖iteratedDeriv 3 g t‖≤K := by
    refine ⟨gr.contDiffAt,?_⟩
    rw [show iteratedDeriv 3 g=fun t => iteratedDeriv 3 f (x+t) from iteratedDeriv_comp_const_add 3 f x,
      Real.norm_eq_abs]
    exact third _
  have poly (t : ℝ) :
      ∑ k ∈ Finset.range (2+1), ((k.factorial:ℝ)⁻¹*t^k) • iteratedDeriv k g 0 =
        f x+t*deriv f x+t^2/2*iteratedDeriv 2 f x := by
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,iteratedDeriv_comp_const_add,g,
      add_zero,iteratedDeriv_zero,iteratedDeriv_one,smul_eq_mul]
    norm_num; ring_nf; simp
  have plus := taylor_mean_remainder_abs (n:=2) ep K0 (fun t _ => gjet t)
    (show |η|≤η by rw [abs_of_pos ep])
  have minus := taylor_mean_remainder_abs (n:=2) ep K0 (fun t _ => gjet t)
    (show |-η|≤η by rw [abs_neg,abs_of_pos ep])
  rw [poly,Real.norm_eq_abs,abs_of_pos ep] at plus
  rw [poly,Real.norm_eq_abs,abs_neg,abs_of_pos ep] at minus
  change |f (x+η)-(f x+η*deriv f x+η^2/2*iteratedDeriv 2 f x)|≤K*η^(2+1)/(Nat.factorial 2:ℝ) at plus
  change |f (x+(-η))-(f x+(-η)*deriv f x+(-η)^2/2*iteratedDeriv 2 f x)|≤K*η^(2+1)/(Nat.factorial 2:ℝ) at minus
  norm_num at plus minus
  let R₁ := f (x+η)-(f x+η*deriv f x+η^2/2*iteratedDeriv 2 f x)
  let R₂ := f (x-η)-(f x-η*deriv f x+η^2/2*iteratedDeriv 2 f x)
  have b₁ : |R₁|≤K*η^3/2 := plus
  have b₂ : |R₂|≤K*η^3/2 := by
    have eq : R₂=f (x+(-η))-(f x+(-η)*deriv f x+(-η)^2/2*iteratedDeriv 2 f x) := by
      dsimp [R₂]; rw [sub_eq_add_neg x η]; ring
    rw [eq]
    simpa only [neg_mul,neg_sq] using minus
  have eq : (2*η)*deriv f x=(f (x+η)-f (x-η))-(R₁-R₂) := by dsimp [R₁,R₂]; ring
  have db : (2*η)*|deriv f x|≤2*A+K*η^3 := by
    calc _ = |(2*η)*deriv f x| := by rw [abs_mul,abs_of_pos (by positivity : 0<2*η)]
      _ = _ := congrArg abs eq
      _ ≤ |f (x+η)-f (x-η)|+|R₁-R₂| := abs_sub ..
      _ ≤ (|f (x+η)|+|f (x-η)|)+(|R₁|+|R₂|) := add_le_add (abs_sub ..) (abs_sub ..)
      _ ≤ _ := by linarith only [vp,vm,b₁,b₂]
  have bd : |deriv f x|≤(2*A+K*η^3)/(2*η) :=
    (le_div_iff₀ (show 0<2*η by positivity)).mpr (by nlinarith only [db])
  calc _ ≤ _ := bd
    _ = _ := by field_simp [ep.ne']

-- The comparison uses only a shrinking horizontal neighbourhood of the
-- transition, not a value premise elsewhere on the completed base.
def transitionComparisonRadius (Fcost ν t : ℝ) : ℝ := Fcost*t^3*ν+t^2

private theorem difference_slice_lip {S Sf : Plane→ℝ} {B D t Fcost ν : ℝ}
    (B0 : 0≤B) (D0 : 0≤D) (tp : 0<t)
    (sj : boundedJointJet 7 B S) (fj : boundedJointJet 6 B Sf)
    (L x y : ℝ) (travel : |y-x|≤Fcost*t^3*ν)
    (pair : ∀ u : ℝ, |u-x|≤transitionComparisonRadius Fcost ν t →
      |S (u,L)-Sf (u,L)|≤D*(t^3)^2) :
    |(S (y,L)-Sf (y,L))-(S (x,L)-Sf (x,L))|≤(D+B)*t^4*|y-x| := by
  let f := fun u : ℝ => S (u,L)-Sf (u,L)
  have sr : ContDiff ℝ 3 (fun x : ℝ => S (x,L)) :=
    (sj.1.of_le (by decide : (3:ℕ∞ω)≤7)).comp (contDiff_id.prodMk contDiff_const)
  have fr : ContDiff ℝ 3 (fun x : ℝ => Sf (x,L)) :=
    (fj.1.of_le (by decide : (3:ℕ∞ω)≤6)).comp (contDiff_id.prodMk contDiff_const)
  have rg : ContDiff ℝ 3 f := sr.sub fr
  have third (u : ℝ) : |iteratedDeriv 3 f u|≤2*B := by
    dsimp [f]
    rw [iteratedDeriv_fun_sub sr.contDiffAt fr.contDiffAt]
    have b1 := slice_iterated_bound sj (show (3:ℕ)≤7 by decide) u L
    have b2 := slice_iterated_bound fj (show (3:ℕ)≤6 by decide) u L
    exact (abs_sub ..).trans (by linarith only [b1,b2])
  have derivative (u : ℝ) (hu : u∈uIcc x y) : |deriv f u|≤(D+B)*t^4 := by
    have near : |u-x|≤Fcost*t^3*ν :=
      (abs_sub_left_of_mem_uIcc hu).trans travel
    have plus : |u+t^2-x|≤transitionComparisonRadius Fcost ν t := by
      rw [show u+t^2-x=(u-x)+t^2 by ring]
      refine (abs_add_le ..).trans ?_
      rw [abs_of_nonneg (sq_nonneg t)]
      change |u-x|+t^2≤Fcost*t^3*ν+t^2
      linarith only [near]
    have minus : |u-t^2-x|≤transitionComparisonRadius Fcost ν t := by
      rw [show u-t^2-x=(u-x)-t^2 by ring]
      refine (abs_sub ..).trans ?_
      rw [abs_of_nonneg (sq_nonneg t)]
      change |u-x|+t^2≤Fcost*t^3*ν+t^2
      linarith only [near]
    have b := centered_derivative_bound rg (show 0≤D*(t^3)^2 by positivity)
      (show 0≤2*B by positivity) (sq_pos_of_pos tp) third u (pair _ plus) (pair _ minus)
    calc _ ≤ _ := b
      _ = _ := by field_simp [tp.ne']
  exact (convex_uIcc x y).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => rg.differentiable (by decide) x)
    (fun u hu => by simpa only [Real.norm_eq_abs] using derivative u hu)
    left_mem_uIcc right_mem_uIcc

/-- The cost of absorbing a completed residual if a globally quadratic
height pairing were available. It is independent of the chart selected
at the particular step. -/
def globalQuadraticResidualBudget (D B A κ ν : ℝ) : ℝ :=
  (D+B)*A*ν+(3+κ/2)*D

/-- On the literal invariant graph, a hypothesized O(h²) height
comparison in the transition neighbourhood would make its residual against
the flow graph o(h²). We express the sharper bound at h=t³:
the normal/secant terms have order t⁹ and the transport of the
difference graph has order t⁷. -/
theorem completed_residual_of_local_quadratic {ρ : Radii} {n : ℕ}
    {T : Table n} {J : Data ρ} {φ : ℝ→ℝ} {U : Uniform} {w : Wing}
    {d ν t A κ C ℓ M B₀ B₂ B D₀ Fcost : ℝ} {a1 : 1≤A}
    {χ Q : Plane→ℝ} {E : ℝ→Plane≃ₜ Plane} {P : Plane→ℝ→ℝ}
    {Jchart : (Plane × ℝ)≃ₜ (Plane × ℝ)} {S Sf : Plane→ℝ} {e : Plane≃ₜ Plane}
    (tp : 0<t) (t1 : t≤1) (_ν0 : 0≤ν) (kp : 0<κ)
    (B0 : 0≤B) (D0 : 0≤D₀) (_Fc0 : 0≤Fcost)
    (actual : actualNumericalCollar T J φ U w d ν (t^3) A κ C ℓ M B₀ B₂
      a1 χ Q E P Jchart S e)
    (first : CompletedFirstOrder E P (blendedRate J φ w ν κ χ) ν (t^3) A Fcost)
    (sj : boundedJointJet 7 B S) (fj : boundedJointJet 6 B Sf)
    (band : ∀ z, |Sf z|≤A)
    (z : Plane) (pair : ∀ u : ℝ, |u-z.1|≤transitionComparisonRadius Fcost ν t →
      |S (u,z.2)-Sf (u,z.2)|≤D₀*(t^3)^2) :
    |P z (Sf z)-Sf (E (Sf z) z)|≤globalQuadraticResidualBudget D₀ B Fcost κ ν*t^7 := by
  let h := t^3
  let p := E (Sf z) z
  let q := E (S z) z
  have hp : 0<h := pow_pos tp _
  have law : S q=P z (S z) := actual.location.invariant.2.1 z
  have atz : |S z-Sf z|≤D₀*(t^3)^2 := by
    have b := pair z.1 (by
      rw [sub_self,abs_zero]; unfold transitionComparisonRadius; positivity)
    exact b
  have gap : ℓ*(C*h*ν)≤κ*h/2 := by linarith only [actual.location.gap]
  have baseCost : |S q-S p|≤(κ*h/2)*|S z-Sf z| := by
    calc _ ≤ ℓ*‖q-p‖ := actual.location.slope q p
      _ ≤ ℓ*(C*h*ν*|S z-Sf z|) := by
        have ell0 : 0≤ℓ := (norm_nonneg _).trans (actual.first z)
        exact mul_le_mul_of_nonneg_left (actual.location.chart.base_height z (S z) (Sf z)) ell0
      _ = (ℓ*(C*h*ν))*|S z-Sf z| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right gap (abs_nonneg _)
  have normalCost : |(P z (Sf z)-Sf z)-(P z (S z)-S z)|≤3*h*|S z-Sf z| := by
    have sec := normal_increment_secant ((actual.location.chart.fixed.normal.2.2.2 z).1.differentiable (by decide))
      (actual.location.chart.fixed.normal.2.2.2 z).2.1 hp.le kp.le (Sf z) (S z)
    rwa [abs_sub_comm (Sf z) (S z)] at sec
  have pL : p.2=z.2 := by dsimp only [p]; rw [actual.location.chart.fixed.cutoff]
  have travel : |p.1-z.1|≤Fcost*h*ν := (norm_fst_le _).trans (first z (Sf z) (band z)).1
  have delta : |(S p-Sf p)-(S z-Sf z)|≤(D₀+B)*t^4*(Fcost*h*ν) := by
    have bd := difference_slice_lip B0 D0 tp sj fj z.2 z.1 p.1 travel pair
    have pe : (p.1,z.2)=p := Prod.ext rfl pL.symm
    rw [pe,show (z.1,z.2)=z from rfl] at bd
    exact bd.trans (mul_le_mul_of_nonneg_left travel (by positivity))
  have eq : P z (Sf z)-Sf p=
      ((P z (Sf z)-Sf z)-(P z (S z)-S z))+
      (S q-S p)+((S p-Sf p)-(S z-Sf z)) := by rw [law]; ring
  change |P z (Sf z)-Sf p|≤_
  rw [eq]
  calc _ ≤ |(P z (Sf z)-Sf z)-(P z (S z)-S z)|+|S q-S p|+
      |(S p-Sf p)-(S z-Sf z)| := (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ 3*h*|S z-Sf z|+(κ*h/2)*|S z-Sf z|+(D₀+B)*t^4*(Fcost*h*ν) :=
      add_le_add (add_le_add normalCost baseCost) delta
    _ ≤ (3*h)*(D₀*h^2)+(κ*h/2)*(D₀*h^2)+(D₀+B)*t^4*(Fcost*h*ν) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (atz) (by positivity))
        (mul_le_mul_of_nonneg_left (atz) (by positivity))) le_rfl
    _ = (3+κ/2)*D₀*t^9+(D₀+B)*Fcost*ν*t^7 := by dsimp [h]; ring
    _ ≤ _ := by
      have power : t^9≤t^7 := by
        rw [show (9:ℕ)=7+2 by decide,pow_add]
        exact (mul_le_of_le_one_right (pow_nonneg tp.le 7) (pow_le_one₀ tp.le t1))
      unfold globalQuadraticResidualBudget
      have b := mul_le_mul_of_nonneg_left power (show 0≤(3+κ/2)*D₀ by positivity)
      linarith only [b,show ((D₀+B)*Fcost*ν+(3+κ/2)*D₀)*t^7=
        (D₀+B)*Fcost*ν*t^7+(3+κ/2)*D₀*t^7 by ring]


/-- A positive quadratic residual forces an actual violation of any
proposed quadratic graph bound in a shrinking transition neighbourhood.
The argument is on the invariant graph itself, not on ambient points. -/
theorem completed_quadratic_forces_graph_discrepancy {ρ : Radii} {n : ℕ}
    {T : Table n} {J : Data ρ} {φ : ℝ→ℝ} {U : Uniform} {w : Wing}
    {d ν t A κ C ℓ M B₀ B₂ B D₀ Fcost β : ℝ} {a1 : 1≤A}
    {χ Q : Plane→ℝ} {E : ℝ→Plane≃ₜ Plane} {P : Plane→ℝ→ℝ}
    {Jchart : (Plane × ℝ)≃ₜ (Plane × ℝ)} {S Sf : Plane→ℝ} {e : Plane≃ₜ Plane}
    (tp : 0<t) (t1 : t≤1) (ν0 : 0≤ν) (kp : 0<κ)
    (B0 : 0≤B) (D0 : 0≤D₀) (Fc0 : 0≤Fcost)
    (actual : actualNumericalCollar T J φ U w d ν (t^3) A κ C ℓ M B₀ B₂
      a1 χ Q E P Jchart S e)
    (first : CompletedFirstOrder E P (blendedRate J φ w ν κ χ) ν (t^3) A Fcost)
    (sj : boundedJointJet 7 B S) (fj : boundedJointJet 6 B Sf)
    (band : ∀ z, |Sf z|≤A)
    (z : Plane) (low : β*(t^3)^2≤P z (Sf z)-Sf (E (Sf z) z))
    (small : globalQuadraticResidualBudget D₀ B Fcost κ ν*t<β) :
    ∃ u : ℝ, |u-z.1|≤transitionComparisonRadius Fcost ν t ∧
      D₀*(t^3)^2 < |S (u,z.2)-Sf (u,z.2)| := by
  by_contra! pair
  have ub := completed_residual_of_local_quadratic tp t1 ν0 kp B0 D0 Fc0 actual first sj fj band z pair
  have both := low.trans ((le_abs_self _).trans ub)
  have strict := mul_lt_mul_of_pos_right small (pow_pos tp 6)
  nlinarith only [both,strict,
    show globalQuadraticResidualBudget D₀ B Fcost κ ν*t*t^6=
      globalQuadraticResidualBudget D₀ B Fcost κ ν*t^7 by ring,
    show β*(t^3)^2=β*t^6 by ring]

end
end RKPilot.SmallStep.CompactFold.MatchedCollar
