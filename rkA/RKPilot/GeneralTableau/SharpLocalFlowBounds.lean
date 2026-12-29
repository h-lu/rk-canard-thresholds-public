module
public import RKPilot.GeneralTableau.SharpLocalFlowJets

/-! Apply the two bounded spatial jets of the normalized actual
slope error to the real flow chord and the slope increment. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Physical FlowLimit CoupledTransport.SelectedWing
noncomputable section

theorem IntervalJet.increment {t s C : ℝ} {f : ℝ → ℝ} (ts : t≤s)
    (jet : IntervalJet (Icc t s) 1 f C) :
    |f s-f t|≤C*(s-t) := by
  obtain ⟨_,g,d,b⟩ := jet
  have e := (convex_Icc t s).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (d z hz).hasFDerivWithinAt)
    (fun z hz => by simpa only [ContinuousLinearMap.norm_toSpanSingleton,Real.norm_eq_abs] using b z hz)
    (x := t) (y := s) ⟨le_rfl,ts⟩ ⟨ts,le_rfl⟩
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ts)] using e

theorem IntervalJet.second_trapezoid {t s C : ℝ} {u g : ℝ → ℝ} (ts : t≤s) (C0 : 0≤C)
    (gjet : IntervalJet (Icc t s) 2 g C)
    (ud : ∀ z∈Icc t s, HasDerivWithinAt u (g z) (Icc t s) z) :
    |u s-u t-(s-t)/2*(g t+g s)|≤2*C*(s-t)^3 := by
  let I := Icc t s
  obtain ⟨_,p,pd,pj⟩ := gjet
  obtain ⟨_,q,qd,qb⟩ := pj
  have lip (x y : ℝ) (hx : x∈I) (hy : y∈I) : |p y-p x|≤C*|y-x| := by
    have e := (convex_Icc t s).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (qd z hz).hasFDerivWithinAt)
      (fun z hz => by simpa only [ContinuousLinearMap.norm_toSpanSingleton,Real.norm_eq_abs] using qb z hz) hx hy
    simpa only [Real.norm_eq_abs] using e
  have gt (x : ℝ) (hx : x∈I) : |g x-g t-p t*(x-t)|≤C*(x-t)^2 := by
    have e := vector_quadratic_remainder (E := ℝ) (F := ℝ) (convex_Icc t s) C0
      (D := fun z => ContinuousLinearMap.toSpanSingleton ℝ (p z))
      (fun z hz => (pd z hz).hasFDerivWithinAt)
      (fun a ha b hb => by
        have eq : ContinuousLinearMap.toSpanSingleton ℝ (p b)-ContinuousLinearMap.toSpanSingleton ℝ (p a)=
            ContinuousLinearMap.toSpanSingleton ℝ (p b-p a) := by
          apply ContinuousLinearMap.ext
          intro x
          simp [ContinuousLinearMap.toSpanSingleton_apply]; ring
        rw [eq,ContinuousLinearMap.norm_toSpanSingleton,Real.norm_eq_abs,Real.norm_eq_abs]
        exact lip a b ha hb) (x := t) (y := x) ⟨le_rfl,ts⟩ hx
    change |g x-g t-(x-t)*p t|≤C*|x-t|^2 at e
    rw [sq_abs,mul_comm (x-t)] at e
    exact e
  let f := fun z => u z-g t*(z-t)-p t*(z-t)^2/2
  have d (z : ℝ) (hz : z∈I) : HasDerivWithinAt f (g z-g t-p t*(z-t)) I z := by
    have l := (hasDerivAt_id' z).sub_const t
    convert ((ud z hz).fun_sub (l.const_mul (g t)).hasDerivWithinAt).fun_sub
      (((l.pow 2).const_mul (p t)).div_const (2:ℝ)).hasDerivWithinAt using 1
    ring
  have bound := (convex_Icc t s).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (d z hz).hasFDerivWithinAt)
    (fun z hz => by
      rw [ContinuousLinearMap.norm_toSpanSingleton,Real.norm_eq_abs]
      exact (gt z hz).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr hz.1) (sub_le_sub_right hz.2 t) 2) C0))
    (x := t) (y := s) ⟨le_rfl,ts⟩ ⟨ts,le_rfl⟩
  simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ts)] at bound
  have a : |u s-u t-g t*(s-t)-p t*(s-t)^2/2|≤C*(s-t)^3 := by
    have e : f s-f t=u s-u t-g t*(s-t)-p t*(s-t)^2/2 := by unfold f; ring
    rw [e] at bound
    exact bound.trans_eq (by ring)
  rw [show u s-u t-(s-t)/2*(g t+g s) =
      (u s-u t-g t*(s-t)-p t*(s-t)^2/2)-(s-t)/2*(g s-g t-p t*(s-t)) by ring]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤(s-t)/2)]
  have b := mul_le_mul_of_nonneg_left (gt s ⟨ts,le_rfl⟩) (show 0≤(s-t)/2 by positivity)
  nlinarith only [a,b,mul_nonneg C0 (pow_nonneg (sub_nonneg.mpr ts) 3)]

def actualChordBudget (S M : ℝ) := 54*actualSlopeRemainderBudget S+11*S*M
def actualSlopeIncrementBudget (S M : ℝ) :=
  2*M+3*(profileLinearSlopeBudget S+slopeBootstrapBudget S)

set_option maxHeartbeats 2000000 in
/-- The actual flow chord and slope difference now have the required
mixed order. The canonical chord is exactly zero; the first
fold-dependent chord is -varsigma r F3 H³/16. The cross term can
use the slope difference H with an O(Hr) error. -/
theorem actual_flow_cell_coefficients {ρ : Radii} {J : Data ρ} {w : Wing}
    {u p : ℝ → ℝ} {r L P S t s H M : ℝ}
    (Hp : 0<H) (Hr : H≤r) (r1 : r≤1) (S1 : 1≤S) (M0 : 0≤M) (ts : t≤s)
    (mesh : s-t≤3*H) (meshJet : |s-t-H/2|≤M*H*r)
    (coeff : ∀ i, |J.1 i|≤S) (th : |Fold.theta J.1 (center J)|≤S)
    (window : |L-center J|≤S*r) (comp : J.1 3+2≠0)
    (jet : LocalRemainderJet (scaledFoldRemainder J w r L) P (S*r^2))
    (box : ∀ z∈Icc t s, ‖((z,u z):Plane)‖≤P)
    (xb : ∀ z∈Icc t s, |z|≤S) (pb : ∀ z∈Icc t s, |p z|≤S)
    (state : ∀ z∈Icc t s, |u z-(foldParabola z+r*radiusGraphJet J w z)|≤S*r^2)
    (slope : ∀ z∈Icc t s, |p z-(2*z+r*radiusGraphJetSlope J w z)|≤S*r^2)
    (der : ∀ z∈Icc t s, HasDerivWithinAt u (p z) (Icc t s) z)
    (tangent : ∀ z∈Icc t s, (scaledRates J w r L (z,u z)).2=p z*(scaledRates J w r L (z,u z)).1)
    (fast : ∀ z∈Icc t s, (1/8:ℝ)≤(scaledRates J w r L (z,u z)).1) :
    |u s-u t-(s-t)/2*(p t+p s)+outward w*r*(J.1 0+J.1 1)*H^3/16|≤
      actualChordBudget S M*H^3*r^2 ∧
    |p s-p t-H|≤actualSlopeIncrementBudget S M*H*r ∧
    |(p t+p s)/2-2*t|≤(S+profileLinearSlopeBudget S+3)*r := by
  let d := s-t
  let g := normalizedSlopeError J w r p
  let W := normalizedFlowError J w r u
  let B := actualSlopeRemainderBudget S
  let G := slopeBootstrapBudget S
  let P₁ := profileLinearSlopeBudget S
  have rp := Hp.trans_le Hr
  have S0 := zero_le_one.trans S1
  have d0 : 0≤d := sub_nonneg.mpr ts
  have r2 : r^2≤r := by nlinarith only [mul_le_of_le_one_right rp.le r1]
  obtain ⟨g1,g2⟩ := actual_flow_normalized_slope_jet rp r1 S1 coeff th window comp jet box xb pb state slope der tangent fast
  have B0 : 0≤B := (abs_nonneg _).trans (g2.value t ⟨le_rfl,ts⟩)
  have G0 : 0≤G := (abs_nonneg _).trans (g1.value t ⟨le_rfl,ts⟩)
  have Wd (z : ℝ) (hz : z∈Icc t s) : HasDerivWithinAt W (g z) (Icc t s) z :=
    ((der z hz).fun_sub (first_profile_derivative J w r z).hasDerivWithinAt).div_const _
  have ch := IntervalJet.second_trapezoid ts B0 g2 Wd
  have chp := first_profile_chord J w r t s
  have ce : u s-u t-(s-t)/2*(p t+p s)+outward w*r*(J.1 0+J.1 1)*d^3/2 =
      r^2*(W s-W t-(s-t)/2*(g t+g s)) := by
    dsimp only at chp
    have ueq (z : ℝ) : u z=foldParabola z+r*radiusGraphJet J w z+r^2*W z := by
      unfold W normalizedFlowError
      field_simp [rp.ne']; ring
    have peq (z : ℝ) : p z=2*z+r*radiusGraphJetSlope J w z+r^2*g z := by
      unfold g normalizedSlopeError
      rw [profile_slope_eq]
      field_simp [rp.ne']; ring
    rw [ueq s,ueq t,peq s,peq t]
    unfold d
    linear_combination chp
  have chordErr : |u s-u t-(s-t)/2*(p t+p s)+outward w*r*(J.1 0+J.1 1)*d^3/2|≤
      54*B*H^3*r^2 := by
    rw [ce,abs_mul,abs_of_nonneg (sq_nonneg r)]
    have b := pow_le_pow_left₀ d0 mesh 3
    exact (mul_le_mul_of_nonneg_left ch (sq_nonneg r)).trans (by
      change r^2*(2*B*d^3)≤_
      nlinarith only [mul_le_mul_of_nonneg_left b (show 0≤2*B*r^2 by positivity)])
  have f3 : |J.1 0+J.1 1|≤2*S := (abs_add_le ..).trans (by linarith only [coeff 0,coeff 1])
  have cube : |d^3-(H/2)^3|≤11*M*H^3*r := by
    rw [show d^3-(H/2)^3=(d-H/2)*(d^2+d*(H/2)+(H/2)^2) by ring,abs_mul,
      abs_of_nonneg (by positivity : 0≤d^2+d*(H/2)+(H/2)^2)]
    have a := pow_le_pow_left₀ d0 mesh 2
    have b := mul_le_mul_of_nonneg_right mesh (show 0≤H/2 by positivity)
    have e : d^2+d*(H/2)+(H/2)^2≤11*H^2 := by nlinarith only [a,b,sq_nonneg H]
    exact (mul_le_mul meshJet e (by positivity) (by positivity)).trans_eq (by ring)
  have p₁ := (profile_polynomial_jets (J := J) (w := w) rp r1 (show 1≤2 by decide)
    S1 coeff th xb).2.1
  have P0 : 0≤P₁ := (abs_nonneg _).trans (p₁.value t ⟨le_rfl,ts⟩)
  refine ⟨?_,?_,?_⟩
  · have e : |outward w*r*(J.1 0+J.1 1)*(H^3/8-d^3)/2|≤11*S*M*H^3*r^2 := by
      rw [abs_div,abs_mul,abs_mul,abs_mul,outward_abs,one_mul,abs_of_pos rp,show |(2:ℝ)|=2 by norm_num]
      have c : |H^3/8-d^3|≤11*M*H^3*r := by
        have eq : H^3/8-d^3=-(d^3-(H/2)^3) := by ring
        rw [eq,abs_neg]
        exact cube
      have k := mul_le_mul (mul_le_mul_of_nonneg_left f3 rp.le) c (abs_nonneg _) (by positivity)
      linarith only [k]
    rw [show u s-u t-(s-t)/2*(p t+p s)+outward w*r*(J.1 0+J.1 1)*H^3/16 =
      (u s-u t-(s-t)/2*(p t+p s)+outward w*r*(J.1 0+J.1 1)*d^3/2)+
        outward w*r*(J.1 0+J.1 1)*(H^3/8-d^3)/2 by ring]
    exact ((abs_add_le ..).trans (add_le_add chordErr e)).trans_eq (by unfold actualChordBudget B; ring)
  · have a := IntervalJet.increment ts p₁
    have b := IntervalJet.increment ts g1
    have eq : p s-p t-H=2*(d-H/2)+(outward w*r)*(profileLinearSlope J s-profileLinearSlope J t)+r^2*(g s-g t) := by
      unfold d g normalizedSlopeError profileSlope
      field_simp [rp.ne']
      ring
    rw [eq]
    -- Apply the triangle inequality in the order of the two jets.
    refine ((abs_add_le ..).trans (add_le_add (abs_add_le ..) (le_refl _))).trans ?_
    rw [abs_mul,show |(2:ℝ)|=2 by norm_num,abs_mul,abs_mul,outward_abs,one_mul,abs_of_pos rp,
      abs_mul,abs_of_nonneg (sq_nonneg r)]
    have x := mul_le_mul_of_nonneg_left a rp.le
    have y := mul_le_mul_of_nonneg_left b (sq_nonneg r)
    have x' := mul_le_mul_of_nonneg_left mesh (mul_nonneg rp.le P0)
    have y' := mul_le_mul_of_nonneg_left mesh (mul_nonneg (sq_nonneg r) G0)
    have r' := mul_le_mul_of_nonneg_right r2 (show 0≤3*G*H by positivity)
    unfold actualSlopeIncrementBudget
    change _≤(2*M+3*(P₁+G))*H*r
    nlinarith only [mul_le_mul_of_nonneg_left meshJet (by norm_num : (0:ℝ)≤2),x,y,x',y',r']
  · have qj (z : ℝ) (hz : z∈Icc t s) : |p z-2*z|≤(S+P₁)*r := by
      rw [show p z-2*z=(p z-(2*z+r*radiusGraphJetSlope J w z))+(outward w*r)*profileLinearSlope J z by
        unfold radiusGraphJetSlope profileLinearSlope; ring]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_mul,outward_abs,one_mul,abs_of_pos rp]
      nlinarith only [slope z hz,mul_le_mul_of_nonneg_left (p₁.value z hz) rp.le,
        mul_le_mul_of_nonneg_left r2 S0]
    rw [show (p t+p s)/2-2*t=((p t-2*t)+(p s-2*s))/2+d by unfold d; ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_div,show |(2:ℝ)|=2 by norm_num,abs_of_nonneg d0]
    have e := abs_add_le (p t-2*t) (p s-2*s)
    nlinarith only [e,qj t ⟨le_rfl,ts⟩,qj s ⟨ts,le_rfl⟩,mesh,Hr]

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
