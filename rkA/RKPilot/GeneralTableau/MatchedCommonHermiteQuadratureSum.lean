module
public import RKPilot.GeneralTableau.MatchedCommonHermiteSharpCell
public import RKPilot.GeneralTableau.SharpChain

/-! R30. A finite Hermite summation, with the actual factors
left in the products. The value cancellation uses the discrete
primitive P_j z_j, including its terminal contribution. The
L-derivative is an exact product differentiation on a fixed-count
germ, not the differentiation of a scalar bound. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing BridgeDetuning
open FlowLimit NumericRoot NumericRoot.Sharp ParallelWeightedTransport Finset
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem hermite_square_shift {H x z : ℝ} (Hp : 0<H) (H1 : H≤1)
    (x0 : 0≤x) (z0 : 0≤z) (gap : |x-z|≤5*H) :
    |x^2-z^2|≤10*H*(6+z) := by
  rw [show x^2-z^2=(x-z)*(x+z) by ring,abs_mul,abs_of_nonneg (add_nonneg x0 z0)]
  have e : x+z≤2*(6+z) := by linarith only [(abs_le.mp gap).2,H1]
  exact (mul_le_mul gap e (by positivity) (by positivity)).trans_eq (by ring)

private theorem hermite_abs_weight {H x z : ℝ} (H1 : H≤1) (x0 : 0≤x) (z0 : 0≤z)
    (gap : |x-z|≤5*H) : |FoldResidual.hermite x|≤(6+z)^2 := by
  unfold FoldResidual.hermite
  refine (abs_sub ..).trans ?_
  rw [abs_of_nonneg (sq_nonneg x),abs_of_pos (by norm_num : (0:ℝ)<1/4)]
  have a : x≤5+z := by linarith only [(abs_le.mp gap).2,H1]
  have b := pow_le_pow_left₀ x0 a 2
  nlinarith only [b,z0]

/-- The signed Hermite sum including its finite moving terminal
moment. No approximation of P by an ideal Gaussian is used. -/
theorem finite_hermite_telescope {N : ℕ} {H r Cm Cx A : ℝ} {z x m : ℕ→ℝ}
    (Hp : 0<H) (H1 : H≤1) (rp : 0<r) (Cm0 : 0≤Cm) (Cx0 : 0≤Cx)
    (zero : z 0=0) (nodes : ∀ j≤N,0≤z j) (sources : ∀ k<N,0≤x k)
    (gap : ∀ k<N, |x k-z (k+1)|≤5*H)
    (mesh : ∀ k<N,|z (k+1)-z k-H/2|≤Cx*H*(r+H)*(1+z (k+1)))
    (mult : ∀ k<N,|m k-1+2*H*z (k+1)|≤Cm*H*(r+H)*(1+z (k+1))^2)
    (pre : ∀ j≤N,0<∏ k∈range j,m k)
    (mass : H*(∑ k∈range N,(∏ i∈range k,m i)*(6+z (k+1))^3)≤A) :
    let P := fun j=>∏ k∈range j,m k
    |H*(∑ k∈range N,P k*FoldResidual.hermite (x k))+P N*z N/2|≤
      (Cm+Cx+20)*A*(r+H)/2 := by
  let P := fun j=>∏ k∈range j,m k
  let C := Cm+Cx+20
  have C0 : 0≤C := by unfold C; positivity
  have cell (k : ℕ) (hk : k<N) :
      |m k*z (k+1)-z k+2*H*FoldResidual.hermite (x k)|≤C*H*(r+H)*(6+z (k+1))^3 := by
    let t := z (k+1)
    have t0 := nodes (k+1) (by omega)
    have id : m k*t-z k+2*H*FoldResidual.hermite (x k)=
        (t-z k-H/2)+(m k-1+2*H*t)*t+2*H*((x k)^2-t^2) := by
      unfold FoldResidual.hermite
      ring
    change |m k*t-z k+2*H*FoldResidual.hermite (x k)|≤_
    rw [id]
    refine ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans ?_
    have z1 : 1+t≤(6+t)^3 := by
      have a : 1≤6+t := by linarith only [t0]
      have b : 1+t≤6+t := by linarith
      exact b.trans (by simpa only [pow_one] using pow_le_pow_right₀ a (by decide : 1≤3))
    have z2 : (1+t)^2*t≤(6+t)^3 := by
      have e := pow_le_pow_left₀ (by positivity : 0≤1+t) (show 1+t≤6+t by linarith) 2
      exact (mul_le_mul e (show t≤6+t by linarith) t0 (by positivity)).trans_eq (by ring)
    have z3 : 6+t≤(6+t)^3 := by
      simpa only [pow_one] using (pow_le_pow_right₀ (show 1≤6+t by linarith only [t0]) (by decide : 1≤3))
    have a : |t-z k-H/2|≤Cx*H*(r+H)*(6+t)^3 :=
      (mesh k hk).trans (mul_le_mul_of_nonneg_left z1 (by positivity))
    have b : |(m k-1+2*H*t)*t|≤Cm*H*(r+H)*(6+t)^3 := by
      rw [abs_mul,abs_of_nonneg t0]
      exact (mul_le_mul_of_nonneg_right (mult k hk) t0).trans (by
        have d := mul_le_mul_of_nonneg_left z2 (show 0≤Cm*H*(r+H) by positivity)
        linarith only [d])
    have c : |2*H*((x k)^2-t^2)|≤20*H*(r+H)*(6+t)^3 := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*H)]
      have e := mul_le_mul_of_nonneg_left (hermite_square_shift Hp H1 (sources k hk) t0 (gap k hk)) (show 0≤2*H by positivity)
      have f := mul_le_mul_of_nonneg_left z3 (show 0≤20*H^2 by positivity)
      exact e.trans (by nlinarith only [f,show 0≤20*H*r*(6+t)^3 by positivity])
    unfold C
    nlinarith only [a,b,c]
  have tSum : ∑ k∈range N,P k*(m k*z (k+1)-z k+2*H*FoldResidual.hermite (x k)) =
      P N*z N+2*H*(∑ k∈range N,P k*FoldResidual.hermite (x k)) := by
    have e (k : ℕ) : P k*(m k*z (k+1)-z k+2*H*FoldResidual.hermite (x k))=
        (P (k+1)*z (k+1)-P k*z k)+2*H*(P k*FoldResidual.hermite (x k)) := by
      rw [show P (k+1)=P k*m k from prod_range_succ _ _]
      ring
    simp_rw [e,sum_add_distrib,←mul_sum]
    have tel := sum_range_sub (fun k=>P k*z k) N
    rw [tel,zero,mul_zero,sub_zero]
  have total : |P N*z N+2*H*(∑ k∈range N,P k*FoldResidual.hermite (x k))|≤C*A*(r+H) := by
    rw [←tSum]
    refine (abs_sum_le_sum_abs ..).trans ?_
    have e (k : ℕ) (hk : k∈range N) :
        |P k*(m k*z (k+1)-z k+2*H*FoldResidual.hermite (x k))|≤
          (C*(r+H))*(H*(P k*(6+z (k+1))^3)) := by
      rw [abs_mul,abs_of_pos (pre k (mem_range.mp hk).le)]
      exact (mul_le_mul_of_nonneg_left (cell k (mem_range.mp hk)) (pre k (mem_range.mp hk).le).le).trans_eq (by ring)
    have s := sum_le_sum e
    rw [←mul_sum,←mul_sum] at s
    exact s.trans ((mul_le_mul_of_nonneg_left mass (show 0≤C*(r+H) by positivity)).trans_eq (by ring))
  have e : P N*z N+2*H*(∑ k∈range N,P k*FoldResidual.hermite (x k))=
      2*(H*(∑ k∈range N,P k*FoldResidual.hermite (x k))+P N*z N/2) := by ring
  rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at total
  change _≤C*A*(r+H)/2
  linarith only [total]

def finiteHermiteSixthMass (b : Rates) : ℝ :=
  transportAmplitude b*6^6*momentBudget b.exponent 6

/-- The needed sixth-degree weighted mass. Use the actual R28
Gaussian upper envelope and the already verified polynomial
mesh count; the cubic moment alone would not bound the product
derivative. -/
theorem finite_hermite_sixth_mass {N : ℕ} {H : ℝ} {z P : ℕ→ℝ}
    (b : Rates) (Hp : 0<H) (H1 : H≤1) (zero : z 0=0)
    (nodes : ∀ j≤N,0≤z j) (mesh : ∀ j<N,z (j+1)-z j∈Icc (H/8) (3*H))
    (pre : ∀ j≤N,0<P j ∧ P j≤transportAmplitude b*Real.exp (-b.exponent*(z j)^2)) :
    H*(∑ k∈range N,P k*(6+z (k+1))^6)≤finiteHermiteSixthMass b := by
  have ap : 0<b.exponent := div_pos b.decay_pos (mul_pos (by norm_num) b.upper_pos)
  have A0 : 0≤transportAmplitude b := (Real.exp_pos _).le
  have a := mesh_gaussian_sum ap Hp H1 zero nodes mesh 6
  have bd (k : ℕ) (hk : k∈range N) : P k*(6+z (k+1))^6≤
      (transportAmplitude b*6^6)*(Real.exp (-b.exponent*(z k)^2)*(1+z (k+1))^6) := by
    have z0 := nodes (k+1) (by have := mem_range.mp hk; omega)
    have e := pow_le_pow_left₀ (show 0≤6+z (k+1) by positivity)
      (show 6+z (k+1)≤6*(1+z (k+1)) by linarith only [z0]) 6
    have p := (pre k (mem_range.mp hk).le).2
    exact (mul_le_mul p e (by positivity) (by positivity)).trans_eq (by rw [mul_pow]; ring)
  have s := sum_le_sum bd
  rw [←mul_sum] at s
  have e := mul_le_mul_of_nonneg_left s Hp.le
  have f := mul_le_mul_of_nonneg_left a (show 0≤transportAmplitude b*6^6 by positivity)
  unfold finiteHermiteSixthMass
  nlinarith only [e,f]

/-- Exact derivative of the finite product, including the true moving
factor derivatives. This is stated within an arbitrary detuning set;
the product length is fixed in the local germ. -/
theorem finite_hermite_product_derivative {N : ℕ} {I : Set ℝ} {L : ℝ}
    {M : ℕ→ℝ→ℝ} {dm : ℕ→ℝ}
    (nonzero : ∀ k<N,M k L≠0)
    (der : ∀ k<N,HasDerivWithinAt (M k) (dm k) I L) :
    ∀ j≤N, HasDerivWithinAt (fun l=>∏ k∈range j,M k l)
      ((∏ k∈range j,M k L)*(∑ k∈range j,dm k/(M k L))) I L := by
  intro j hj
  induction j with
  | zero => simpa using (hasDerivWithinAt_const L I (1:ℝ))
  | succ j ih =>
    have dj := der j (by omega)
    have dh := (ih (by omega)).mul dj
    have eq : (fun l : ℝ=>∏ k∈range (j+1),M k l) =
        (fun l=>(∏ k∈range j,M k l)*M j l) := by funext l; exact prod_range_succ _ _
    rw [eq]
    convert dh using 1
    rw [prod_range_succ,sum_range_succ]
    field_simp [nonzero j (by omega)]

set_option maxHeartbeats 3500000 in
/-- Finite differentiation of the actual quadrature shape. The O(r)
estimate here is not a derivative of the value telescope. It uses the
full derivative of each finite factor and the true aligned source
velocity, with a sixth-degree summable majorant. -/
theorem finite_hermite_quadrature_derivative {N : ℕ} {I : Set ℝ} {L H r C D : ℝ}
    {z : ℕ→ℝ} {M X : ℕ→ℝ→ℝ} {dm dx : ℕ→ℝ}
    (b : Rates) (Hp : 0<H) (H1 : H≤1) (rp : 0<r) (C0 : 0≤C) (D0 : 0≤D)
    (zero : z 0=0) (nodes : ∀ j≤N,0≤z j) (mesh : ∀ j<N,z (j+1)-z j∈Icc (H/8) (3*H))
    (mpos : ∀ k<N, (1/2:ℝ)≤M k L)
    (pre : ∀ j≤N,0<∏ k∈range j,M k L ∧ ∏ k∈range j,M k L≤transportAmplitude b*Real.exp (-b.exponent*(z j)^2))
    (mder : ∀ k<N,HasDerivWithinAt (M k) (dm k) I L ∧ |dm k|≤C*H*r*(6+z (k+1))^3)
    (xder : ∀ k<N,HasDerivWithinAt (X k) (dx k) I L ∧ |dx k|≤D*r*(6+z (k+1)))
    (x0 : ∀ k<N,0≤X k L) (gap : ∀ k<N, |X k L-z (k+1)|≤5*H) :
    let P := fun j l=>∏ k∈range j,M k l
    let dP := fun j=>P j L*(∑ k∈range j,dm k/(M k L))
    let A := fun l=>H*(∑ k∈range N,P k l*FoldResidual.hermite (X k l))
    let Dsum := H*(∑ k∈range N,(dP k*FoldResidual.hermite (X k L)+P k L*(2*X k L*dx k)))
    (∀ j≤N,HasDerivWithinAt (P j) (dP j) I L ∧ |dP j|≤16*C*r*P j L*(6+z j)^4) ∧
    HasDerivWithinAt A Dsum I L ∧ |Dsum|≤(16*C+2*D)*finiteHermiteSixthMass b*r := by
  let P := fun j l=>∏ k∈range j,M k l
  let dP := fun j=>P j L*(∑ k∈range j,dm k/(M k L))
  let A := fun l=>H*(∑ k∈range N,P k l*FoldResidual.hermite (X k l))
  let Dsum := H*(∑ k∈range N,(dP k*FoldResidual.hermite (X k L)+P k L*(2*X k L*dx k)))
  have mp (k : ℕ) (hk : k<N) : 0<M k L := lt_of_lt_of_le (by norm_num) (mpos k hk)
  have dPd := finite_hermite_product_derivative (fun k hk=>(mp k hk).ne') (fun k hk=>(mder k hk).1)
  have count (j : ℕ) (hj : j≤N) : H*(j:ℝ)≤8*z j := by
    induction j with
    | zero => simp [zero]
    | succ j ih =>
      rw [Nat.cast_succ]
      linarith only [ih (by omega),(mesh j (by omega)).1]
  have dpbd (j : ℕ) (hj : j≤N) : |dP j|≤16*C*r*P j L*(6+z j)^4 := by
    have bound (k : ℕ) (hk : k∈range j) : |dm k/(M k L)|≤2*C*H*r*(6+z j)^3 := by
      have h := (mem_range.mp hk).trans_le hj
      have a := (mder k h).2
      rw [abs_div,abs_of_pos (mp k h)]
      apply (div_le_iff₀ (mp k h)).mpr
      have zn := mesh_mono Hp mesh (by have := mem_range.mp hk; omega) hj (i:=k+1)
      have z0 := nodes (k+1) (by omega)
      have f := pow_le_pow_left₀ (show 0≤6+z (k+1) by positivity)
        (show 6+z (k+1)≤6+z j by linarith only [zn]) 3
      have c := mul_le_mul_of_nonneg_left f (show 0≤C*H*r by positivity)
      have d := mul_le_mul_of_nonneg_right (mpos k h) (show 0≤2*C*H*r*(6+z j)^3 by
        have := nodes j hj; positivity)
      nlinarith only [a,c,d]
    have sb := (abs_sum_le_sum_abs ..).trans (sum_le_sum bound)
    rw [sum_const,card_range,nsmul_eq_mul] at sb
    have a := mul_le_mul_of_nonneg_right (count j hj) (show 0≤2*C*r*(6+z j)^3 by
      have := nodes j hj; positivity)
    unfold dP
    rw [abs_mul,abs_of_pos (pre j hj).1]
    have b := mul_le_mul_of_nonneg_left sb (pre j hj).1.le
    have c := mul_le_mul_of_nonneg_right a (pre j hj).1.le
    nlinarith only [b,c,show 0≤16*C*r*P j L*6*(6+z j)^3 by
      have := nodes j hj; have := (pre j hj).1.le; positivity]
  have dsum : HasDerivWithinAt A Dsum I L := by
    have term (k : ℕ) (hk : k∈range N) :
        HasDerivWithinAt (fun l=>P k l*FoldResidual.hermite (X k l))
          (dP k*FoldResidual.hermite (X k L)+P k L*(2*X k L*dx k)) I L := by
      have x := (xder k (mem_range.mp hk)).1
      have hd : HasDerivWithinAt (fun l=>FoldResidual.hermite (X k l)) (2*X k L*dx k) I L := by
        unfold FoldResidual.hermite
        convert (x.pow 2).sub_const (1/4) using 1
        simp
      exact (dPd k (mem_range.mp hk).le).mul hd
    exact (HasDerivWithinAt.fun_sum (u:=range N) term).const_mul H
  have cell (k : ℕ) (hk : k∈range N) :
      |dP k*FoldResidual.hermite (X k L)+P k L*(2*X k L*dx k)|≤
        (16*C+2*D)*r*P k L*(6+z (k+1))^6 := by
    have h := mem_range.mp hk
    let t := 6+z (k+1)
    have t1 : 1≤t := by unfold t; linarith only [nodes (k+1) (by omega)]
    have t0 := zero_le_one.trans t1
    have pp : 0≤P k L := (pre k h.le).1.le
    have mono : z k≤z (k+1) := mesh_mono Hp mesh (by omega) (by omega)
    have hh := hermite_abs_weight H1 (x0 k h) (nodes _ (by omega)) (gap k h)
    have d : |dP k|≤16*C*r*P k L*t^4 := by
      apply (dpbd k h.le).trans
      have e := pow_le_pow_left₀ (show 0≤6+z k by have := nodes k h.le; positivity)
        (show 6+z k≤t by unfold t; linarith only [mono]) 4
      exact mul_le_mul_of_nonneg_left e (by positivity)
    have a : |dP k*FoldResidual.hermite (X k L)|≤16*C*r*P k L*t^6 := by
      rw [abs_mul]
      exact (mul_le_mul d hh (abs_nonneg _) (by positivity)).trans_eq (by unfold t; ring)
    have xb : X k L≤t := by unfold t; linarith only [(abs_le.mp (gap k h)).2,H1]
    have b : |P k L*(2*X k L*dx k)|≤2*D*r*P k L*t^2 := by
      rw [abs_mul,abs_of_nonneg pp,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) (x0 k h))]
      have d := mul_le_mul (mul_le_mul_of_nonneg_left xb (by norm_num : 0≤(2:ℝ)))
        (xder k h).2 (abs_nonneg _) (by positivity)
      exact (mul_le_mul_of_nonneg_left d pp).trans_eq (by unfold t; ring)
    have c := pow_le_pow_right₀ t1 (by decide : 2≤6)
    have c' := mul_le_mul_of_nonneg_left c (show 0≤2*D*r*P k L by positivity)
    exact ((abs_add_le ..).trans (add_le_add a (b.trans c'))).trans_eq (by unfold t; ring)
  have mass : H*(∑ k∈range N,P k L*(6+z (k+1))^6)≤finiteHermiteSixthMass b := finite_hermite_sixth_mass b Hp H1 zero nodes mesh pre
  have bd : |Dsum|≤(16*C+2*D)*finiteHermiteSixthMass b*r := by
    unfold Dsum
    rw [abs_mul,abs_of_pos Hp]
    have s := (abs_sum_le_sum_abs ..).trans (sum_le_sum cell)
    have e (k : ℕ) : (16*C+2*D)*r*P k L*(6+z (k+1))^6=
        ((16*C+2*D)*r)*(P k L*(6+z (k+1))^6) := by ring
    simp_rw [e,←mul_sum] at s
    have a := mul_le_mul_of_nonneg_left s Hp.le
    have b := mul_le_mul_of_nonneg_left mass (show 0≤(16*C+2*D)*r by positivity)
    nlinarith only [a,b]
  exact ⟨fun j hj=>⟨dPd j hj,dpbd j hj⟩,dsum,bd⟩

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
