module
public import RKPilot.FoldResidualStages
import all RKPilot.FoldResidualStages

/-! R29. General absolute row and weight budgets in the signed-step
Hermite expansion. The mode, shift, and exact implicit stage identity
are the frozen S3.2 ones. The new estimate includes the *unshifted*
actual flow excess and detuning, rather than setting them to zero. -/
@[expose] public section
namespace RKPilot.SmallStep.FoldResidual
open Set A06
open scoped BigOperators
noncomputable section

variable {n : ℕ} {T : Table n}

private theorem uniform_higher_bound {B a v : ℝ} (B0 : 0≤B)
    (rows : RowBound T.1 B) (hc : ‖T.2.2‖≤B)
    (ha : a=1/2-v) (ha' : |a|≤1) {D : Vec n} (hD : ‖D‖≤3) :
    ‖higher T a v D‖≤3*B^2*|v|+6*B^2*‖D‖ := by
  let A := row T.1
  have rowN (u : Vec n) : ‖A u‖≤B*‖u‖ := row_norm B0 rows u
  have square : |a^2-1/4|≤2*|v| := by
    rw [show a^2-1/4= -v*(a+1/2) by rw [ha]; ring,abs_mul,abs_neg]
    have e : |a+1/2|≤2 := (abs_add_le ..).trans (by norm_num; linarith only [ha'])
    exact (mul_le_mul_of_nonneg_left e (abs_nonneg _)).trans_eq (by ring)
  have p₁ : ‖(a^2-1/4) • (T.2.2*T.2.2)‖≤2*B^2*|v| := calc
    _=|a^2-1/4| *‖T.2.2*T.2.2‖ := norm_smul .. 
    _≤(2*|v|)*(B*B) := mul_le_mul square ((norm_mul_le ..).trans
      (mul_le_mul hc hc (norm_nonneg _) B0)) (norm_nonneg _) (by positivity)
    _=_ := by ring
  have p₂ : ‖v • A T.2.2‖≤B^2*|v| := calc
    _=|v| *‖A T.2.2‖ := norm_smul ..
    _≤|v| *(B*B) := mul_le_mul_of_nonneg_left ((rowN _).trans (mul_le_mul_of_nonneg_left hc B0)) (abs_nonneg _)
    _=_ := by ring
  have p₃ : ‖(2*a) • (T.2.2*A D)‖≤2*B^2*‖D‖ := calc
    _=|2*a| *‖T.2.2*A D‖ := norm_smul ..
    _≤2*(B*(B*‖D‖)) := mul_le_mul
      (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith only [ha'])
      ((norm_mul_le ..).trans (mul_le_mul hc (rowN D) (norm_nonneg _) B0)) (norm_nonneg _) (by norm_num)
    _=_ := by ring
  have p₄ : ‖A D*A D‖≤3*B^2*‖D‖ := calc
    _≤‖A D‖*‖A D‖ := norm_mul_le ..
    _≤(B*3)*(B*‖D‖) := mul_le_mul ((rowN D).trans (mul_le_mul_of_nonneg_left hD B0)) (rowN D)
      (norm_nonneg _) (by positivity)
    _=_ := by ring
  have p₅ : ‖A (A D)‖≤B^2*‖D‖ := (rowN _).trans ((mul_le_mul_of_nonneg_left (rowN D) B0).trans_eq (by ring))
  unfold higher
  exact ((norm_sub_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add ((norm_add_le ..).trans (add_le_add
      ((norm_add_le ..).trans (add_le_add p₁ p₂)) p₃)) p₄)) p₅)).trans_eq (by ring)

set_option maxHeartbeats 2000000 in
/-- Both signed output rates for arbitrary uniformly bounded tableaux,
including negative weights and complementary rows. The quantified
defect is obtained by the exact stage mode equation and an absorption
in the stage norm, not by perturbing an O statement. -/
theorem uniform_shifted_output_rates (o : orderTwo T) {B : ℝ} (B1 : 1≤B)
    (rows : RowBound T.1 B) (weights : ∑ i, |T.2.1 i|≤B)
    {l t x v η R : ℝ} (hl : |l|≤1) (hv : |v|≤1/4)
    (hW : |v+shift T*t^2|<1/4) (hη : |v|+|l|≤η)
    (hR : 1+|2*x|≤R) (small : |t| *B^2*R≤1/32) :
    let a := 1/2-v
    let m := 2*x
    let d := l-m*v
    let E := η+t^2
    let U := mean T (row T.1 (mode T))
    let O := out T 0 l (t,x,v+shift T*t^2)
    ∃ y p : ℝ, O.1=x+t*(a+y) ∧
      O.2=A05.graph 0 (v+shift T*t^2) x+t*x-t*l+t^2*(a/2+p) ∧
      |y|≤3*B ∧ |y|≤60*B^6*|t| *R*E ∧ |p-t^2*U|≤60*B^7*|t| *R*E ∧
      |y-t*d/2-t^3*m*U|≤111*B^7*t^2*R^2*E := by
  intro a m d E U O
  let W := v+shift T*t^2
  let S := selected T.1 0 l (t,x,W)
  let D : Vec n := fun i=>v-excess W S i
  let A := row T.1
  let G := higher T a v D
  have B0 := zero_le_one.trans B1
  have R1 : 1≤R := by linarith only [hR,abs_nonneg (2*x)]
  have R0 := zero_le_one.trans R1
  have mR : |m|≤R := by dsimp [m]; linarith only [hR]
  have B2 : B≤B^2 := by nlinarith only [mul_le_mul_of_nonneg_right B1 B0]
  have time : |t| *B^2≤1/32 := (by
    have a := mul_le_mul_of_nonneg_left R1 (show 0≤|t| *B^2 by positivity)
    linarith only [a,small])
  have rowtime : |t| *B≤1/32 := (mul_le_mul_of_nonneg_left B2 (abs_nonneg t)).trans time
  have rowRtime : |t| *R*B≤1/32 := by
    have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left B2 (abs_nonneg t)) R0
    linarith only [e,small]
  have ht : |t|≤1 := by
    have e := mul_le_mul_of_nonneg_left B1 (abs_nonneg t)
    linarith only [e,rowtime]
  have sqrow : t^2*B^2≤(1/32:ℝ)^2 := by
    have e := pow_le_pow_left₀ (show 0≤|t| *B by positivity) rowtime 2
    rwa [mul_pow,sq_abs] at e
  have ts : t^2≤|t| := by nlinarith only [mul_le_mul_of_nonneg_right ht (abs_nonneg t),sq_abs t]
  have dom : (t,x,W)∈domain B 0 := ⟨by
    change |t| *B*(1+|2*x+0|)<1/16
    rw [add_zero]
    have e := mul_le_mul_of_nonneg_left hR (show 0≤|t| *B by positivity)
    linarith only [e,rowRtime],hW⟩
  obtain ⟨inside,fixed,_⟩ := selected_spec B0 rows hl dom
  have hs : ‖S‖≤1 := by linarith only [inside,dom.1]
  have rough : ‖D‖≤3 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i=>by
    change |v-excess W S i|≤3
    exact (abs_sub ..).trans (by linarith only [hv,excess_bound hW.le hs i])
  obtain ⟨hc,_,hu⟩ := tableau_bounds o B1 rows weights
  have fx : update T.1 0 l (t,x,v+shift T*t^2) S=S := fixed
  obtain ⟨first,eq⟩ := stage_equation o fx
  simp only [add_zero] at eq
  change D=(t*d) • T.2.2+t^2 • mode T+(t*m) • A D+t^2 • G at eq
  have rowN (u : Vec n) : ‖A u‖≤B*‖u‖ := row_norm B0 rows u
  have η0 : 0≤η := by linarith only [hη,abs_nonneg v,abs_nonneg l]
  have ηE : η≤E := by dsimp [E]; linarith only [sq_nonneg t]
  have E0 := η0.trans ηE
  have a1 : |a|≤1 := (abs_sub ..).trans (by norm_num; linarith only [hv])
  have hd : |d|≤R*η := by
    dsimp [d]
    refine (abs_sub ..).trans ?_
    rw [abs_mul]
    nlinarith only [mul_le_mul_of_nonneg_left hη R0,mul_le_mul_of_nonneg_right R1 (abs_nonneg l),
      mul_le_mul_of_nonneg_right mR (abs_nonneg v)]
  have hG := uniform_higher_bound B0 rows hc (D:=D) rfl a1 rough
  change ‖G‖≤3*B^2*|v|+6*B^2*‖D‖ at hG
  have qN (u : Vec n) : ‖t^2 • u‖=t^2*‖u‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t)]
  have tdN : ‖(t*d) • T.2.2‖≤(|t| *R*B)*η := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hd (abs_nonneg t)) hc (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have tmN (u : Vec n) : ‖(t*m) • A u‖≤(|t| *R*B)*‖u‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left mR (abs_nonneg t)) (rowN u) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have liftB (j k : ℕ) (hjk : j≤k) : B^j≤B^k := pow_le_pow_right₀ B1 hjk
  let damp := |t| *R*B+6*t^2*B^2
  have damp' : damp≤1/2 := by dsimp [damp]; nlinarith only [sqrow,rowRtime]
  have total : ‖D‖≤(|t| *R*B)*η+2*B^3*t^2+(|t| *R*B)*‖D‖+t^2*‖G‖ := calc
    _=‖(t*d) • T.2.2+t^2 • mode T+(t*m) • A D+t^2 • G‖ := congrArg norm eq
    _≤_ := (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
      (add_le_add ((norm_add_le ..).trans (add_le_add tdN
        (by rw [qN]; nlinarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg t)]))) (tmN D))) (le_of_eq (qN G)))
  have firstN : ‖D‖≤8*B^3*E := by
    have a := mul_le_mul_of_nonneg_right rowRtime η0
    have b := mul_le_mul_of_nonneg_right sqrow η0
    have c := mul_le_mul_of_nonneg_left hG (sq_nonneg t)
    have dv := mul_le_mul_of_nonneg_right damp' (norm_nonneg D)
    have w := mul_le_mul_of_nonneg_left (show |v|≤η by linarith only [hη,abs_nonneg l]) (show 0≤3*t^2*B^2 by positivity)
    have B3 := liftB 0 3 (by decide)
    have b' := mul_le_mul_of_nonneg_right B3 η0
    dsimp [damp,E] at dv ⊢
    norm_num at b'
    nlinarith only [total,a,b,c,dv,w,b',η0,show 0≤B^3*t^2 by positivity,norm_nonneg D]
  have higherE : ‖G‖≤51*B^5*E := by
    have a := mul_le_mul_of_nonneg_left (show |v|≤E by linarith only [hη,abs_nonneg l,ηE])
      (show 0≤3*B^2 by positivity)
    have b := mul_le_mul_of_nonneg_left (liftB 2 5 (by decide)) (show 0≤3*E by positivity)
    have c := mul_le_mul_of_nonneg_left firstN (show 0≤6*B^2 by positivity)
    nlinarith only [hG,a,b,c]
  have apart : ‖D-t^2 • mode T‖≤60*B^5*|t| *R*E := by
    have id : D-t^2 • mode T=(t*d) • T.2.2+(t*m) • A D+t^2 • G := by
      conv_lhs => lhs; rw [eq]
      abel
    rw [id]
    have e₁ := mul_le_mul (liftB 1 5 (by decide)) ηE η0 (by positivity : 0≤B^5)
    have e₁' : ‖(t*d) • T.2.2‖≤B^5*|t| *R*E := tdN.trans (by
      have q := mul_le_mul_of_nonneg_left e₁ (show 0≤|t| *R by positivity)
      simp only [pow_one] at q
      linarith only [q])
    have e₂ : ‖(t*m) • A D‖≤8*B^5*|t| *R*E := by
      have e := (tmN D).trans (mul_le_mul_of_nonneg_left firstN (show 0≤|t| *R*B by positivity))
      have c := mul_le_mul_of_nonneg_right (liftB 4 5 (by decide)) (show 0≤8*|t| *R*E by positivity)
      nlinarith only [e,c]
    have e₃ : ‖t^2 • G‖≤51*B^5*|t| *R*E := by
      rw [qN]
      have e := mul_le_mul_of_nonneg_left higherE (sq_nonneg t)
      have e' := mul_le_mul_of_nonneg_right (ts.trans (by simpa using mul_le_mul_of_nonneg_left R1 (abs_nonneg t)))
        (show 0≤51*B^5*E by positivity)
      nlinarith only [e,e']
    exact ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add e₁' e₂)) e₃)).trans_eq (by ring)
  have third : ‖D-(t*d) • T.2.2-t^2 • mode T-(t^3*m) • A (mode T)‖≤111*B^6*t^2*R^2*E := by
    have id : D-(t*d) • T.2.2-t^2 • mode T-(t^3*m) • A (mode T)=
        (t*m) • A (D-t^2 • mode T)+t^2 • G := by
      conv_lhs => lhs; lhs; lhs; rw [eq]
      rw [map_sub,map_smul,smul_sub,smul_smul,show t*m*t^2=t^3*m by ring]
      abel
    rw [id]
    have e₁ := (tmN _).trans (mul_le_mul_of_nonneg_left apart (show 0≤|t| *R*B by positivity))
    have e₂ := mul_le_mul_of_nonneg_left higherE (sq_nonneg t)
    have R2 : 1≤R^2 := one_le_pow₀ R1
    have c := mul_le_mul (liftB 5 6 (by decide)) R2 zero_le_one (show 0≤B^6 by positivity)
    have c' := mul_le_mul_of_nonneg_right c (show 0≤51*t^2*E by positivity)
    have e := norm_add_le ((t*m) • A (D-t^2 • mode T)) (t^2 • G)
    rw [qN] at e
    rw [← sq_abs t] at e e₁ e₂ c' ⊢
    nlinarith only [e,e₁,e₂,c',sq_abs t]
  let y := mean T D
  let p := mean T (A D)
  obtain ⟨Xout,Yout⟩ := output_equations o first
  simp only [add_zero,zero_div] at Yout
  refine ⟨y,p,Xout,Yout.trans (by ring),?_,?_,?_,?_⟩
  · exact ((mean_norm weights D).trans (mul_le_mul_of_nonneg_left rough B0)).trans_eq (by ring)
  · have b := (mean_norm weights _).trans (mul_le_mul_of_nonneg_left apart B0)
    simp only [map_sub,map_smul,mean_mode o,smul_eq_mul,mul_zero,sub_zero] at b
    exact b.trans_eq (by ring)
  · have b := (mean_norm weights _).trans (mul_le_mul_of_nonneg_left ((rowN _).trans
        (mul_le_mul_of_nonneg_left apart B0)) B0)
    simp only [map_sub,map_smul,smul_eq_mul] at b
    exact b.trans_eq (by ring)
  · have b := (mean_norm weights _).trans (mul_le_mul_of_nonneg_left third B0)
    simp only [map_sub,map_smul,mean_nodes o,mean_mode o,smul_eq_mul,mul_zero,sub_zero] at b
    convert b using 1
    · congr 1; dsimp only [y,U]; ring
    · ring

/-- The actual Hermite coefficient is controlled by the same absolute
row and weight budget, for arbitrary numbers of stages. -/
theorem uniform_hermite_coefficient (o : orderTwo T) {B : ℝ} (B1 : 1≤B)
    (rows : RowBound T.1 B) (weights : ∑ i, |T.2.1 i|≤B) :
    |mean T (row T.1 (mode T))|≤2*B^5 := by
  have B0 := zero_le_one.trans B1
  have c := (tableau_bounds o B1 rows weights).2.2
  calc
    _≤B*‖row T.1 (mode T)‖ := mean_norm weights _
    _≤B*(B*‖mode T‖) := mul_le_mul_of_nonneg_left (row_norm B0 rows _) B0
    _≤B*(B*(2*B^3)) := by gcongr
    _=_ := by ring

end
end RKPilot.SmallStep.FoldResidual
