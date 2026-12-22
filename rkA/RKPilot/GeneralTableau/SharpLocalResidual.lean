module
public import RKPilot.GeneralTableau.SharpLocalFlowBounds

/-! The last signed scalar calculation: combine the original
stage, chord, endpoint cross and normal-column terms before taking
absolute values. The denominator error is of the required order
only *after* the common cubic translation has canceled. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
open Set Physical FlowLimit CoupledTransport.SelectedWing
noncomputable section

theorem signed_cell_leading_cancel {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n)
    (w : Wing) (r H t : ℝ) :
    -outward w*r*(J.1 0+J.1 1)*H^3/16-
      H^3*(outward w*r*slowTrapFirst J T-H*outward w*FoldResidual.gamma T/4)+
      2*t*(H^3*(outward w*r*fastTrapFirst J T t-H*outward w*FoldResidual.gamma T*t/2))-
      H/4*(H*(outward w*r*firstFastSlope J/2))*H-
      outward w*r*heightShift T*H^3*normalFoldPolynomial J t+
      outward w*H^3*(r*Fold.q10 J.1 (Cubic.alpha T) (Cubic.beta T) t+
        H*FoldResidual.gamma T*FoldResidual.hermite t)=0 := by
  have e := aligned_cubic_coefficient J T t
  have q := aligned_quartic_coefficient T t
  simp only [trapQuartic,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at q
  linear_combination outward w*r*H^3*e+outward w*H^4*q

/-- Move the already verified normal-column correction from its
actual endpoint average to the actual target. The additional
error contains H and hence is paid by the independent upper face
H≤r, not by a radius-dependent lower bound on h. -/
theorem normal_numerator_at_target {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n) (w : Wing)
    {r H t s p₀ p₁ v₀ v₁ W : ℝ}
    (Hp : 0<H) (Hr : H≤r) (_W0 : 0≤W) (t0 : 0≤t) (ts : t≤s) (mesh : s-t≤3*H)
    (est : |heightShift T*H^3*((p₀+p₁)/2-(v₀+v₁)/2)+
        heightShift T*H^3*outward w*r*(normalFoldPolynomial J t+normalFoldPolynomial J s)/2|≤W*H^3*r^2) :
    |heightShift T*H^3*((p₀+p₁)/2-(v₀+v₁)/2)+
        outward w*r*heightShift T*H^3*normalFoldPolynomial J t|≤
      (W+6*|heightShift T| *|J.1 1| *s)*H^3*r^2 := by
  have rp := Hp.trans_le Hr
  have s0 := t0.trans ts
  have e : |normalFoldPolynomial J t-normalFoldPolynomial J s|≤12*|J.1 1| *s*H := by
    rw [show normalFoldPolynomial J t-normalFoldPolynomial J s=2*J.1 1*(s-t)*(s+t) by
      unfold normalFoldPolynomial; ring,abs_mul,abs_mul,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr ts),abs_of_nonneg (add_nonneg (t0.trans ts) t0),show |(2:ℝ)|=2 by norm_num]
    have z := mul_le_mul mesh (show s+t≤2*s by linarith only [ts]) (by positivity) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left z (show 0≤2*|J.1 1| by positivity)]
  have id : heightShift T*H^3*((p₀+p₁)/2-(v₀+v₁)/2)+outward w*r*heightShift T*H^3*normalFoldPolynomial J t =
      (heightShift T*H^3*((p₀+p₁)/2-(v₀+v₁)/2)+
        heightShift T*H^3*outward w*r*(normalFoldPolynomial J t+normalFoldPolynomial J s)/2)+
        heightShift T*H^3*outward w*r*(normalFoldPolynomial J t-normalFoldPolynomial J s)/2 := by ring
  rw [id]
  refine (abs_add_le ..).trans ?_
  rw [abs_div,abs_mul,abs_mul,abs_mul,abs_mul,outward_abs,mul_one,abs_of_pos (pow_pos Hp 3),
    abs_of_pos rp,show |(2:ℝ)|=2 by norm_num]
  have b := mul_le_mul_of_nonneg_left e (show 0≤|heightShift T| *H^3*r by positivity)
  have c := mul_le_mul_of_nonneg_right Hr (show 0≤6*|heightShift T| *|J.1 1| *s*H^3*r by positivity)
  nlinarith only [est,b,c]

set_option maxHeartbeats 2000000 in
/-- All terms of the translated actual aligned defect. The hypotheses
here are the separately proved stage, flow and normal-column
estimates, not an assumed bound on the signed residual. W is a
common polynomial budget, including their first-order coefficients. -/
theorem signed_cell_from_coefficients {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n)
    (w : Wing) {r H t W p₀ p₁ v₀ v₁ A₀ A₁ E_f R_x R_y eta : ℝ}
    (Hp : 0<H) (Hr : H≤r) (r1 : r≤1) (W1 : 1≤W)
    (den : |H*v₀/2|≤1/2) (vb : |v₀|≤W)
    (identity : (1+H*v₀/2)*eta =
      E_f-R_y+(p₀+p₁)/2*R_x-H/4*(A₁-A₀)*(p₁-p₀)+heightShift T*H^3*((p₀+p₁)/2-(v₀+v₁)/2)+
        (1+H*v₀/2)*(outward w*H^3*(r*Fold.q10 J.1 (Cubic.alpha T) (Cubic.beta T) t+
          H*FoldResidual.gamma T*FoldResidual.hermite t)))
    (chord : |E_f+outward w*r*(J.1 0+J.1 1)*H^3/16|≤W*H^3*r^2)
    (x : |R_x-H^3*(outward w*r*fastTrapFirst J T t-H*outward w*FoldResidual.gamma T*t/2)|≤W*H^3*r^2)
    (y : |R_y-H^3*(outward w*r*slowTrapFirst J T-H*outward w*FoldResidual.gamma T/4)|≤W*H^3*r^2)
    (a : |A₁-A₀-H*(outward w*r*firstFastSlope J/2)|≤W*H*r^2)
    (p : |p₁-p₀-H|≤W*H*r)
    (pb : |(p₀+p₁)/2|≤W) (pj : |(p₀+p₁)/2-2*t|≤W*r)
    (column : |heightShift T*H^3*((p₀+p₁)/2-(v₀+v₁)/2)+
      outward w*r*heightShift T*H^3*normalFoldPolynomial J t|≤W*H^3*r^2)
    (xlead : |fastTrapFirst J T t|+|FoldResidual.gamma T*t/2|≤W)
    (alead : |firstFastSlope J/2|≤W)
    (lead : |Fold.q10 J.1 (Cubic.alpha T) (Cubic.beta T) t|+
      |FoldResidual.gamma T*FoldResidual.hermite t|≤W) :
    |eta|≤10*(W+W^2)*H^3*r^2 := by
  let X := H^3*(outward w*r*fastTrapFirst J T t-H*outward w*FoldResidual.gamma T*t/2)
  let Y := H^3*(outward w*r*slowTrapFirst J T-H*outward w*FoldResidual.gamma T/4)
  let A := H*(outward w*r*firstFastSlope J/2)
  let P := (p₀+p₁)/2
  let L := outward w*H^3*(r*Fold.q10 J.1 (Cubic.alpha T) (Cubic.beta T) t+
          H*FoldResidual.gamma T*FoldResidual.hermite t)
  let D := 1+H*v₀/2
  let C := heightShift T*H^3*((p₀+p₁)/2-(v₀+v₁)/2)
  have rp := Hp.trans_le Hr
  have W0 := zero_le_one.trans W1
  have Dlo : (1/2:ℝ)≤D := by unfold D; linarith only [(abs_le.mp den).1]
  have Dp : 0<D := by linarith only [Dlo]
  have xB : |X|≤W*H^3*r := by
    unfold X
    rw [abs_mul,abs_of_pos (pow_pos Hp 3)]
    refine (mul_le_mul_of_nonneg_left (abs_sub ..) (pow_nonneg Hp.le 3)).trans ?_
    have id : H*outward w*FoldResidual.gamma T*t/2=H*outward w*(FoldResidual.gamma T*t/2) := by ring
    rw [abs_mul,abs_mul,outward_abs,one_mul,abs_of_pos rp,id,abs_mul,abs_mul,outward_abs,abs_of_pos Hp,mul_one]
    have e := mul_le_mul_of_nonneg_right Hr (abs_nonneg (FoldResidual.gamma T*t/2))
    have k := mul_le_mul_of_nonneg_right xlead (show 0≤H^3*r by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left e (pow_nonneg Hp.le 3),k]
  have aB : |A|≤W*H*r := by
    unfold A
    rw [show outward w*r*firstFastSlope J/2=outward w*r*(firstFastSlope J/2) by ring,
      abs_mul,abs_mul,abs_mul,outward_abs,one_mul,abs_of_pos Hp,abs_of_pos rp]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left alead rp.le) Hp.le).trans_eq (by ring)
  have lB : |L|≤W*H^3*r := by
    unfold L
    rw [abs_mul,abs_mul,outward_abs,one_mul,abs_of_pos (pow_pos Hp 3)]
    refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (pow_nonneg Hp.le 3)).trans ?_
    rw [abs_mul,abs_of_pos rp,show H*FoldResidual.gamma T*FoldResidual.hermite t=
      H*(FoldResidual.gamma T*FoldResidual.hermite t) by ring,abs_mul,abs_of_pos Hp]
    have e := mul_le_mul_of_nonneg_right Hr (abs_nonneg (FoldResidual.gamma T*FoldResidual.hermite t))
    have k := mul_le_mul_of_nonneg_right lead (show 0≤H^3*r by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left e (pow_nonneg Hp.le 3),k]
  have pB : |p₁-p₀|≤(1+W)*H := by
    have e := abs_add_le (p₁-p₀-H) H
    rw [show p₁-p₀-H+H=p₁-p₀ by ring,abs_of_pos Hp] at e
    nlinarith only [e,p,mul_le_of_le_one_right (show 0≤W*H by positivity) r1]
  have cross : |-H/4*(A₁-A₀)*(p₁-p₀)+H/4*A*H|≤
      (W*(1+W)+W^2)/4*H^3*r^2 := by
    have id : -H/4*(A₁-A₀)*(p₁-p₀)+H/4*A*H =
        -(H/4)*((A₁-A₀-A)*(p₁-p₀)+A*(p₁-p₀-H)) := by ring
    rw [id,abs_mul,abs_neg,abs_of_pos (by positivity : 0<H/4)]
    have e := abs_add_le ((A₁-A₀-A)*(p₁-p₀)) (A*(p₁-p₀-H))
    rw [abs_mul,abs_mul] at e
    have b := mul_le_mul a pB (abs_nonneg _) (by positivity)
    have c := mul_le_mul aB p (abs_nonneg _) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left (by linarith only [e,b,c] :
      |(A₁-A₀-A)*(p₁-p₀)+A*(p₁-p₀-H)|≤W*H*r^2*((1+W)*H)+W*H*r*(W*H*r)) (show 0≤H/4 by positivity)]
  have crossP : |P*(R_x-X)+(P-2*t)*X|≤2*W^2*H^3*r^2 := by
    have e := abs_add_le (P*(R_x-X)) ((P-2*t)*X)
    rw [abs_mul,abs_mul] at e
    nlinarith only [e,mul_le_mul pb x (abs_nonneg _) W0,mul_le_mul pj xB (abs_nonneg _) (by positivity)]
  have dl : |(D-1)*L|≤W^2/2*H^3*r^2 := by
    unfold D
    rw [add_sub_cancel_left,abs_mul,abs_div,abs_mul,abs_of_pos Hp,show |(2:ℝ)|=2 by norm_num]
    have b := mul_le_mul_of_nonneg_left vb Hp.le
    have a := mul_le_mul (div_le_div_of_nonneg_right b (show (0:ℝ)≤2 by norm_num)) lB (abs_nonneg _) (by positivity)
    have c := mul_le_mul_of_nonneg_right Hr (show 0≤W^2/2*H^3*r by positivity)
    nlinarith only [a,c]
  have cancellation := signed_cell_leading_cancel J T w r H t
  have e : D*eta=(E_f+outward w*r*(J.1 0+J.1 1)*H^3/16)-(R_y-Y)+
      (P*(R_x-X)+(P-2*t)*X)+(-H/4*(A₁-A₀)*(p₁-p₀)+H/4*A*H)+
      (C+outward w*r*heightShift T*H^3*normalFoldPolynomial J t)+(D-1)*L := by
    unfold D C P X Y A L
    linear_combination identity+cancellation
  have b : |D*eta|≤(5*(W+W^2))*H^3*r^2 := by
    rw [e]
    have a := abs_add_le
      ((E_f+outward w*r*(J.1 0+J.1 1)*H^3/16)-(R_y-Y)+
      (P*(R_x-X)+(P-2*t)*X)+(-H/4*(A₁-A₀)*(p₁-p₀)+H/4*A*H)+
      (C+outward w*r*heightShift T*H^3*normalFoldPolynomial J t)) ((D-1)*L)
    have b := abs_add_le
      ((E_f+outward w*r*(J.1 0+J.1 1)*H^3/16)-(R_y-Y)+
      (P*(R_x-X)+(P-2*t)*X)+(-H/4*(A₁-A₀)*(p₁-p₀)+H/4*A*H))
      (C+outward w*r*heightShift T*H^3*normalFoldPolynomial J t)
    have c := abs_add_le
      ((E_f+outward w*r*(J.1 0+J.1 1)*H^3/16)-(R_y-Y)+
      (P*(R_x-X)+(P-2*t)*X)) (-H/4*(A₁-A₀)*(p₁-p₀)+H/4*A*H)
    have d := abs_add_le ((E_f+outward w*r*(J.1 0+J.1 1)*H^3/16)-(R_y-Y))
      (P*(R_x-X)+(P-2*t)*X)
    have f := abs_sub (E_f+outward w*r*(J.1 0+J.1 1)*H^3/16) (R_y-Y)
    change |R_y-Y|≤_ at y
    change |C+outward w*r*heightShift T*H^3*normalFoldPolynomial J t|≤_ at column
    nlinarith only [a,b,c,d,f,chord,y,crossP,cross,column,dl,
      show 0≤W*H^3*r^2 by positivity,show 0≤W^2*H^3*r^2 by positivity]
  rw [abs_mul,abs_of_pos Dp] at b
  have t := mul_le_mul_of_nonneg_right Dlo (abs_nonneg eta)
  linarith only [b,t]

end
end RKPilot.SmallStep.CompactFold.NumericRoot.Sharp
