module
public import RKPilot.GeneralTableau.IndependentWingRoots

/-! Slopes on the full closed root window, including its endpoints. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp OverlapOrbit BridgeDetuning
open CoupledTransport.SelectedWing ActualGluedWingReadback IndependentWings
open scoped ContDiff Topology
noncomputable section

private theorem window_mvt {f g : ℝ → ℝ} {z b t A B D q : ℝ}
    (tp : 0 < t) (wide : t ≤ b) (B0 : 0 ≤ B) (D0 : 0 ≤ D)
    (fg : ∀ x, |x-z| ≤ b → HasDerivAt f (deriv f x) x ∧ HasDerivAt g (deriv g x) x)
    (lip : ∀ x, |x-z| ≤ b → ∀ y, |y-z| ≤ b →
      |deriv f y-deriv f x| ≤ B*|y-x| ∧ |deriv g y-deriv g x| ≤ D*|y-x|)
    (val : ∀ x, |x-z| ≤ b → |f x-g x+q| ≤ A*t^2) :
    ∀ x, |x-z| ≤ b → |deriv f x-deriv g x| ≤ (2*A+B+D)*t := by
  have mem (x : ℝ) : x ∈ Icc (z-b) (z+b) ↔ |x-z| ≤ b := by
    rw [mem_Icc,abs_le]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  have h := derivative_from_value (f := fun x => f x-g x+q)
    (D := fun x => deriv f x-deriv g x) (a := z-b) (b := z+b)
    (A := A*t^2) tp (by linarith only [wide]) (add_nonneg B0 D0)
    (fun x hx => by
      obtain ⟨u,v⟩ := fg x ((mem x).mp hx)
      exact ((u.fun_sub v).add_const q).hasDerivWithinAt)
    (fun x hx => val x ((mem x).mp hx))
    (fun x hx y hy => by
      obtain ⟨u,v⟩ := lip x ((mem x).mp hx) y ((mem y).mp hy)
      rw [show deriv f y-deriv g y-(deriv f x-deriv g x) =
        (deriv f y-deriv f x)-(deriv g y-deriv g x) by ring,add_mul]
      exact (abs_sub ..).trans (add_le_add u v))
  intro x hx
  exact (h x ((mem x).mpr hx)).trans_eq (by field_simp [tp.ne']; ring)

private theorem admitted_window_jets {U : Uniform} {φ : ℝ → ℝ} {s : Selection} {r z b : ℝ}
    (valid : U.valid) (rp : 0 < r) (ad : admittedGraphs U φ r s 4 U.graphBound)
    (win : ∀ L, |L-z| ≤ b → L ∈ Ioo U.Llo U.Lhi) :
    let f := detuningSplit s r
    (∀ x, |x-z| ≤ b → HasDerivAt f (deriv f x) x) ∧
    ∀ x, |x-z| ≤ b → ∀ y, |y-z| ≤ b → |deriv f y-deriv f x| ≤ 2*U.graphBound*|y-x| := by
  have jets := admitted_split_jets ad valid rp valid.2.2.1.le
  have nb (x : ℝ) (hx : |x-z| ≤ b) := Icc_mem_nhds (win x hx).1 (win x hx).2
  have der (x : ℝ) (hx : |x-z| ≤ b) :=
    (jets.1 x (Ioo_subset_Icc_self (win x hx))).hasDerivAt (nb x hx)
  refine ⟨fun x hx => (der x hx).differentiableAt.hasDerivAt,?_⟩
  intro x hx y hy
  rw [(der y hy).deriv,(der x hx).deriv]
  exact jets.2 y (Ioo_subset_Icc_self (win y hy)) x (Ioo_subset_Icc_self (win x hx))

/-- The actual derivative in detuning at the physical root has two more
powers of the radius than the physical derivative. -/
theorem simple_detuning_slope {ρ : Radii} {J : Data ρ} {f : Selection} {r W c l : ℝ}
    (rp : 0 < r) (cp : 0 < c) (rooted : simple J f r W c l) :
    let n := deriv (detuningSplit f r) (l/r^2)
    n = deriv (split f r) l*r^2 ∧ c*r^3 ≤ n := by
  have nz := ((mul_pos cp rp).trans_le rooted.2.1).ne'
  have d := (differentiableAt_of_deriv_ne_zero nz).hasDerivAt
  have eq := mul_div_cancel₀ l (sq_pos_of_pos rp).ne'
  have d' : HasDerivAt (split f r) (deriv (split f r) l) (r^2*(l/r^2)) := by rwa [eq]
  have u := d'.comp (l/r^2) ((hasDerivAt_id' (l/r^2)).const_mul (r^2))
  rw [mul_one] at u
  exact ⟨u.deriv, (show c*r^3 = c*r*r^2 by ring).le.trans
    ((mul_le_mul_of_nonneg_right rooted.2.1 (sq_nonneg _)).trans_eq u.deriv.symm)⟩

set_option maxHeartbeats 900000 in
/-- Flow comparison on the admitted window. The reference derivative comes
from the transverse ODE graph. A one-sided step of length `r^4` suffices. -/
theorem flow_section_slope {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ}
    {φ ψ : ℝ → ℝ} {U V : Uniform} {f : Selection} {Y : Wing → Plane → ℝ}
    {d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c Q κ W : ℝ}
    (pair : TransverseMatchingPair T J ψ V d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c Y)
    (valid : U.valid) (validc : V.valid) (rp : 0 < r) (r1 : r ≤ 1) (wide : 2*r ≤ W)
    (Q0 : 0 ≤ Q) (kp : 0 < κ) (B0 : 0 ≤ Bll)
    (win : ∀ L, |L-center J| ≤ W*r → L ∈ Ioo U.Llo U.Lhi)
    (ref : ∀ L, |L-center J| ≤ W*r → L ∈ Ioo V.Llo V.Lhi)
    (hf : flowOK U φ J r f)
    (shield : ∀ L, |L-center J| ≤ W*r →
      |detuningSplit f r L-detuningSplit (innerFlowReading r Y) r L| ≤ Q*Real.exp (-κ/r^2)) :
    ∀ L, |L-center J| ≤ W*r →
      HasDerivAt (detuningSplit f r) (deriv (detuningSplit f r) L) L ∧
      |deriv (detuningSplit f r) L-r^3*slopeCoefficient J| ≤
        (2*(Q*24/κ^4)+2*U.graphBound+2*Bll+E)*r^4 := by
  let g := detuningSplit (innerFlowReading r Y) r
  have jf := admitted_window_jets valid rp hf.1 win
  have jg := flow_detuning_jets pair validc rp
  have hl (x : ℝ) (hx : |x-center J| ≤ W*r) := Ioo_subset_Icc_self (ref x hx)
  have dg (x : ℝ) (hx : |x-center J| ≤ W*r) := (jg.1 x (hl x hx)).1.hasDerivAt
    (Icc_mem_nhds (ref x hx).1 (ref x hx).2)
  have small : r^3 ≤ 1 := pow_le_one₀ rp.le r1
  have room : r^4 ≤ W*r := by
    have u := mul_le_of_le_one_right rp.le (pow_le_one₀ (n := 2) rp.le r1)
    nlinarith only [mul_le_mul_of_nonneg_right u rp.le,mul_le_mul_of_nonneg_right wide rp.le,sq_nonneg r]
  have d := window_mvt (f := detuningSplit f r) (g := g) (q := 0) (A := Q*24/κ^4)
    (show 0 < r^4 by positivity) room (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) valid.2.2.1.le)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) B0)
    (fun x hx => ⟨jf.1 x hx,(dg x hx).differentiableAt.hasDerivAt⟩)
    (fun x hx y hy => by
      refine ⟨jf.2 x hx y hy,?_⟩
      unfold g
      rw [(dg y hy).deriv,(dg x hx).deriv]
      exact (jg.2 y (hl y hy) x (hl x hx)).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) small) (abs_nonneg _)))
    (fun x hx => by
      rw [add_zero]
      exact (shield x hx).trans ((mul_le_mul_of_nonneg_left (shield_octavic_bound rp kp) Q0).trans_eq
        (by ring)))
  intro L hL
  refine ⟨jf.1 L hL,?_⟩
  have e := (jg.1 L (hl L hL)).2.2
  rw [← (dg L hL).deriv] at e
  exact ((abs_sub_le _ (deriv g L) _).trans (add_le_add (d L hL) e)).trans_eq (by ring)

/-- A separate radius restriction, independent of the step. -/
theorem half_shield_in_window {r κ : ℝ} (rp : 0 < r) (r1 : r ≤ 1) (kp : 0 < κ)
    (small : r ≤ (κ/2)^4/24) : Real.exp (-(κ/2)/r^2) ≤ r^4 := by
  have b : r^4 ≤ r := by
    rw [show r^4=r^3*r by ring]
    exact mul_le_of_le_one_left rp.le (pow_le_one₀ rp.le r1)
  refine (shield_octavic_bound rp (half_pos kp)).trans ((div_le_iff₀ (by positivity)).mpr ?_)
  have u : 24*r^4 ≤ (κ/2)^4 := by linarith only [b,small]
  exact (show 24*r^8 = r^4*(24*r^4) by ring).le.trans (mul_le_mul_of_nonneg_left u (by positivity))

set_option maxHeartbeats 900000 in
/-- Both admitted graphs supply the detuning Lipschitz constants, even on
the boundary of the closed window. The independent terminal fits inside
the square of the step `h*r^3+exp (-(κ/2)/r^2)`. -/
theorem admitted_section_slope {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ}
    {φ : ℝ → ℝ} {U : Uniform} {f m : Selection} {r h W P Q κ q : ℝ}
    (valid : U.valid) (rp : 0 < r) (r1 : r ≤ 1) (hp : 0 < h) (h1 : h ≤ 1) (wide : 2*r ≤ W)
    (small : r ≤ (κ/2)^4/24) (P0 : 0 ≤ P) (Q0 : 0 ≤ Q) (kp : 0 < κ)
    (win : ∀ L, |L-center J| ≤ W*r → L ∈ Ioo U.Llo U.Lhi)
    (hf : flowOK U φ J r f) (hm : mapOK U φ J T r h m)
    (value : ∀ L, |L-center J| ≤ W*r →
      |detuningSplit m r L-detuningSplit f r L+q| ≤ P*h^2*r^6+Q*Real.exp (-κ/r^2)) :
    ∀ L, |L-center J| ≤ W*r →
      HasDerivAt (detuningSplit m r) (deriv (detuningSplit m r) L) L ∧
      let E := fun x => detuningSplit m r x-detuningSplit f r x+q
      HasDerivAt E (deriv (detuningSplit m r) L-deriv (detuningSplit f r) L) L ∧
      |deriv E L| ≤ (2*(P+Q)+4*U.graphBound)*(h*r^3+Real.exp (-(κ/2)/r^2)) ∧
      ∀ x, |x-center J| ≤ W*r → |deriv E L-deriv E x| ≤ 4*U.graphBound*|L-x| := by
  have jf := admitted_window_jets valid rp hf.1 win
  have jm := admitted_window_jets valid rp hm.1 win
  let t := h*r^3+Real.exp (-(κ/2)/r^2)
  have tp : 0 < t := by unfold t; positivity
  have room : t ≤ W*r := by
    have u := half_shield_in_window rp r1 kp small
    have v := mul_le_of_le_one_right (sq_nonneg r) r1
    have v' := mul_le_of_le_one_right (pow_nonneg rp.le 3) r1
    unfold t
    nlinarith only [mul_le_mul_of_nonneg_right h1 (pow_nonneg rp.le 3),u,v,v',
      mul_le_mul_of_nonneg_right wide rp.le]
  have a : h^2*r^6 ≤ t^2 := by
    have u : h*r^3 ≤ t := le_add_of_nonneg_right (Real.exp_pos _).le
    exact (show h^2*r^6=(h*r^3)^2 by ring).le.trans (pow_le_pow_left₀ (by positivity) u 2)
  have b : Real.exp (-κ/r^2) ≤ t^2 := by
    have u : Real.exp (-(κ/2)/r^2) ≤ t := le_add_of_nonneg_left (by positivity)
    rw [show -κ/r^2 = -(κ/2)/r^2 + -(κ/2)/r^2 by ring,Real.exp_add,← sq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le u 2
  have B0 : 0 ≤ 2*U.graphBound := by have := valid.2.2.1; positivity
  have d := window_mvt (f := detuningSplit m r) (g := detuningSplit f r)
    (q := q) (A := P+Q) tp room B0 B0
    (fun x hx => ⟨jm.1 x hx,jf.1 x hx⟩)
    (fun x hx y hy => ⟨jm.2 x hx y hy,jf.2 x hx y hy⟩)
    (fun x hx => by
      refine (value x hx).trans ?_
      rw [add_mul, mul_assoc P]
      exact add_le_add (mul_le_mul_of_nonneg_left a P0) (mul_le_mul_of_nonneg_left b Q0))
  have de (x : ℝ) (hx : |x-center J| ≤ W*r) :=
    ((jm.1 x hx).fun_sub (jf.1 x hx)).add_const q
  intro L hL
  refine ⟨jm.1 L hL,de L hL,?_,?_⟩
  · rw [(de L hL).deriv]
    exact (d L hL).trans_eq (by unfold t; ring)
  intro x hx
  rw [(de L hL).deriv,(de x hx).deriv,
    show deriv (detuningSplit m r) L-deriv (detuningSplit f r) L-
        (deriv (detuningSplit m r) x-deriv (detuningSplit f r) x) =
      (deriv (detuningSplit m r) L-deriv (detuningSplit m r) x)-
      (deriv (detuningSplit f r) L-deriv (detuningSplit f r) x) by ring]
  exact ((abs_sub ..).trans (add_le_add (jm.2 x hx L hL) (jf.2 x hx L hL))).trans_eq (by ring)

/-- Replace the leading Gaussian slope by the signed derivative of the
actual flow selection at its own root. -/
theorem signed_section_at_flow_slope {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ}
    {m f : Selection} {s r h P Q κ A D L : ℝ}
    (hD : J.1 3+2 ≠ 0) (coef : |coefficient J T| ≤ D)
    (slope : |s-r^3*slopeCoefficient J| ≤ A*r^4)
    (raw : |detuningSplit m r L-detuningSplit f r L+sectionResponseCoefficient J T*r^3*(h*r)^2| ≤
      P*h^2*r^6+Q*Real.exp (-κ/r^2)) :
    |detuningSplit m r L-detuningSplit f r L+s*coefficient J T*(h*r)^2| ≤
      (P+A*D)*h^2*r^6+Q*Real.exp (-κ/r^2) := by
  have scale := mul_le_mul_of_nonneg_right
    (mul_le_mul slope coef (abs_nonneg _) ((abs_nonneg _).trans slope)) (sq_nonneg (h*r))
  rw [← abs_mul, ← abs_of_nonneg (sq_nonneg (h*r))] at scale
  rw [← abs_mul] at scale
  rw [show detuningSplit m r L-detuningSplit f r L+s*coefficient J T*(h*r)^2 =
    (detuningSplit m r L-detuningSplit f r L+sectionResponseCoefficient J T*r^3*(h*r)^2)+
    (s-r^3*slopeCoefficient J)*coefficient J T*(h*r)^2 by rw [response_coefficient_identity J T hD]; ring]
  exact ((abs_add_le ..).trans (add_le_add raw scale)).trans_eq (by rw [abs_of_nonneg (sq_nonneg _)]; ring)

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
