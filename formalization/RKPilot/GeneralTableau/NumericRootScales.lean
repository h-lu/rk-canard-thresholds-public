module
public import RKPilot.GeneralTableau.NumericRootInterface

/-! Read back the two different scales in the frozen root-transfer
argument. The signed correction uses n=f'(λ_f/r²), not the physical
λ-derivative. The estimates below do not identify the leading
coefficient of the actual numerical splitting. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.NumericRoot
open Set Finset Physical FlowLimit
noncomputable section

def foldXi {ρ : Radii} (J : Data ρ) : ℝ := J.1 0+J.1 1-2*(J.1 4+J.1 5)

def sectionResponseCoefficient {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n) : ℝ :=
  -(3/4:ℝ)*Cubic.beta T*Real.sqrt (Real.pi/2)*foldXi J

/-- The original paper's Sθ=a(J)Kθ, with the sign in its
repelling-minus-attracting convention. -/
theorem response_coefficient_identity {ρ : Radii} {n : ℕ} (J : Data ρ) (T : Table n)
    (hD : J.1 3+2 ≠ 0) :
    sectionResponseCoefficient J T = slopeCoefficient J*coefficient J T := by
  unfold sectionResponseCoefficient slopeCoefficient coefficient foldXi Cubic.beta
  field_simp [hD]

/-- The actual coefficient is bounded over the entire compact family,
regardless of the signs of the RK weights. -/
theorem original_coefficient_uniform {ρ : Radii} {G : Set (Data ρ)}
    (hn : normalized G) (F : Family) :
    ∃ C > (0:ℝ), ∀ J ∈ G, ∀ θ : F.Param, |coefficient J (F.atParam θ)| ≤ C := by
  obtain ⟨B,B1,tables⟩ := A06.family_bounds F
  obtain ⟨M,M1,data⟩ := uniform_data_norm hn
  obtain ⟨d,dp,lower⟩ := hn.2.2.1
  have B0 := zero_le_one.trans B1
  have M0 := zero_le_one.trans M1
  let C := 1+3*(B^3+1/6)*6*M/(4*d)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro J hj θ
  let T := F.atParam θ
  obtain ⟨rows,_,weights⟩ := tables θ
  have ord : orderTwo T := F.order θ.1 θ.2
  have c (i : Fin (F.stages θ.1)) : |T.2.2 i| ≤ B := by
    rw [← ord.1 i]
    exact (abs_sum_le_sum_abs ..).trans (rows i)
  have ac (i : Fin (F.stages θ.1)) : |∑ j,T.1 i j*T.2.2 j| ≤ B^2 := by
    calc
      _ ≤ ∑ j, |T.1 i j*T.2.2 j| := abs_sum_le_sum_abs ..
      _ ≤ ∑ j, |T.1 i j| * B := sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (c j) (abs_nonneg _)
      _ ≤ B^2 := by rw [← sum_mul,pow_two]; exact mul_le_mul_of_nonneg_right (rows i) B0
  have bac : |∑ i,T.2.1 i*∑ j,T.1 i j*T.2.2 j| ≤ B^3 := by
    calc
      _ ≤ ∑ i, |T.2.1 i*∑ j,T.1 i j*T.2.2 j| := abs_sum_le_sum_abs ..
      _ ≤ ∑ i, |T.2.1 i| * B^2 := sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ac i) (abs_nonneg _)
      _ ≤ B^3 := by rw [← sum_mul,show B^3 = B*B^2 by ring]; exact mul_le_mul_of_nonneg_right weights (sq_nonneg B)
  have beta : |Cubic.beta T| ≤ B^3+1/6 := by
    unfold Cubic.beta
    apply (abs_sub ..).trans
    exact add_le_add bac (by norm_num)
  have j := (data J hj).1
  have xi : |foldXi J| ≤ 6*M := by
    unfold foldXi
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have a := (abs_add_le (J.1 0) (J.1 1)).trans (add_le_add (j 0) (j 1))
    have b := (abs_add_le (J.1 4) (J.1 5)).trans (add_le_add (j 4) (j 5))
    nlinarith only [a,b]
  have Dp : 0 < J.1 3+2 := dp.trans_le (lower J hj)
  have q : coefficient J T = -3*Cubic.beta T*foldXi J/(4*(J.1 3+2)) := by
    unfold coefficient Cubic.beta foldXi
    rfl
  rw [q,abs_div,abs_of_pos (by positivity : 0 < 4*(J.1 3+2)),abs_mul,abs_mul,
    abs_of_nonpos (by norm_num : (-3:ℝ) ≤ 0)]
  apply (div_le_iff₀ (by positivity : 0 < 4*(J.1 3+2))).mpr
  have b := mul_le_mul (mul_le_mul_of_nonneg_left beta (by norm_num : (0:ℝ)≤3)) xi (abs_nonneg _) (by positivity)
  have e : 3*(B^3+1/6)*(6*M) ≤ C*(4*(J.1 3+2)) := by
    have c0 : 0 ≤ C := by dsimp [C]; positivity
    have t := mul_le_mul_of_nonneg_left (lower J hj) (show 0 ≤ 4*C by positivity)
    have eq : C*(4*d) = 4*d+3*(B^3+1/6)*6*M := by dsimp [C]; field_simp [dp.ne']
    nlinarith only [t,eq,dp]
  simpa only [neg_neg] using b.trans e

/-- The actual flow slope n used in the paper's corrected splitting
and the conversion of the leading term to the normalized parameter.
The O(r⁴ H²) estimate here concerns *this correction term alone*. -/
theorem actual_flow_correction_scale {ρ : Radii} {n n₀ : ℕ} {T₀ : Table n₀} {T : Table n}
    {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform}
    {d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c V CW lamf h : ℝ} {Y : Wing → Plane → ℝ}
    (pair : RootedMatchingPair T₀ J φ U d r H C ℓ B Bll Bm Bv KΓ Kf Df a K E c V CW Y lamf)
    (valid : U.valid) (rp : 0 < r) (hD : J.1 3+2 ≠ 0) :
    let f := detuningSplit (innerFlowReading r Y) r
    let n := deriv f (lamf/r^2)
    c*r^3 ≤ n ∧ |n-r^3*slopeCoefficient J| ≤ E*r^4 ∧
    |n*coefficient J T*(h*r)^2-sectionResponseCoefficient J T*r^3*(h*r)^2| ≤
      E*|coefficient J T| *r^4*(h*r)^2 := by
  dsimp only
  let f := detuningSplit (innerFlowReading r Y) r
  let n := deriv f (lamf/r^2)
  have hp := pair.matching.interior
  have sq := sq_pos_of_pos rp
  have hl : lamf/r^2 ∈ Ioo U.Llo U.Lhi :=
    ⟨(lt_div_iff₀ sq).mpr (by linarith only [hp.1]),(div_lt_iff₀ sq).mpr (by linarith only [hp.2])⟩
  have e := (flow_detuning_jets pair.transverse valid rp).1 (lamf/r^2) ⟨hl.1.le,hl.2.le⟩
  change HasDerivWithinAt f (derivWithin f (Icc U.Llo U.Lhi) (lamf/r^2)) (Icc U.Llo U.Lhi) (lamf/r^2) ∧
    c*r^3 ≤ derivWithin f (Icc U.Llo U.Lhi) (lamf/r^2) ∧
    |derivWithin f (Icc U.Llo U.Lhi) (lamf/r^2)-r^3*slopeCoefficient J| ≤ E*r^4 at e
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hl.1 hl.2)] at e
  refine ⟨e.2.1,e.2.2,?_⟩
  rw [response_coefficient_identity J T hD,
    show n*coefficient J T*(h*r)^2-slopeCoefficient J*coefficient J T*r^3*(h*r)^2 =
      (n-r^3*slopeCoefficient J)*coefficient J T*(h*r)^2 by ring,
    abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (h*r))]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e.2.2 (abs_nonneg _)) (sq_nonneg (h*r))).trans_eq (by ring)

/-- Read the proved displacement bound in unscaled normalized units.
The h²r³ bulk term is one power of r weaker than the paper's leading
h²r⁴ displacement scale. The terminal term is absolute. -/
theorem actual_numeric_displacement_units {ρ : Radii} {J : Data ρ} {U : Uniform}
    {r h CW c Bll B K D Kf lamf lamm : ℝ} {Y : Wing → Plane → ℝ} {M : Selection}
    (root : ActualNumericRoot J U r h CW c Bll B K D Kf Y M lamf lamm)
    (rp : 0 < r) (cp : 0 < c) :
    |lamm-lamf| ≤ (2*sectionBulk U B K D Kf/c)*h^2*r^3+
      (2*sectionShield U Kf K/c)*r*Real.exp (-shieldDecay U/r^2) ∧
    |lamm/r^2-lamf/r^2| ≤ (2*sectionBulk U B K D Kf/c)*h^2*r+
      (2*sectionShield U Kf K/c)*Real.exp (-shieldDecay U/r^2)/r := by
  refine ⟨root.physicalDisplacement.trans_eq ?_,root.detuningDisplacement.trans_eq ?_⟩ <;>
    unfold splitError <;> field_simp [rp.ne',cp.ne']

end
end RKPilot.SmallStep.CompactFold.NumericRoot
