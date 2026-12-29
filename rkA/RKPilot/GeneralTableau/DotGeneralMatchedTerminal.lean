module
public import RKPilot.GeneralTableau.DotGeneralAdmittedExit

/-! What the literal collar jets give at the actual last moving
abscissa of the admitted map. No stopping-index derivative is used. -/

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp OverlapOrbit BridgeDetuning
open CoupledTransport.SelectedWing ActualGluedWingReadback IndependentWings
open scoped ContDiff Topology
noncomputable section

/-- Divided height with the common vertical shift removed. The
abscissa `x` is physical and signed. -/
def shiftedBridgeHeight {n : ℕ} (T : Table n) (f m : Selection)
    (w : Wing) (r h L x : ℝ) : ℝ :=
  (m.u w x L-f.u w x L)/r^2-heightShift T*(h*r)^2

/-- Step-independent bound on the actual incident value for arbitrary
independent admissions. -/
theorem AdmittedExit.divided_bound {ρ : Radii} {n : ℕ} {J : Data ρ} {T : Table n}
    {U : Uniform} {φ : ℝ → ℝ} {f m : Selection} {w : Wing} {r h L : ℝ}
    {k : ℕ} {u : ℕ → ℝ} (exit : AdmittedExit J T U w r h L m k u)
    (hf : flowOK U φ J r f) (hm : mapOK U φ J T r h m)
    (rp : 0 < r) (r1 : r ≤ 1) (hp : 0 < h) (h1 : h ≤ 1) (hl : L ∈ Icc U.Llo U.Lhi) :
    |shiftedBridgeHeight T f m w r h L (outward w*u k)| ≤ 2*U.graphBound+|heightShift T| := by
  let x := outward w*u k
  have eqm := (hm.1 w).1 x exit.overlap L hl
  have eqf := (hf.1 w).1 x exit.overlap L hl
  have bm : |m.m w x L-φ x| ≤ U.graphBound*r^2 :=
    (((hm.1 w).2.2.1 0 (by decide) 0 (by decide)).2 x exit.overlap.1 L hl).1
  have bf : |f.m w x L-φ x| ≤ U.graphBound*r^2 :=
    (((hf.1 w).2.2.1 0 (by decide) 0 (by decide)).2 x exit.overlap.1 L hl).1
  have sub : |m.m w x L-f.m w x L| ≤ 2*U.graphBound*r^2 := by
    rw [show m.m w x L-f.m w x L = (m.m w x L-φ x)-(f.m w x L-φ x) by ring]
    exact ((abs_sub ..).trans (add_le_add bm bf)).trans_eq (by ring)
  unfold shiftedBridgeHeight
  rw [← eqm,← eqf]
  refine (abs_sub ..).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_of_nonneg (sq_nonneg r)]
    exact (div_le_iff₀ (sq_pos_of_pos rp)).mpr sub
  · rw [abs_mul,abs_of_nonneg (sq_nonneg (h*r))]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (mul_pos hp rp).le ((mul_le_of_le_one_right hp.le r1).trans h1))

/-- Conditional on the original `matched` clause, evaluated at the same
terminal of the rule's own numerical graph. This concerns the incident
height before multiplication by a transport product. -/
def MatchedExitControl {ρ : Radii} (G : Set (Data ρ)) (F : Family) (U : Uniform)
    (φ : Data ρ → ℝ → ℝ) (R H : ℝ) : Prop :=
  ∀ p, matched G F U φ R H p → ∃ C > (0:ℝ),
    ∀ J ∈ G, ∀ θ r h, rect R H r h → ∀ w, ∀ L ∈ Icc U.Llo U.Lhi,
      let T := F.atParam θ
      let f := p.flow J r
      let m := p.map J θ r h
      (∃ k u, AdmittedExit J T U w r h L m k u) ∧
      ∀ k u, AdmittedExit J T U w r h L m k u →
        let x := outward w*u k
        let d := shiftedBridgeHeight T f m w r h L x
        |d/(h*r)^2-(p.collarJet J θ r w x L-heightShift T)| ≤ C*h ∧ |d| ≤ C*(h*r)^2

theorem matched_exit_control {ρ : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform}
    {φ : Data ρ → ℝ → ℝ} {R H : ℝ} (hn : normalized G) (H1 : H ≤ 1)
    (exits : ∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ θ : F.Param, ∀ h ∈ Ioc 0 H,
      ∀ m, mapOK U (φ J) J (F.atParam θ) r h m →
      ∀ w, ∀ L ∈ Icc U.Llo U.Lhi, ∃ k u, AdmittedExit J (F.atParam θ) U w r h L m k u) :
    MatchedExitControl G F U φ R H := by
  obtain ⟨D,Dp,proj⟩ := uniform_projection_coefficients hn F
  rintro p ⟨B,Bp,ℓ,_,matchLaw⟩
  refine ⟨2*B+D,by positivity,?_⟩
  intro J hj θ r h rect' w L hl
  obtain ⟨hf,_,hm,jets⟩ := matchLaw J hj θ r h rect'
  refine ⟨exits J hj r rect'.1 θ h rect'.2 _ hm w L hl,?_⟩
  intro k u chain
  let T := F.atParam θ
  let f := p.flow J r
  let m := p.map J θ r h
  let x := outward w*u k
  let a := p.collarJet J θ r w x L
  let d := shiftedBridgeHeight T f m w r h L x
  have eqm : m.m w x L = m.u w x L := (hm.1 w).1 x chain.overlap L hl
  have eqf : f.m w x L = f.u w x L := (hf.1 w).1 x chain.overlap L hl
  have ca : |a| ≤ B :=
    (((jets w).1 0 (by decide) 0 (by decide)).2 x chain.overlap.1 L hl).1
  have err : |m.m w x L-f.m w x L-h^2*r^4*a| ≤ B*h^3*r^4 :=
    (((jets w).2 0 (by decide) 0 (by decide)).2 x chain.overlap.1 L hl).1
  have rp := rect'.1.1
  have hp := rect'.2.1
  have scaled : |d/(h*r)^2-(a-heightShift T)| ≤ B*h := by
    rw [show d/(h*r)^2-(a-heightShift T) =
      (m.m w x L-f.m w x L-h^2*r^4*a)/(h^2*r^4) by
        unfold d shiftedBridgeHeight
        rw [eqm,eqf]
        field_simp [hp.ne',rp.ne']
        ring,abs_div,abs_of_pos (by positivity : 0 < h^2*r^4),div_le_iff₀ (by positivity)]
    exact err.trans_eq (by ring)
  refine ⟨scaled.trans (mul_le_mul_of_nonneg_right (by linarith only [Bp,Dp]) hp.le),?_⟩
  have h1 := rect'.2.2.trans H1
  have shifted : |a-heightShift T| ≤ B+D :=
    (abs_sub ..).trans (add_le_add ca (proj J hj θ).2.1)
  have bound := (abs_sub_le (d/(h*r)^2) (a-heightShift T) 0)
  rw [sub_zero,sub_zero] at bound
  rw [abs_div,abs_of_nonneg (sq_nonneg (h*r))] at bound
  exact (div_le_iff₀ (by positivity : 0 < (h*r)^2)).mp
    (bound.trans (by linarith only [scaled,shifted,mul_le_of_le_one_right Bp.le h1]))

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
