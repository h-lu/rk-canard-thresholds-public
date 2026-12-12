module
public import RKPilot.GeneralTableau.DotMatchedActualWindow
import Mathlib.Tactic.Choose

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp IndependentWings
open CoupledTransport.SelectedWing BridgeDetuning ActualGluedWingReadback
open scoped ContDiff Topology
noncomputable section

variable {ρ : Radii} {G : Set (Data ρ)} {F : Family} {U : Uniform} {φ : Data ρ → ℝ → ℝ}
  {R H W c κ A P Q B : ℝ}

set_option maxHeartbeats 2000000 in
/-- On a single rule the comparison of step quotients only concerns
values. The dependence on the detuning is recovered from the admitted
graphs. In particular no convergence of detuning derivatives is needed. -/
theorem SectionData.parameter_estimates (g : SectionData G F U φ R H W c κ A P Q B)
    (p : Rule ρ F) (matched' : matched G F U φ R H p) (steps : sectionStepComparison G p W R H) :
    ∃ M > (0:ℝ), ∃ a ∈ Ioc 0 H, ∃ N : ℕ, ∃ cost : ℝ → ℝ, (∀ r > 0, 0 < cost r) ∧
    ∀ r ∈ Ioc 0 R, ∀ J ∈ G, ∀ θ : F.Param, ∃ k,
      let K := coefficient J (F.atParam θ)
      let f := p.flow J r
      let l := physicalZero J f r W
      simple J f r W c l ∧ |k-K*r^4| ≤ M*r^5 ∧
      ∀ h ∈ Ioc 0 H,
        let m := p.map J θ r h
        let y := physicalZero J m r W
        simple J m r W c y ∧ |y-l-K*h^2*r^4| ≤ M*h^2*r^5 ∧
        (h ≤ a*r^N → |y-l-h^2*k| ≤ cost r*h^3) := by
  obtain ⟨_,_,_,_,ad⟩ := matched'
  obtain ⟨a,ha,D,Dp,N,cmp⟩ := steps
  obtain ⟨Ap,Pp,Qp,Bp⟩ := g.constants
  obtain ⟨C,Cp,improve⟩ := remove_independent_section_tail (N:=N) ha Pp Qp g.decay Dp
  have cp := g.lower
  have Gp := g.valid.2.2.1
  let M₀ := 2*(2*A*B+C)/c
  let M := M₀+C/c
  let Z := M+B
  let cost := fun r : ℝ =>
    (2*U.graphBound*Z^2+(2*C+4*U.graphBound)*Z+D/r^N)/(c*r^3)
  have m₀ : 0 < M₀ := by unfold M₀; positivity
  have mp : 0 < M := by unfold M; positivity
  have zp : 0 < Z := by unfold Z; positivity
  refine ⟨M,mp,a,ha,N,cost,fun r hr => by unfold cost; positivity,?_⟩
  intro r hr J hj θ
  let T := F.atParam θ
  let K := coefficient J T
  let f := p.flow J r
  let m := fun h => p.map J θ r h
  let l := physicalZero J f r W
  let u := l/r^2
  let y := fun h => physicalZero J (m h) r W
  let v := fun h => y h/r^2
  let n := sectionSlope J f r W
  let E := fun h L => correctedHeight J T f (m h) r W h L
  have rp := hr.1
  have r1 := hr.2.trans g.radius.2
  have hf : flowOK U (φ J) J r f := (ad J hj θ r a ⟨hr,ha⟩).1
  have hm (h : ℝ) (ht : h ∈ Ioc 0 H) : mapOK U (φ J) J T r h (m h) :=
    (ad J hj θ r h ⟨hr,ht⟩).2.2.1
  have sf := (g.flow J hj r hr f hf).1
  have hu : |u-center J| ≤ W*r := sf.1.1
  have data (h : ℝ) (ht : h ∈ Ioc 0 H) := g.pair J hj r hr f hf θ h ht (m h) (hm h ht)
  have same (L h : ℝ) (hp : 0 < h) :
      E h L/h^2 = ruleSection p J θ r L h/h^2+n*K*r^2 := by
    change (ruleSection p J θ r L h+n*K*(h*r)^2)/h^2 = _
    field_simp [hp.ne']
  have better (L : ℝ) (hl : |L-center J| ≤ W*r) :=
    improve r ⟨rp,r1⟩ (fun h => E h L)
      (fun h ht => ((data h ht).2 L hl).1)
      (fun h ht s st => by
        rw [same L h ht.1,same L s st.1,add_sub_add_right_eq_sub]
        exact cmp J hj r hr θ L hl h ht s st)
  obtain ⟨q,qb,qe⟩ := (better u hu).2
  let k := K*r^4-r^2*q/n
  have first (h : ℝ) (ht : h ∈ Ioc 0 H) : |y h-l-K*h^2*r^4| ≤ M*h^2*r^5 := by
    obtain ⟨_,_,b,low,gap,_,id⟩ := g.read hj hr ht hf (hm h ht)
    have val := (better (v h) (data h ht).1.1.1).1 h ht
    exact (matched_root_first rp cp (g.coef J hj θ) low gap val id).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show M₀ ≤ M from le_add_of_nonneg_right (by positivity)) (sq_nonneg _)) (by positivity))
  have cubic (h : ℝ) (ht : h ∈ Ioc 0 H) (hs : h ≤ a*r^N) :
      |k-K*r^4| ≤ (C/c)*r^5 ∧ |y h-l-h^2*k| ≤ cost r*h^3 := by
    obtain ⟨low,scale,b,_,_,chord,id⟩ := g.read hj hr ht hf (hm h ht)
    have dist : |y h-l| ≤ Z*h^2*r^4 := by
      have bk : |K*h^2*r^4| ≤ B*h^2*r^4 := by
        rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg h),abs_of_nonneg (by positivity : 0 ≤ r^4)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (g.coef J hj θ)
          (sq_nonneg _)) (by positivity)
      have e := abs_sub_le (y h-l) (K*h^2*r^4) 0
      rw [sub_zero,sub_zero] at e
      have z := mul_le_of_le_one_right (by positivity : 0 ≤ M*h^2*r^4) r1
      unfold Z
      linarith only [bk,first h ht,e,z]
    have wide : 2*r ≤ W := by linarith only [g.width,hr.2]
    have var := matched_section_variation (E := E h) rp r1 ht.1 (ht.2.trans g.step.2)
      wide Gp.le (fun x hx => ⟨((data h ht).2 x hx).2.1,(better x hx).1 h ht,((data h ht).2 x hx).2.2⟩)
      hu (show |v h-center J| ≤ W*r from (data h ht).1.1.1)
    exact matched_root_cubic rp r1 ht.1 (ht.2.trans g.step.2) cp Gp.le Cp.le zp.le low chord
      scale dist id var qb (qe h ⟨ht.1,hs⟩)
  have test : a*r^N ∈ Ioc 0 H := ⟨mul_pos ha.1 (pow_pos rp N),
    (mul_le_of_le_one_right ha.1.le (pow_le_one₀ rp.le r1)).trans ha.2⟩
  refine ⟨k,sf,(cubic _ test le_rfl).1.trans ?_,fun h ht =>
    ⟨(data h ht).1,first h ht,fun hs => (cubic h ht hs).2⟩⟩
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left m₀.le) (by positivity)

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
