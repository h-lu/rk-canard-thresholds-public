module
public import RKPilot.GeneralTableau.DotGeneralSectionReference
public import RKPilot.GeneralTableau.DotGeneralMatchedTerminal

/-! The common-section expansion and normalized slopes on a single
rectangle for the general equation. The independent terminal survives
in the value and in the estimate on its detuning derivative. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical FlowLimit NumericRoot NumericRoot.Sharp OverlapOrbit BridgeDetuning
open CoupledTransport.SelectedWing ActualGluedWingReadback IndependentWings
open scoped ContDiff Topology
noncomputable section

private theorem section_slope_ratio {m f n a A D r h c e : ℝ}
    (rp : 0 < r) (cp : 0 < c) (Ap : 0 < A) (Dp : 0 < D)
    (rs : r ≤ c/(4*(D+2*A))) (hs : h ≤ c/(4*D)) (es : e ≤ r^4)
    (low : c*r^3 ≤ n) (bn : |n-a| ≤ A*r^4) (bf : |f-a| ≤ A*r^4)
    (dm : |m-f| ≤ D*(h*r^3+e)) : |1-m/n| ≤ 1/2 := by
  have np := (mul_pos cp (pow_pos rp 3)).trans_le low
  have dist : |m-n| ≤ D*(h*r^3+r^4)+(A*r^4+A*r^4) := by
    have d := dm.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) es) Dp.le)
    rw [abs_sub_comm n a] at bn
    exact (abs_sub_le m f n).trans (add_le_add d ((abs_sub_le f a n).trans (add_le_add bf bn)))
  have u := (le_div_iff₀ (by positivity : 0 < 4*(D+2*A))).mp rs
  have v := (le_div_iff₀ (by positivity : 0 < 4*D)).mp hs
  have r0 := pow_nonneg rp.le 3
  rw [show 1-m/n = (n-m)/n by field_simp [np.ne'],abs_div,abs_of_pos np,abs_sub_comm n m,
    div_le_iff₀ np]
  linarith only [dist,low,mul_le_mul_of_nonneg_right u r0,mul_le_mul_of_nonneg_right v r0]

set_option maxHeartbeats 1500000 in
/-- Uniform signed error and its actual derivative on the full closed
window. Both upper faces precede the data. The selected flow and its
root precede the tableau and step. The statement also applies to every
other admitted pair on this same geometry. -/
theorem uniform_signed_common_section {ρ Ω : Radii} {G : Set (Data ρ)}
    (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i) (hn : normalized G) (F : Family) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ W > (0:ℝ), ∃ c > (0:ℝ), ∃ κ > (0:ℝ),
    ∃ B > (0:ℝ), ∃ ℓ > (0:ℝ), ∃ U : Uniform, ∃ φ : Data ρ → ℝ → ℝ,
    ∃ A > (0:ℝ), ∃ P > (0:ℝ), ∃ Q > (0:ℝ), ∃ D > (0:ℝ),
      U.valid ∧ (∀ J ∈ G, critical J U (φ J)) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion,
        coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ W*r → L ∈ Ioo U.Llo U.Lhi) ∧
      R ≤ 1 ∧ 2*R ≤ W ∧ H ≤ 1 ∧
      MatchedExitControl G F U φ R H ∧
      ∀ J ∈ G, ∀ r ∈ Ioc 0 R,
        (∃ f, flowOK U (φ J) J r f ∧ enhanced U (φ J) J r B ℓ f) ∧
        (∀ θ : F.Param, ∀ h ∈ Ioc 0 H, ∃ m, mapOK U (φ J) J (F.atParam θ) r h m) ∧
        ∀ f, flowOK U (φ J) J r f →
          ∃ lamf, simple J f r W c lamf ∧
          let n := deriv (detuningSplit f r) (lamf/r^2)
          n = deriv (split f r) lamf*r^2 ∧ c*r^3 ≤ n ∧ |n-r^3*slopeCoefficient J| ≤ A*r^4 ∧
          (∀ L, |L-center J| ≤ W*r →
            HasDerivAt (detuningSplit f r) (deriv (detuningSplit f r) L) L ∧
            |deriv (detuningSplit f r) L-r^3*slopeCoefficient J| ≤ A*r^4) ∧
          ∀ θ : F.Param, ∀ h ∈ Ioc 0 H, ∀ m, mapOK U (φ J) J (F.atParam θ) r h m →
            (∃ lamm, simple J m r W c lamm) ∧
            let T := F.atParam θ
            (∀ w, ∀ L ∈ Icc U.Llo U.Lhi,
              ∃ k u, AdmittedExit J T U w r h L m k u ∧
                |shiftedBridgeHeight T f m w r h L (outward w*u k)| ≤ 2*U.graphBound+|heightShift T|) ∧
            let E := fun L => detuningSplit m r L-detuningSplit f r L+n*coefficient J T*(h*r)^2
            sectionResponseCoefficient J T = slopeCoefficient J*coefficient J T ∧
            ∀ L, |L-center J| ≤ W*r →
              |E L| ≤ P*h^2*r^6+Q*Real.exp (-κ/r^2) ∧
              HasDerivAt (detuningSplit m r) (deriv (detuningSplit m r) L) L ∧
              HasDerivAt E (deriv (detuningSplit m r) L-deriv (detuningSplit f r) L) L ∧
              |deriv E L| ≤ D*(h*r^3+Real.exp (-(κ/2)/r^2)) ∧
              (∀ x, |x-center J| ≤ W*r → |deriv E L-deriv E x| ≤ 4*U.graphBound*|L-x|) ∧
              |1-deriv (detuningSplit m r) L/n| ≤ 1/2 := by
  obtain ⟨R,Rp,H,Hp,W,Wp,c,cp,κ,kp,B,Bp,ℓ,ℓp,U,φ,A,Ap,P,Pp,Q,Qp,
    valid,crit,dom,win,R1,room,H1,select⟩ := uniform_admitted_section_response hΩ hn F
  obtain ⟨K,Kp,coef⟩ := original_coefficient_uniform hn F
  obtain ⟨d,dp,den⟩ := hn.2.2.1
  let P' := P+A*K
  have P'p : 0 < P' := by unfold P'; positivity
  let D := 2*(P'+Q)+4*U.graphBound
  have Dp : 0 < D := by have := valid.2.2.1; unfold D; positivity
  let R' := min R (min ((κ/2)^4/24) (c/(4*(D+2*A))))
  let H' := min H (c/(4*D))
  have R'p : 0 < R' := by unfold R'; positivity
  have H'p : 0 < H' := by unfold H'; positivity
  have rr : R' ≤ R := min_le_left ..
  have hh : H' ≤ H := min_le_left ..
  have rad {r : ℝ} (hr : r ∈ Ioc 0 R') : r ∈ Ioc 0 R := ⟨hr.1,hr.2.trans rr⟩
  have step {h : ℝ} (ht : h ∈ Ioc 0 H') : h ∈ Ioc 0 H := ⟨ht.1,ht.2.trans hh⟩
  refine ⟨R',R'p,H',H'p,W,Wp,c,cp,κ,kp,B,Bp,ℓ,ℓp,U,φ,A,Ap,P',P'p,Q,Qp,D,Dp,
    valid,crit,fun r hr => dom r (rad hr),fun J hj r hr => win J hj r (rad hr),
    rr.trans R1,by linarith only [rr,room],hh.trans H1,?_,?_⟩
  · exact matched_exit_control hn (hh.trans H1) (fun J hj r hr θ h ht =>
      (select J hj r (rad hr)).2.2.1 θ h (step ht))
  intro J hj r hr
  obtain ⟨flow,maps,exits,all⟩ := select J hj r (rad hr)
  refine ⟨flow,fun θ h ht => maps θ h (step ht),?_⟩
  intro f hf
  obtain ⟨lamf,rooted,jets,num⟩ := all f hf
  let n := deriv (detuningSplit f r) (lamf/r^2)
  have rp := hr.1
  have ⟨identity,low⟩ := simple_detuning_slope rp cp rooted
  have nError : |n-r^3*slopeCoefficient J| ≤ A*r^4 := (jets _ rooted.1.1).2
  refine ⟨lamf,rooted,identity,low,nError,jets,?_⟩
  intro θ h ht m hm
  obtain ⟨rootm,raw⟩ := num θ h (step ht) m hm
  let T := F.atParam θ
  have hD : J.1 3+2 ≠ 0 := (dp.trans_le (den J hj)).ne'
  let E := fun L => detuningSplit m r L-detuningSplit f r L+n*coefficient J T*(h*r)^2
  have value (L : ℝ) (hl : |L-center J| ≤ W*r) :
      |E L| ≤ P'*h^2*r^6+Q*Real.exp (-κ/r^2) :=
    signed_section_at_flow_slope hD (coef J hj θ) nError (raw L hl)
  have r1 := (rad hr).2.trans R1
  have wide : 2*r ≤ W := by linarith only [(rad hr).2,room]
  have top : r ≤ min ((κ/2)^4/24) (c/(4*(D+2*A))) := hr.2.trans (min_le_right ..)
  have sm := top.trans (min_le_left ..)
  have slopes := admitted_section_slope (q := n*coefficient J T*(h*r)^2) valid rp r1 ht.1
    ((step ht).2.trans H1) wide sm P'p.le Qp.le kp (win J hj r (rad hr)) hf hm value
  refine ⟨rootm,?_,response_coefficient_identity J T hD,?_⟩
  · intro w L hl
    obtain ⟨k,u,exit⟩ := exits θ h (step ht) m hm w L hl
    exact ⟨k,u,exit,exit.divided_bound hf hm rp r1 ht.1 ((step ht).2.trans H1) hl⟩
  intro L hL
  obtain ⟨dm,de,est,lip⟩ := slopes L hL
  refine ⟨value L hL,dm,de,est,lip,?_⟩
  rw [de.deriv] at est
  exact section_slope_ratio rp cp Ap Dp (top.trans (min_le_right ..)) (ht.2.trans (min_le_right ..))
    (half_shield_in_window rp r1 kp sm) low nError (jets L hL).2 est

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
