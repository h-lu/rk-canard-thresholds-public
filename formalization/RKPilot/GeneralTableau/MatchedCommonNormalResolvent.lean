module
public import RKPilot.GeneralTableau.MatchedCommonNormalTransport
import all RKPilot.GeneralTableau.MatchedCommonCompletionField
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport

/-! The continuous resolvent on the actual completed reference, using
the accepted joint-jet transport existence theorem for its *actual*
coefficients. The finite-step estimate below is for the exact
characteristic multiplier, not the as yet unconstructed numerical
secant. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow MeasureTheory
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The exact backward weight gives the forward scalar normal solution
at the fixed target. In particular the exponent is along the same
reference time trajectories, with their genuine inverse-base reading. -/
theorem normal_transport_variation {w : Wing} {ν κ H K M : ℝ} {χ Sf c V : Plane→ℝ}
    {g : Plane→ℝ→Plane} (Hp : 0<H) (M0 : 0≤M)
    (paths : ReferenceTimePaths w ν κ H K χ Sf g)
    (lip : ∀ z u, ‖completedGraphBase w ν χ Sf z-completedGraphBase w ν χ Sf u‖≤M*‖z-u‖)
    (cc : Continuous c) {h : ℝ} (hh : h∈Icc 0 H) (z : Plane) :
    ∃ N : ℝ→ℝ, N 0=V (g z (-h)) ∧ N h=normalTransport c g h V z ∧
      ∀ t∈Icc 0 h, HasDerivAt N (-c (g (g z (-h)) t)*N t) t := by
  let k := fun t => characteristicWeight c g t z
  have kp (t : ℝ) : 0<k t := Real.exp_pos _
  have k0 : k 0=1 := by simp [k,characteristicWeight]
  let A := k h*V (g z (-h))
  let N := fun t => A/k (h-t)
  refine ⟨N,?_,?_,?_⟩
  · dsimp [N,A]
    rw [sub_zero,mul_comm, mul_div_cancel_right₀ _ (kp h).ne']
  · show A/k (h-h)=_
    rw [sub_self,k0,div_one]
    rfl
  intro t ht
  have htime : h-t∈Icc 0 H := ⟨sub_nonneg.mpr ht.2,by linarith only [hh.2,ht.1]⟩
  have kd := (characteristic_weight_deriv Hp paths c cc z htime).comp t
    ((hasDerivAt_neg t).const_add h)
  have dk : HasDerivAt (fun s=>k (h-s)) (c (g z (-(h-t)))*k (h-t)) t := by
    convert kd using 1
    · funext s; simp only [Function.comp_apply]; congr 1
    · simp only [k,sub_eq_add_neg,neg_mul,neg_neg, mul_neg, mul_one]
  have dd := (hasDerivAt_const t A).div dk (kp (h-t)).ne'
  apply dd.congr_deriv
  have eq := reference_time_shift Hp M0 paths lip z
    (show -h∈Icc (-H) H from ⟨by linarith only [hh.2],by linarith only [Hp,hh.1]⟩)
    (show t∈Icc (-H) H from ⟨by linarith only [Hp,ht.1],ht.2.trans hh.2⟩)
  rw [eq]
  have e : t+ -h= -(h-t) := by ring
  rw [e]
  dsimp only [N]
  field_simp [(kp (h-t)).ne']
  ring

/-- Uniqueness of a bounded differentiable solution uses the actual
characteristic gap, not division by b or any exterior selector. -/
theorem normal_resolvent_unique {w : Wing} {ν κ H K c₀ Mc : ℝ} {χ Sf V Y R : Plane→ℝ}
    {g : Plane→ℝ→Plane} (Hp : 0<H) (cpos : 0<c₀)
    (paths : ReferenceTimePaths w ν κ H K χ Sf g)
    (cc : Continuous (completedNormalDamping w ν κ χ Sf))
    (clo : ∀ z, c₀≤completedNormalDamping w ν κ χ Sf z)
    (chi : ∀ z, completedNormalDamping w ν κ χ Sf z≤Mc)
    (vr : Differentiable ℝ V) (yr : Differentiable ℝ Y)
    (vb : ∃ A, ∀ z, |V z|≤A) (yb : ∃ A, ∀ z, |Y z|≤A)
    (rc : Continuous R)
    (lawV : ∀ z, continuousNormalOperator w ν κ χ Sf V z=R z)
    (lawY : ∀ z, continuousNormalOperator w ν κ χ Sf Y z=R z) :
    V=Y := by
  obtain ⟨A,va⟩ := vb
  obtain ⟨B,yb⟩ := yb
  let c := completedNormalDamping w ν κ χ Sf
  let D := fun z=>V z-Y z
  let q := Real.exp (-c₀*H)
  have q0 : 0≤q := Real.exp_nonneg _
  have q1 : q<1 := Real.exp_lt_one_iff.mpr (by nlinarith only [mul_pos cpos Hp])
  have gap : ∀ z, |D z|≤q*|D (g z (-H))| := by
    intro z
    have hh : H∈Icc 0 H := ⟨Hp.le,le_rfl⟩
    have ev := normal_transport_resolvent_identity Hp paths cc vr rc lawV hh z
    have ey := normal_transport_resolvent_identity Hp paths cc yr rc lawY hh z
    have e : D z=characteristicWeight c g H z*D (g z (-H)) := by
      dsimp [D,normalTransport] at ev ey ⊢
      linarith only [ev,ey]
    rw [e,abs_mul,abs_of_pos (show 0<characteristicWeight c g H z from Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (characteristic_weight_bounds Hp paths cc cpos.le clo chi hh z).2.1 (abs_nonneg _)
  have bd : ∀ z, |D z|≤A+B := fun z => (abs_sub ..).trans (add_le_add (va z) (yb z))
  let S := Set.range (fun z => |D z|)
  have ne : S.Nonempty := ⟨|D 0|,mem_range_self 0⟩
  have up : BddAbove S := ⟨A+B,fun x hx=>by obtain ⟨z,rfl⟩ := hx; exact bd z⟩
  have sup_le : sSup S≤q*sSup S := by
    apply csSup_le ne
    intro x hx
    obtain ⟨z,rfl⟩ := hx
    exact (gap z).trans (mul_le_mul_of_nonneg_left (le_csSup up (mem_range_self (g z (-H)))) q0)
  have sup0 : 0≤sSup S := (abs_nonneg (D 0)).trans (le_csSup up (mem_range_self 0))
  have zero : sSup S=0 := by
    by_contra nz
    have p : 0<sSup S := lt_of_le_of_ne sup0 (Ne.symm nz)
    have lt := mul_lt_mul_of_pos_right q1 p
    linarith only [sup_le,lt]
  funext z
  have e := le_csSup up (mem_range_self z)
  rw [zero] at e
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm e (abs_nonneg _)))

/-- An explicit data package for the characteristic resolvent in a
fixed radius slice. It includes exact normal dynamics, the
reference-base inverse, and the finite-step error with a solution
chosen before the step. No numerical secant premise is needed. -/
structure NormalResolventData (w : Wing) (ν κ H K γ Mb Mc : ℝ) (χ Sf : Plane→ℝ)
    (g : Plane→ℝ→Plane) : Prop where
  tangent : ∀ z v, (canonicalCompletedField w ν κ χ Sf z v).2-
    fderiv ℝ Sf z ((canonicalCompletedField w ν κ χ Sf z v).1,0)=
      -completedNormalDamping w ν κ χ Sf z*(v-Sf z)
  coeffBase : boundedJointJet 5 Mb (completedBaseSpeed w ν χ Sf)
  coeffNormal : boundedJointJet 5 Mc (completedNormalDamping w ν κ χ Sf)
  damping : ∀ z, γ≤completedNormalDamping w ν κ χ Sf z
  inverse : ∀ h∈Icc 0 H, Function.LeftInverse (fun z=>g z (-h)) (fun z=>g z h) ∧
    Function.RightInverse (fun z=>g z (-h)) (fun z=>g z h)
  variation : ∀ (V : Plane→ℝ), ∀ h∈Icc 0 H, ∀ z,
    ∃ N : ℝ→ℝ, N 0=V (g z (-h)) ∧
      N h=normalTransport (completedNormalDamping w ν κ χ Sf) g h V z ∧
      ∀ t∈Icc 0 h, HasDerivAt N
        (-completedNormalDamping w ν κ χ Sf (g (g z (-h)) t)*N t) t
  multiplier : ∀ (V : Plane→ℝ) (A : ℝ), (∀ z, |V z|≤A) →
    ∀ h∈Icc 0 H, ∀ z, |normalTransport (completedNormalDamping w ν κ χ Sf) g h V z|≤
      Real.exp (-γ*h)*A
  solve : ∀ (MR : ℝ), 0≤MR → ∀ R : Plane→ℝ, boundedJointJet 5 MR R →
    ∃ V : Plane→ℝ, boundedJointJet 4 (resolventSupBudget γ Mb Mc MR) V ∧
      (∀ z, continuousNormalOperator w ν κ χ Sf V z=R z) ∧
      (∀ Y : Plane→ℝ, Differentiable ℝ Y → (∃ A, ∀ z, |Y z|≤A) →
        (∀ z, continuousNormalOperator w ν κ χ Sf Y z=R z) → Y=V) ∧
      ∀ h∈Icc 0 H, ∀ z,
        V z-normalTransport (completedNormalDamping w ν κ χ Sf) g h V z=
          (∫ t in 0..h, normalTransport (completedNormalDamping w ν κ χ Sf) g t R z) ∧
        |V z-normalTransport (completedNormalDamping w ν κ χ Sf) g h V z-h*R z|≤
          MR*(K+Mc)*h^2

theorem normal_resolvent_data {w : Wing} {ν κ H K γ Mb Mc : ℝ} {χ Sf : Plane→ℝ}
    {g : Plane→ℝ→Plane} (Hp : 0<H) (K0 : 0≤K) (cpos : 0<γ) (Mb0 : 0≤Mb) (Mc0 : 0≤Mc)
    (small : 5*Mb≤γ/4)
    (tang : ∀ z, χ z≠0 → z.1-ν*z.2+2*z.1*Sf z+ν*Sf z*axisPartial (1,0) Sf z=0)
    (paths : ReferenceTimePaths w ν κ H K χ Sf g)
    (bj : boundedJointJet 5 Mb (completedBaseSpeed w ν χ Sf))
    (cj : boundedJointJet 5 Mc (completedNormalDamping w ν κ χ Sf))
    (clo : ∀ z, γ≤completedNormalDamping w ν κ χ Sf z) :
    NormalResolventData w ν κ H K γ Mb Mc χ Sf g := by
  have cc := cj.1.continuous
  have chi (z : Plane) : completedNormalDamping w ν κ χ Sf z≤Mc :=
    (le_abs_self _).trans (by simpa [norm_iteratedFDeriv_zero] using cj.2 z 0 (by decide))
  have lip (z u : Plane) : ‖completedGraphBase w ν χ Sf z-completedGraphBase w ν χ Sf u‖≤Mb*‖z-u‖ := by
    have l := (bounded_slope (show (1:ℕ)≤5 by decide) bj).2 z u
    change ‖((completedBaseSpeed w ν χ Sf z-completedBaseSpeed w ν χ Sf u,0-0):Plane)‖≤_
    rw [sub_self,norm_prod_le_iff,Real.norm_eq_abs,norm_zero]
    exact ⟨l,by positivity⟩
  refine ⟨completed_normal_rate tang,bj,cj,clo,fun h hh=>reference_time_inverse Hp Mb0 paths lip hh,
    fun V h hh z=>normal_transport_variation (V:=V) Hp Mb0 paths lip cc hh z,
    fun V A bd h hh z=>normal_transport_value_bound Hp paths cc cpos.le clo chi bd hh z,?_⟩
  intro MR MR0 R rj
  obtain ⟨V,vj,law⟩ := transportStep_global_pde cpos Mb0 Mc0 MR0 clo small bj cj rj
  have eq (z : Plane) : continuousNormalOperator w ν κ χ Sf V z=R z := law z
  have vr := vj.1.differentiable (by decide)
  have rc := rj.1.continuous
  have ⟨rv,rl⟩ := bounded_slope (by decide : (1:ℕ)≤5) rj
  refine ⟨V,vj,eq,?_,?_⟩
  · intro Y yr yb lawY
    exact normal_resolvent_unique Hp cpos paths cc clo chi yr vr yb
      ⟨_,(bounded_slope (by decide : (1:ℕ)≤4) vj).1⟩ rc lawY eq
  · intro h hh z
    exact ⟨normal_transport_resolvent_identity Hp paths cc vr rc eq hh z,
      normal_transport_resolvent_bound Hp K0 Mc0 MR0 paths cc cpos.le clo chi vr rc rv rl eq hh z⟩

/-- Pointwise inverse law at ν=0, where the continuous equation loses
its transport term but not its normal gap. -/
theorem continuous_normal_zero_radius {w : Wing} {κ γ : ℝ} {χ Sf V R : Plane→ℝ}
    (γp : 0<γ) (lo : ∀ z, γ≤completedNormalDamping w 0 κ χ Sf z)
    (law : ∀ z, continuousNormalOperator w 0 κ χ Sf V z=R z) :
    ∀ z, V z=R z/completedNormalDamping w 0 κ χ Sf z := by
  intro z
  have e := law z
  simp [continuousNormalOperator,completedBaseSpeed,completedGraphBase] at e
  exact (eq_div_iff (lt_of_lt_of_le γp (lo z)).ne').mpr (by rw [mul_comm]; exact e)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
