module
public import RKPilot.GeneralTableau.MatchedCommonInvariantGraph
import all RKPilot.GeneralTableau.MatchedCommonCompletionField

/-! Alignment for the corrected candidate on the literal R14 common
map. The reference-backward source and the numerical inverse source
are distinguished even when the correction is small. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow MeasureTheory
open scoped Topology ContDiff BigOperators NNReal Interval
noncomputable section

def correctedReferenceGraph (Sf V : Plane→ℝ) (ν h : ℝ) (z : Plane) : ℝ :=
  Sf z+ν*h^2*V z

/-- The h-independent characteristic correction, with its bounded
first joint jet, gives an admissible C¹ test graph for R12. -/
theorem corrected_reference_graph_admissible {Sf V : Plane→ℝ} {ν h B M : ℝ}
    (ν0 : 0≤ν) (small : ν*h^2*M≤1)
    (ref : boundedJointJet 6 B Sf) (vjet : boundedJointJet 4 M V) :
    let S := correctedReferenceGraph Sf V ν h
    ContDiff ℝ 1 S ∧ (∀ z, (z,S z)∈normalStrip Sf) ∧
      (∀ z u, |S z-S u|≤(B+1)*‖z-u‖) ∧
      ∀ z, |S z-Sf z|≤ν*h^2*M := by
  let S := correctedReferenceGraph Sf V ν h
  let e := ν*h^2
  have e0 : 0≤e := by positivity
  have vr : ContDiff ℝ 1 V := vjet.1.of_le (by decide)
  have sr : ContDiff ℝ 1 S := (ref.1.of_le (by decide : (1:WithTop ℕ∞)≤6)).add
    (contDiff_const.mul vr)
  have ⟨vb,vl⟩ := bounded_slope (by decide : (1:ℕ)≤4) vjet
  have sl := (bounded_slope (by decide : (1:ℕ)≤6) ref).2
  have bd (z : Plane) : |S z-Sf z|≤e*M := by
    change |Sf z+e*V z-Sf z|≤_
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg e0]
    exact mul_le_mul_of_nonneg_left (vb z) e0
  refine ⟨sr,fun z=>(bd z).trans small,?_,bd⟩
  intro z u
  change |Sf z+e*V z-(Sf u+e*V u)|≤_
  rw [show Sf z+e*V z-(Sf u+e*V u)=(Sf z-Sf u)+e*(V z-V u) by ring]
  calc
    _≤|Sf z-Sf u|+|e*(V z-V u)| := abs_add_le ..
    _≤B*‖z-u‖+e*(M*‖z-u‖) := by
      rw [abs_mul,abs_of_nonneg e0]
      exact add_le_add (sl z u) (mul_le_mul_of_nonneg_left (vl z u) e0)
    _≤_ := by nlinarith only [mul_le_mul_of_nonneg_right small (norm_nonneg (z-u))]

/-- Exact comparison of the forward normal weight on the *reference
input* with the backward characteristic integral at its target.
The identity includes the actual time shift and integral reversal. -/
theorem ambient_reference_weight_readback {w : Wing} {ν κ H K Kref γ Mb h : ℝ}
    {χ Sf c V : Plane→ℝ} {sat : ℝ→ℝ}
    {g : State→ℝ→State} {refg : Plane→ℝ→Plane}
    (Hp : 0<H) (hh : h∈Icc 0 H) (Mb0 : 0≤Mb)
    (paths : ReferenceTimePaths w ν κ H Kref χ Sf refg)
    (flow : AmbientTimeData w ν κ H K γ χ Sf sat g refg)
    (baseLip : ∀ z u, ‖completedGraphBase w ν χ Sf z-completedGraphBase w ν χ Sf u‖≤Mb*‖z-u‖)
    (z : Plane) :
    ambientNormalWeight c g h (refg z (-h),Sf (refg z (-h)))*V (refg z (-h))=
      normalTransport c refg h V z := by
  let u := refg z (-h)
  have hs : -h∈Icc (-H) H := ⟨by linarith only [hh.2],by linarith only [hh.1,Hp]⟩
  have it : (∫ t in (0:ℝ)..h, c (g (u,Sf u) t).1)=∫ t in 0..h, c (refg z (-t)) := by
    calc
      _ = ∫ t in (0:ℝ)..h, c (refg z (-(h-t))) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hh.1] at ht
        have ht' : t∈Icc (-H) H := ⟨by linarith only [ht.1,Hp],ht.2.trans hh.2⟩
        have ht'' : t∈Icc (-(2*H)) (2*H) := ⟨by linarith only [ht.1,Hp],by linarith only [ht.2,hh.2,Hp]⟩
        change c (g (u,Sf u) t).1=c (refg z (-(h-t)))
        rw [flow.reference u t ht'']
        change c (refg u t)=_
        rw [reference_time_shift Hp Mb0 paths baseLip z hs ht',show t+ -h= -(h-t) by ring]
      _ = _ := by
        simpa only [sub_self,sub_zero] using
          (intervalIntegral.integral_comp_sub_left (a:=0) (b:=h) (fun t=>c (refg z (-t))) h)
  change Real.exp (-(∫ t in 0..h,c (g (u,Sf u) t).1))*V u=
    Real.exp (-(∫ t in 0..h,c (refg z (-t))))*V u
  rw [it]

/-- A bound for the genuine numerical inverse-source error, and
for the two numerical targets at the same input base. Both base
increments retain the small factor ν. The backward reference
map is used with its actual inverse identity. -/
theorem corrected_numerical_source_bounds {P : State→State} {Sf S : Plane→ℝ} {σ : Plane→Plane}
    {w : Wing} {ν κ H K γ A D Cd h L E : ℝ}
    {χ : Plane→ℝ} {sat : ℝ→ℝ} {g : State→ℝ→State} {refg : Plane→ℝ→Plane}
    (ν0 : 0≤ν) (Hp : 0<H) (hh : h∈Icc 0 H) (D0 : 0≤D)
    (L1 : 1≤L) (sfBound : ∀ z, |Sf z|≤A)
    (sl : ∀ z u, |Sf z-Sf u|≤L*‖z-u‖)
    (ss : ∀ z, (z,S z)∈normalStrip Sf) (diff : ∀ z, |S z-Sf z|≤E)
    (flow : AmbientTimeData w ν κ H K γ χ Sf sat g refg)
    (refLeft : Function.LeftInverse (fun z=>refg z (-h)) (fun z=>refg z h))
    (right : Function.RightInverse σ (numericalGraphBase P S))
    (bj : ∀ p : State, |p.2|<A+2 → FiniteJetBound 1 (ν*D*h) (fun q=>(P q).1-q.1) p)
    (dj : ∀ p∈normalStrip Sf, FiniteJetBound 1 (ν*Cd*h^3) (fun q=>(P q).1-(g q h).1) p) :
    ∀ z,
      ‖(P (σ z,Sf (σ z))).1-z‖≤ν*D*h*E ∧
      ‖σ z-refg z (-h)‖≤2*L*(ν*D*h*E+ν*Cd*h^3) := by
  have h0 := hh.1
  have C0 : 0≤ν*D*h := by positivity
  have ht : h∈Icc (-(2*H)) (2*H) := ⟨by linarith only [Hp,h0],by linarith only [Hp,hh.2]⟩
  have ht' : -h∈Icc (-(2*H)) (2*H) := ⟨by linarith only [Hp,hh.2],by linarith only [Hp,h0]⟩
  have refLip (x y : Plane) : ‖refg x (-h)-refg y (-h)‖≤2*L*‖x-y‖ := by
    have e := flow.short.lip (x,Sf x) (y,Sf y) (-h) ht'
    have a := (norm_fst_le (g (x,Sf x) (-h)-g (y,Sf y) (-h))).trans e
    rw [flow.reference x (-h) ht',flow.reference y (-h) ht'] at a
    change ‖refg x (-h)-refg y (-h)‖≤_ at a
    exact a.trans ((mul_le_mul_of_nonneg_left (numerical_graph_lift_lip L1 sl x y) (by norm_num)).trans_eq (by ring))
  have cap (z : Plane) : |S z|≤A+1 := by
    have e := abs_add_le (S z-Sf z) (Sf z)
    rw [sub_add_cancel] at e
    have s : |S z-Sf z|≤1 := ss z
    linarith only [e,s,sfBound z]
  intro z
  let s := σ z
  let p : State := (s,S s)
  let q : State := (s,Sf s)
  have target : (P p).1=z := right z
  have distpq : ‖p-q‖≤E := by
    change max ‖s-s‖ |S s-Sf s|≤E
    rw [sub_self,norm_zero,max_eq_right (abs_nonneg _)]
    exact diff s
  have bc := ambient_base_increment_lipschitz bj p q (cap s) ((sfBound s).trans (by linarith))
  have eq : ((P p).1-p.1)-((P q).1-q.1)=(P p).1-(P q).1 := by
    change (P p).1-s-((P q).1-s)=(P p).1-(P q).1
    abel
  rw [eq,target,norm_sub_rev] at bc
  have ydiff : ‖(P q).1-z‖≤ν*D*h*E := bc.trans (mul_le_mul_of_nonneg_left distpq C0)
  have qs : q∈normalStrip Sf := by change |Sf s-Sf s|≤1; simp
  have td := (dj q qs).value
  change ‖(P q).1-(g q h).1‖≤_ at td
  rw [flow.reference s h ht] at td
  change ‖(P q).1-refg s h‖≤_ at td
  have forward : ‖refg s h-z‖≤ν*D*h*E+ν*Cd*h^3 := by
    calc
      _=‖(refg s h-(P q).1)+((P q).1-z)‖ := by rw [sub_add_sub_cancel]
      _≤‖refg s h-(P q).1‖+‖(P q).1-z‖ := norm_add_le ..
      _≤_ := by rw [norm_sub_rev (refg s h) (P q).1]; exact (add_le_add td ydiff).trans_eq (add_comm _ _)
  refine ⟨ydiff,?_⟩
  have inv : refg (refg s h) (-h)=s := refLeft s
  calc
    ‖s-refg z (-h)‖=‖refg (refg s h) (-h)-refg z (-h)‖ := by rw [inv]
    _≤2*L*‖refg s h-z‖ := refLip _ _
    _≤_ := mul_le_mul_of_nonneg_left forward (by positivity : 0≤2*L)

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
