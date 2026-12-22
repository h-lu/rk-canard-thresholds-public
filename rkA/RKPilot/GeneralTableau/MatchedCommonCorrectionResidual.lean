module
public import RKPilot.GeneralTableau.MatchedCommonCorrectionAlignment
import all RKPilot.GeneralTableau.MatchedCommonCompletionField

/-! The actual cubic normal defect on a normal fibre, and the
corrected graph residual at the actual numerical inverse source.
The characteristic weight is compared with, not substituted for,
the state-dependent ambient normal multiplier. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

/-- The vertical segment is in the normal strip, even though the
whole strip need not be convex. The R13 projected defect jet can
therefore be integrated along this precise segment. -/
theorem normal_defect_fibre_lip {Sf : Plane→ℝ} {P F : State→State} {C : ℝ}
    (dj : ∀ p∈normalStrip Sf, FiniteJetBound 1 C (relativeNormalDefect Sf P F) p)
    (z : Plane) (u v : ℝ) (us : (z,u)∈normalStrip Sf) (vs : (z,v)∈normalStrip Sf) :
    |relativeNormalDefect Sf P F (z,u)-relativeNormalDefect Sf P F (z,v)|≤C*|u-v| := by
  let I : Set State := ({z}:Set Plane) ×ˢ Icc (Sf z-1) (Sf z+1)
  have cv : Convex ℝ I := (convex_singleton z).prod (convex_Icc ..)
  have sub (p : State) (hp : p∈I) : p∈normalStrip Sf := by
    have eq : p.1=z := hp.1
    have hv : Sf z-1≤p.2 ∧ p.2≤Sf z+1 := hp.2
    change |p.2-Sf p.1|≤1
    rw [eq]
    exact abs_le.mpr ⟨by linarith only [hv.1],by linarith only [hv.2]⟩
  have mem (t : ℝ) (ht : (z,t)∈normalStrip Sf) : (z,t)∈I := by
    have bd := abs_le.mp (show |t-Sf z|≤1 from ht)
    exact ⟨rfl,⟨by linarith only [bd.1],by linarith only [bd.2]⟩⟩
  have e := cv.norm_image_sub_le_of_norm_fderiv_le
    (fun p hp=>(dj p (sub p hp)).regular.differentiableAt (by decide))
    (fun p hp=>by rw [←norm_iteratedFDeriv_one]; exact (dj p (sub p hp)).bound 1 le_rfl)
    (mem v vs) (mem u us)
  change |relativeNormalDefect Sf P F (z,u)-relativeNormalDefect Sf P F (z,v)|≤
    C*(max ‖z-z‖ |u-v|) at e
  rwa [sub_self,norm_zero,max_eq_right (abs_nonneg _)] at e

def correctedSourceBudget (L D Cd M : ℝ) : ℝ :=
  2*L*(D*M+Cd)

def correctedWeightBudget (L D Cd M Mc : ℝ) : ℝ :=
  M*correctedSourceBudget L D Cd M+
    2*Mc*(M+L*correctedSourceBudget L D Cd M)*M

def correctedResidualBudget (B D Cd Cr M MR Mc Cq : ℝ) : ℝ :=
  Cr+(1+3*B)*Cd*M+MR*D*M+correctedWeightBudget (B+1) D Cd M Mc+Cq

set_option maxHeartbeats 2100000 in
/-- Comparison of the actual ambient multiplier times the
correction at the numerical predecessor with the exact reference
transport at the *same target*. This is an error estimate, not
an identification of the numerical secant with that transport. -/
theorem corrected_weighted_transport_error {Sf V S : Plane→ℝ} {σ : Plane→Plane}
    {w : Wing} {ν κ H K Kref γ h Mb Mc lam L D Cd M : ℝ}
    {χ : Plane→ℝ} {sat : ℝ→ℝ} {g : State→ℝ→State} {refg : Plane→ℝ→Plane}
    (ν0 : 0≤ν) (Hp : 0<H) (hh : h∈Icc 0 H) (h1 : h≤1)
    (D0 : 0≤D) (Cd0 : 0≤Cd) (M0 : 0≤M) (Mc0 : 0≤Mc) (lam0 : 0≤lam)
    (L1 : 1≤L) (Mb0 : 0≤Mb)
    (sl : ∀ z u, |Sf z-Sf u|≤L*‖z-u‖)
    (diff : ∀ z, |S z-Sf z|≤ν*h^2*M)
    (vb : ∀ z, |V z|≤M) (vl : ∀ z u, |V z-V u|≤M*‖z-u‖)
    (paths : ReferenceTimePaths w ν κ H Kref χ Sf refg)
    (flow : AmbientTimeData w ν κ H K γ χ Sf sat g refg)
    (baseLip : ∀ z u, ‖completedGraphBase w ν χ Sf z-completedGraphBase w ν χ Sf u‖≤Mb*‖z-u‖)
    (cj : boundedJointJet 5 Mc (completedNormalDamping w ν κ χ Sf))
    (clo : ∀ z, lam≤completedNormalDamping w ν κ χ Sf z)
    (source : ∀ z, ‖σ z-refg z (-h)‖≤correctedSourceBudget L D Cd M*h^3*ν) :
    ∀ z, |ambientNormalWeight (completedNormalDamping w ν κ χ Sf) g h (σ z,S (σ z))*V (σ z)-
      normalTransport (completedNormalDamping w ν κ χ Sf) refg h V z|≤
        correctedWeightBudget L D Cd M Mc*h^3*ν := by
  let Cs := correctedSourceBudget L D Cd M
  let c := completedNormalDamping w ν κ χ Sf
  let a := ambientNormalWeight c g h
  let E := ν*h^2*M
  have Cs0 : 0≤Cs := by unfold Cs correctedSourceBudget; positivity
  have L0 := zero_le_one.trans L1
  have h0 := hh.1
  have weight := ambient_normal_weight_bounds Hp hh lam0 Mc0 flow.short cj clo
  have a1 (p : State) : a p≤1 := (weight.1 p).2.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg lam0 h0)))
  intro z
  let s := σ z
  let u := refg z (-h)
  let p : State := (s,S s)
  let q : State := (s,Sf s)
  let pr : State := (u,Sf u)
  have δ : ‖s-u‖≤Cs*h^3*ν := source z
  have d0 : ‖p-q‖≤E := by
    change max ‖s-s‖ |S s-Sf s|≤E
    rw [sub_self,norm_zero,max_eq_right (abs_nonneg _)]
    exact diff s
  have d1 : ‖q-pr‖≤L*(Cs*h^3*ν) :=
    (numerical_graph_lift_lip L1 sl s u).trans (mul_le_mul_of_nonneg_left δ L0)
  have pd : ‖p-pr‖≤(M+L*Cs)*h^2*ν := by
    have d := norm_add_le (p-q) (q-pr)
    rw [sub_add_sub_cancel] at d
    have e := add_le_add d0 d1
    have shrink := mul_le_mul_of_nonneg_right h1 (show 0≤L*Cs*h^2*ν by positivity)
    dsimp [E] at e
    nlinarith only [d,e,shrink]
  have transport : a pr*V u=normalTransport c refg h V z :=
    ambient_reference_weight_readback Hp hh Mb0 paths flow baseLip z
  have dv : |V s-V u|≤M*(Cs*h^3*ν) := (vl s u).trans (mul_le_mul_of_nonneg_left δ M0)
  have da : |a p-a pr|≤2*Mc*h*((M+L*Cs)*h^2*ν) :=
    (weight.2 p pr).trans (mul_le_mul_of_nonneg_left pd (by positivity))
  change |a p*V s-normalTransport c refg h V z|≤_
  rw [←transport,show a p*V s-a pr*V u=a p*(V s-V u)+(a p-a pr)*V u by ring]
  calc
    _≤|a p*(V s-V u)|+|(a p-a pr)*V u| := abs_add_le ..
    _=a p*|V s-V u|+|a p-a pr| * |V u| := by rw [abs_mul,abs_of_nonneg (weight.1 p).1,abs_mul]
    _≤1*(M*(Cs*h^3*ν))+(2*Mc*h*((M+L*Cs)*h^2*ν))*M :=
      add_le_add (mul_le_mul (a1 p) dv (abs_nonneg _) zero_le_one)
        (mul_le_mul da (vb u) (abs_nonneg _) (by positivity))
    _=_ := by unfold correctedWeightBudget Cs; ring

set_option maxHeartbeats 3300000 in
/-- Uniform actual corrected graph residual, evaluated at the
candidate's own numerical inverse source. The reference cubic
expansion is used only on the reference input; the missing
off-reference correction is controlled by the normal fibre jet
and the genuine ambient transport with inverse-source alignment. -/
theorem numerical_corrected_graph_residual {P : State→State} {Sf V R3 : Plane→ℝ}
    {σ : Plane→Plane} {w : Wing} {ν κ H K Kref γ h A B D Cr Cd M MR Mb Mc lam Cq : ℝ}
    {χ : Plane→ℝ} {sat : ℝ→ℝ} {g : State→ℝ→State} {refg : Plane→ℝ→Plane}
    (ν0 : 0≤ν) (ν1 : ν≤1) (Hp : 0<H) (hh : h∈Icc 0 H) (h1 : h≤1)
    (B0 : 0≤B) (D0 : 0≤D) (Cd0 : 0≤Cd) (M0 : 0≤M) (MR0 : 0≤MR)
    (Mb0 : 0≤Mb) (Mc0 : 0≤Mc) (lamp : 0<lam)
    (small : ν*h^2*M≤1) (ref : boundedJointJet 6 B Sf) (sfBound : ∀ z, |Sf z|≤A)
    (vjet : boundedJointJet 4 M V) (rjet : boundedJointJet 5 MR R3)
    (paths : ReferenceTimePaths w ν κ H Kref χ Sf refg)
    (flow : AmbientTimeData w ν κ H K γ χ Sf sat g refg)
    (normal : NormalResolventData w ν κ H Kref lam Mb Mc χ Sf refg)
    (right : Function.RightInverse σ (numericalGraphBase P (correctedReferenceGraph Sf V ν h)))
    (pj : ∀ p : State, |p.2|<A+2 →
      FiniteJetBound 1 (D*h) (fun q=>P q-q) p ∧
      FiniteJetBound 1 (ν*D*h) (fun q=>(P q).1-q.1) p)
    (dj : ∀ p∈normalStrip Sf,
      FiniteJetBound 1 (Cd*h^3) (fun q=>P q-g q h) p ∧
      FiniteJetBound 1 (ν*Cd*h^3) (fun q=>(P q).1-(g q h).1) p)
    (cubic : ∀ z, |relativeNormalOutput Sf P (z,Sf z)-ν*h^3*R3 (P (z,Sf z)).1|≤Cr*h^4*ν)
    (quad : ∀ z, |V z-normalTransport (completedNormalDamping w ν κ χ Sf) refg h V z-h*R3 z|≤Cq*h^2) :
    let S := correctedReferenceGraph Sf V ν h
    ∀ z, ‖σ z-refg z (-h)‖≤correctedSourceBudget (B+1) D Cd M*h^3*ν ∧
      |numericalGraphHeight P S σ z-S z|≤correctedResidualBudget B D Cd Cr M MR Mc Cq*h^4*ν := by
  let S := correctedReferenceGraph Sf V ν h
  let e := ν*h^2
  let E := e*M
  let L := B+1
  let c := completedNormalDamping w ν κ χ Sf
  let a := ambientNormalWeight c g h
  let F := fun p=>g p h
  let N := (1+3*B)*Cd
  let Cs := correctedSourceBudget L D Cd M
  let Cw := correctedWeightBudget L D Cd M Mc
  have h0 := hh.1
  have e0 : 0≤e := by positivity
  have L1 : 1≤L := by dsimp [L]; linarith
  have L0 : 0≤L := zero_le_one.trans L1
  have N0 : 0≤N := by unfold N; positivity
  have Cw0 : 0≤Cw := by unfold Cw correctedWeightBudget correctedSourceBudget; positivity
  have ⟨vb,vl⟩ := bounded_slope (by decide : (1:ℕ)≤4) vjet
  have rl := (bounded_slope (by decide : (1:ℕ)≤5) rjet).2
  have sl (z u : Plane) : |Sf z-Sf u|≤L*‖z-u‖ :=
    ((bounded_slope (by decide : (1:ℕ)≤6) ref).2 z u).trans
      (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _))
  obtain ⟨_,ss,_,diff⟩ := corrected_reference_graph_admissible ν0 small ref vjet
  have aligned := corrected_numerical_source_bounds ν0 Hp hh D0 L1 sfBound sl ss diff flow
    (normal.inverse h hh).1 right (fun p hp=>(pj p hp).2) (fun p ps=>(dj p ps).2)
  have baseLip (z u : Plane) : ‖completedGraphBase w ν χ Sf z-completedGraphBase w ν χ Sf u‖≤Mb*‖z-u‖ := by
    have l := (bounded_slope (by decide : (1:ℕ)≤5) normal.coeffBase).2 z u
    change ‖((completedBaseSpeed w ν χ Sf z-completedBaseSpeed w ν χ Sf u,0-0):Plane)‖≤_
    rw [sub_self,norm_prod_le_iff,Real.norm_eq_abs,norm_zero]
    exact ⟨l,by positivity⟩
  have align (z : Plane) : ‖σ z-refg z (-h)‖≤Cs*h^3*ν := by
    have νsq : ν^2≤ν := by nlinarith only [mul_le_mul_of_nonneg_right ν1 ν0]
    have b := mul_le_mul_of_nonneg_right νsq (show 0≤2*L*D*M*h^3 by positivity)
    have zbd := (aligned z).2
    change ‖σ z-refg z (-h)‖≤2*L*(D*M+Cd)*h^3*ν
    nlinarith only [zbd,b]
  have trans := corrected_weighted_transport_error ν0 Hp hh h1 D0 Cd0 M0 Mc0 lamp.le L1 Mb0
    sl diff vb vl paths flow baseLip normal.coeffNormal normal.damping align
  have defj := ambient_relative_normal_defect_jets B0 ν1 Hp hh Cd0 ref sfBound flow.short
    (fun p hp=>(pj p hp).1) dj
  change ∀ z, ‖σ z-refg z (-h)‖≤Cs*h^3*ν ∧
    |numericalGraphHeight P S σ z-S z|≤correctedResidualBudget B D Cd Cr M MR Mc Cq*h^4*ν
  intro z
  refine ⟨align z,?_⟩
  let s := σ z
  let p : State := (s,S s)
  let q : State := (s,Sf s)
  let y := (P q).1
  let δ := relativeNormalDefect Sf P F
  have target : (P p).1=z := right z
  have qs : q∈normalStrip Sf := by change |Sf s-Sf s|≤1; simp
  have eqN : relativeNormalOutput Sf F p=a p*(e*V s) := by
    have e' := (flow.normal p (ss s) h hh).1
    change relativeNormalOutput Sf F p=a p*(S s-Sf s) at e'
    rw [show S s-Sf s=e*V s by dsimp [S,correctedReferenceGraph,e]; ring] at e'
    exact e'
  have eq0 : relativeNormalOutput Sf F q=0 := by
    have e' := (flow.normal q qs h hh).1
    change relativeNormalOutput Sf F q=a q*(Sf s-Sf s) at e'
    rw [sub_self,mul_zero] at e'
    exact e'
  have fbd : |δ p-δ q|≤N*M*h^4*ν := by
    have b := normal_defect_fibre_lip defj s (S s) (Sf s) (ss s) qs
    have b' := b.trans (mul_le_mul_of_nonneg_left (diff s) (show 0≤N*h^3 by positivity))
    change |δ p-δ q|≤N*h^3*(ν*h^2*M) at b'
    have shrink := mul_le_mul_of_nonneg_right h1 (show 0≤N*M*h^4*ν by positivity)
    nlinarith only [b',shrink]
  have refbd : |relativeNormalOutput Sf P q-ν*h^3*R3 y|≤Cr*h^4*ν := cubic s
  have ybd : ‖y-z‖≤D*M*h := by
    have bd := (aligned z).1
    have e1 : h^2≤1 := pow_le_one₀ h0 h1
    have e2 : ν^2≤1 := pow_le_one₀ ν0 ν1
    have e3 := mul_le_mul e1 e2 (sq_nonneg ν) zero_le_one
    have b := mul_le_mul_of_nonneg_right e3 (show 0≤D*M*h by positivity)
    nlinarith only [bd,b]
  have rbd : |ν*h^3*(R3 y-R3 z)|≤MR*D*M*h^4*ν := by
    rw [abs_mul,abs_of_nonneg (show 0≤ν*h^3 by positivity)]
    exact (mul_le_mul_of_nonneg_left
      ((rl y z).trans (mul_le_mul_of_nonneg_left ybd MR0)) (by positivity)).trans_eq (by ring)
  have wbd : |e*(a p*V s-normalTransport c refg h V z)|≤Cw*h^4*ν := by
    rw [abs_mul,abs_of_nonneg e0]
    have b := mul_le_mul_of_nonneg_left (trans z) e0
    have shrink : h*ν≤1 := (mul_le_mul h1 ν1 ν0 zero_le_one).trans_eq (one_mul 1)
    have t := mul_le_mul_of_nonneg_right shrink (show 0≤Cw*h^4*ν by positivity)
    dsimp [e] at b
    nlinarith only [b,t]
  have qbd : |e*(normalTransport c refg h V z-V z+h*R3 z)|≤Cq*h^4*ν := by
    rw [show normalTransport c refg h V z-V z+h*R3 z=-(V z-normalTransport c refg h V z-h*R3 z) by ring,
      abs_mul,abs_of_nonneg e0,abs_neg]
    exact (mul_le_mul_of_nonneg_left (quad z) e0).trans_eq (by dsimp [e]; ring)
  have read : numericalGraphHeight P S σ z-S z=relativeNormalOutput Sf P p-e*V z := by
    unfold numericalGraphHeight relativeNormalOutput
    change (P p).2-(Sf z+e*V z)=(P p).2-Sf (P p).1-e*V z
    rw [target]
    ring
  have outputEq : relativeNormalOutput Sf P p=δ p-δ q+relativeNormalOutput Sf P q+a p*(e*V s) := by
    dsimp [δ,relativeNormalDefect]
    rw [eqN,eq0]
    ring
  rw [read,outputEq]
  rw [show δ p-δ q+relativeNormalOutput Sf P q+a p*(e*V s)-e*V z=
    (((δ p-δ q)+(relativeNormalOutput Sf P q-ν*h^3*R3 y))+
      ν*h^3*(R3 y-R3 z))+e*(a p*V s-normalTransport c refg h V z)+
        e*(normalTransport c refg h V z-V z+h*R3 z) by dsimp [e]; ring]
  refine ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add fbd refbd)) rbd)) wbd)) qbd)).trans_eq ?_
  unfold correctedResidualBudget N Cw L
  ring

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
