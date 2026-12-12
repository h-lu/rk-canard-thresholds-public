module
public import RKPilot.GeneralTableau.MatchedCollarResponseConsistency
public import RKPilot.GeneralTableau.MatchedCollarFirstResponseTrace

/-! Identify the transport response with the actual admitted numerical
graph, not a graph of a separately constructed map. The trial residual
is compared at its own displaced base by the retained actual contraction
gap. Only the fixed-detuning slice is required. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.MatchedCollar
open Set Filter Metric Physical ReferenceJets AdmissionJets BridgeDetuning
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The candidate may be just outside the invariant height strip;
the normal taper is still exactly one in the original quarter buffer. -/
theorem literal_response_trial_residual {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ}
    {φ : ℝ→ℝ} {U : Uniform} {w : Wing} {d ν h A κ C : ℝ}
    {a1 : 1≤A} {χ Q : Plane→ℝ} {E : ℝ→Plane≃ₜ Plane}
    {P : Plane→ℝ→ℝ} {D : (Plane × ℝ)≃ₜ (Plane × ℝ)}
    (chart : coupledChart T J φ U w d ν h A κ C a1 χ E P D)
    (z : Plane) (band : |Q z|≤A+1/4) :
    P z (Q z)-Q (E (Q z) z)=completedGraphResidual T J φ w d ν κ χ Q z h := by
  have taper : normalTaper A a1 (Q z)=1 :=
    (normalTaper A a1).one_of_mem_closedBall (by
      rw [mem_closedBall,Real.dist_eq,sub_zero]; exact band)
  rw [chart.fixed.cutoff,taper,one_mul,(chart.normal_formula z).1 _ band]
  unfold completedGraphResidual
  ring

/-- Compare against the actual invariant graph on its entire detuning-zero
slice, using its actual normal contraction and the candidate base
image. No slope bound of the trial by the original cone is presumed. -/
theorem transition_slice_trial_comparison {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ}
    {φ : ℝ→ℝ} {U : Uniform} {w : Wing} {d r h ℓ ε : ℝ}
    {c : TransitionCompletion U} {S Q : Plane→ℝ} {e : Plane≃ₜ Plane}
    (hp : 0<h) (_ep : 0≤ε)
    (actual : TransitionCollar T J φ U w d r h ℓ c S e)
    (cont : Continuous Q)
    (trial : ∀ x : ℝ, |Q (x,0)|≤c.strip+1/4 ∧
      |completedGraphResidual T J φ w d (r^2) c.κ (c.χ w) Q (x,0) h|≤ε*h^2) :
    ∀ x : ℝ, |S (x,0)-Q (x,0)|≤(2*ε/c.κ)*h := by
  obtain ⟨C,M,B₀,B₂,Q₀,E,P,D,act,_⟩ := actual
  let z := fun x : ℝ => (x,(0:ℝ))
  let back := fun x : ℝ => (E (Q (z x)) (z x)).1
  have zp (x : ℝ) : E (Q (z x)) (z x)=z (back x) := by
    apply Prod.ext
    · rfl
    · simp [act.location.chart.fixed.cutoff,z]
  have bcont : Continuous back := by
    have contZ : Continuous z := continuous_id.prodMk continuous_const
    have con : Continuous (fun x => D (z x,Q (z x))) :=
      D.continuous.comp (contZ.prodMk (cont.comp contZ))
    have eq : back=(fun x => (D (z x,Q (z x))).1.1) := by
      funext x; rw [act.location.chart.forward]
    rw [eq]
    exact con.fst.fst
  have identity (x : ℝ) (hx : 5*U.δ/2 < |x|) : back x=x := by
    have van : c.χ w (x,0)=0 := by
      by_contra ne
      exact (not_le.mpr hx) ((c.cut w).support _ ne).1.1
    unfold back z
    rw [act.location.chart.fixed.cutoff,van]
    simp
  have surj : Function.Surjective back := by
    intro y
    let l := min y (-(5*U.δ/2))-1
    let u := max y (5*U.δ/2)+1
    have ly : l<y := by dsimp [l]; linarith only [min_le_left y (-(5*U.δ/2))]
    have yu : y<u := by dsimp [u]; linarith only [le_max_left y (5*U.δ/2)]
    have bl : back l=l := identity l (by
      have a := neg_abs_le l
      dsimp [l] at a ⊢
      linarith only [a,min_le_right y (-(5*U.δ/2))])
    have bu : back u=u := identity u (by
      have a := le_abs_self u
      dsimp [u] at a ⊢
      linarith only [a,le_max_right y (5*U.δ/2)])
    have mem : y∈Icc (back l) (back u) := by rw [bl,bu]; exact ⟨ly.le,yu.le⟩
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (ly.trans yu).le bcont.continuousOn mem
    exact ⟨x,hx⟩
  have img : imageGraph P S e=S := by
    funext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [imageGraph_at,act.location.step.inverse.forward]
    exact (act.location.invariant.2.1 x).symm
  let N := (1-c.κ*h)+ℓ*(C*h*r^2)
  have N0 : 0≤N := by
    have b := act.location.step.vertical ((0,0):Plane) (S (0,0)+1)
    rw [img,add_sub_cancel_left,abs_one,mul_one] at b
    exact (abs_nonneg _).trans b
  have recur (x : ℝ) :
      |S (z (back x))-Q (z (back x))|≤N*|S (z x)-Q (z x)|+ε*h^2 := by
    have b := act.location.step.vertical (z x) (Q (z x))
    rw [img,zp x,abs_sub_comm (Q (z x))] at b
    have re := (trial x).2
    change |completedGraphResidual T J φ w d (r^2) c.κ (c.χ w) Q (z x) h|≤ε*h^2 at re
    rw [← literal_response_trial_residual act.location.chart (z x) (trial x).1,zp x] at re
    have hbound := (abs_sub_le (S (z (back x))) (P (z x) (Q (z x))) (Q (z (back x))))
    rw [abs_sub_comm (S (z (back x))) (P (z x) (Q (z x)))] at hbound
    exact hbound.trans (add_le_add b re)
  let W := ⨆ x : ℝ, |S (z x)-Q (z x)|
  have bdd : BddAbove (Set.range (fun x : ℝ => |S (z x)-Q (z x)|)) := by
    refine ⟨2*c.strip+1/4,?_⟩
    rintro _ ⟨x,rfl⟩
    exact (abs_sub ..).trans (by linarith only [act.location.invariant.1 (z x),(trial x).1])
  have point (x : ℝ) : |S (z x)-Q (z x)|≤W := le_ciSup bdd x
  have W0 : 0≤W := (abs_nonneg _).trans (point 0)
  have close : W≤N*W+ε*h^2 := by
    apply ciSup_le
    intro y
    obtain ⟨x,rfl⟩ := surj y
    exact (recur x).trans (add_le_add (mul_le_mul_of_nonneg_left (point x) N0) le_rfl)
  have gap : c.κ*h/2≤1-N := act.location.gap
  have b : (c.κ*h/2)*W≤ε*h^2 := by
    have a := mul_le_mul_of_nonneg_right gap W0
    nlinarith only [a,close]
  have bound : W≤(2*ε/c.κ)*h := by
    apply (le_of_mul_le_mul_left _ (half_pos (mul_pos c.κ_pos hp)))
    calc (c.κ*h/2)*W ≤ ε*h^2 := b
         _ = (c.κ*h/2)*((2*ε/c.κ)*h) := by field_simp [c.κ_pos.ne']
  exact fun x => (point x).trans bound

/-- The bounded response is the actual first variation of every graph
of this retained completion, at fixed positive radius and fixed
tableau. Uniformity is over the entire L=0 slice and all actual
invariant chart witnesses at each sufficiently small positive step. -/
theorem canonical_actual_first_response {ρ : Radii} {n : ℕ} {T : Table n} {w : Wing}
    {φ : ℝ→ℝ} {Sf V : Plane→ℝ} {U : Uniform} {r d ℓ B C : ℝ}
    {c : TransitionCompletion U}
    (valid : U.valid) (rp : 0<r) (C0 : 0≤C)
    (ord : orderTwo T) (parabola : ∀ t, |t|≤3*U.δ → φ t=t^2)
    (room : ∀ x v, |x|≤5*U.δ/2 → |v|≤c.strip+1 → ‖chartInput φ (r^2) v (x,0)‖<d)
    (sf : boundedJointJet 6 B Sf) (vr : boundedJointJet 4 C V)
    (strip : ∀ z, |Sf z|≤c.strip) (exterior : ∀ z, c.χ w z=0 → Sf z=0)
    (tangent : ∀ x, responseDamping w (r^2) c.κ (c.χ w) Sf (x,0)*Sf (x,0)=c.χ w (x,0)*w.sign*x)
    (pde : ∀ z, responseBase w (r^2) (c.χ w) Sf z*axisPartial (1,0) V z+
      responseDamping w (r^2) c.κ (c.χ w) Sf z*V z=responseForcing w (r^2) (c.χ w) Sf z) :
    ∀ ε>0, ∃ H>0, ∀ h∈Ioc 0 H, ∀ S e,
      TransitionCollar T (canonicalDatum ρ) φ U w d r h ℓ c S e →
      ∀ x : ℝ, |(S (x,0)-Sf (x,0))/h-V (x,0)|≤ε := by
  intro ε ep
  obtain ⟨H,Hp,res⟩ := canonical_response_trial_residual (T:=T) valid (c.cut w)
    (sq_pos_of_pos rp) c.κ_pos C0 ord parabola room sf vr strip exterior tangent pde
    (c.κ*ε/2) (half_pos (mul_pos c.κ_pos ep))
  refine ⟨H,Hp,fun h hh S e act x => ?_⟩
  have co : Continuous (responseTrial Sf V h) :=
    sf.1.continuous.add (continuous_const.mul vr.1.continuous)
  have b := transition_slice_trial_comparison hh.1
    (half_pos (mul_pos c.κ_pos ep)).le act co (res h hh) x
  have bd : |S (x,0)-(Sf (x,0)+h*V (x,0))|≤ε*h := by
    rw [show 2*(c.κ*ε/2)/c.κ=ε by field_simp [c.κ_pos.ne']] at b
    exact b
  rw [show (S (x,0)-Sf (x,0))/h-V (x,0)=(S (x,0)-(Sf (x,0)+h*V (x,0)))/h by
    field_simp [hh.1.ne']; ring,abs_div,abs_of_pos hh.1]
  exact (div_le_iff₀ hh.1).mpr bd

end
end RKPilot.SmallStep.CompactFold.MatchedCollar
