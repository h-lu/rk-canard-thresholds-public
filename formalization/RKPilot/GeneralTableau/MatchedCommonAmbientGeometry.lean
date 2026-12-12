module
public import RKPilot.GeneralTableau.MatchedCommonAmbientPaths
public import RKPilot.GeneralTableau.MatchedCommonAmbientStages

/-! A common off-reference physical sampling domain. The extra room
is inside the accepted stage region; it does not alter its radius.
The actual ambient paths on the defect support lift to the original
physical flow on both oriented wings. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open scoped Topology ContDiff BigOperators
noncomputable section

def ambientSample (U : Uniform) (A : ℝ) : Set State :=
  {p | |p.1.1|<9*U.δ/4 ∧ p.1.2∈Ioo (U.Llo-2) (U.Lhi+2) ∧ |p.2|<A+2}

theorem ambient_sample_open (U : Uniform) (A : ℝ) : IsOpen (ambientSample U A) := by
  have x : Continuous (fun p : State=>|p.1.1|) := by fun_prop
  have L : Continuous (fun p : State=>p.1.2) := by fun_prop
  have v : Continuous (fun p : State=>|p.2|) := by fun_prop
  exact (isOpen_lt x continuous_const).inter ((isOpen_Ioo.preimage L).inter (isOpen_lt v continuous_const))

def defectClosedBase (U : Uniform) (m : ℝ) : Set Plane :=
  Icc (-(2*U.δ+2*m)) (2*U.δ+2*m) ×ˢ Icc (U.Llo-1) (U.Lhi+1)

theorem defect_closed_support {U : Uniform} {w : Wing} {m : ℝ} (buf : CompletionBuffer U w m) :
    ∀ z, buf.χ₀ z≠0 → z∈defectClosedBase U m :=
  fun z hz=>⟨abs_le.mp (buf.support₀ z hz).1,(buf.support₀ z hz).2⟩

theorem defect_base_in_sample {U : Uniform} {m A : ℝ} (valid : U.valid) (ms : m≤U.δ/512)
    {p : State} (hz : p.1∈defectClosedBase U m) (hv : |p.2|<A+2) :
    p∈ambientSample U A := by
  change |p.1.1|<9*U.δ/4 ∧ p.1.2∈Ioo (U.Llo-2) (U.Lhi+2) ∧ |p.2|<A+2
  exact ⟨by linarith only [abs_le.mpr hz.1,ms,valid.1],
    ⟨by linarith only [hz.2.1],by linarith only [hz.2.2]⟩,hv⟩

/-- Uniform physical input room on a slightly larger box, using
only the original critical collar and graph-region margin. -/
theorem ambient_physical_room {δ d A ν : ℝ} (dp : 0<d) (δp : 0<δ) (ν0 : 0≤ν)
    (criticalRoom : ‖((2*δ,(2*δ)^2):Plane)‖<d/2) (vroom : ν*(A+2)≤d/16) :
    ∀ x v, |x|≤9*δ/4 → |v|≤A+2 → ‖((x,x^2+ν*v):Plane)‖≤3*d/4 := by
  have x0 := (norm_fst_le ((2*δ,(2*δ)^2):Plane)).trans_lt criticalRoom
  have y0 := (norm_snd_le ((2*δ,(2*δ)^2):Plane)).trans_lt criticalRoom
  rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0<2*δ)] at x0
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (2*δ))] at y0
  intro x v hx hv
  have xb : |x|≤(9/8)*(2*δ) := hx.trans_eq (by ring)
  have xs := pow_le_pow_left₀ (abs_nonneg _) xb 2
  rw [sq_abs] at xs
  have yb := mul_le_mul_of_nonneg_left hv ν0
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  change |x|≤3*d/4 ∧ |x^2+ν*v|≤3*d/4
  refine ⟨by linarith only [x0,xb,dp],?_⟩
  have b := abs_add_le (x^2) (ν*v)
  rw [abs_of_nonneg (sq_nonneg x),abs_mul,abs_of_nonneg ν0] at b
  nlinarith only [b,xs,y0,yb,vroom,dp]

/-- Actual ambient paths in the defect sampling tube lift to the
physical ODE, with the original detuning and original chart. -/
theorem ambient_local_physical_path {ρ : Radii} {U : Uniform} {w : Wing} {m ν κ H K γ A : ℝ}
    {φ : ℝ→ℝ} {buf : CompletionBuffer U w m} {Sf : Plane→ℝ} {sat : ℝ→ℝ}
    {g : State→ℝ→State} {refg : Plane→ℝ→Plane} {d : ℝ}
    (valid : U.valid) (ms : m≤U.δ/512) (Hp : 0<H) (K0 : 0≤K)
    (νp : 0<ν) (ν1 : ν≤1)
    (small : 8*H*K≤1) (move : 2*H*K≤min m (1/32:ℝ))
    (curve : ∀ x, |x|≤3*U.δ → φ x=x^2)
    (strip : ∀ z, |Sf z|≤A)
    (room : ∀ x v, |x|≤9*U.δ/4 → |v|≤A+2 → ‖((x,x^2+ν*v):Plane)‖≤3*d/4)
    (flow : AmbientTimeData w ν κ H K γ buf.χ₁ Sf sat g refg)
    (p : State) (ps : p∈normalStrip Sf) (nz : buf.χ₀ p.1≠0) :
    ∃ y : ℝ→Plane, y 0=chartInput φ ν p.2 p.1 ∧
      (∀ t∈Icc (-(2*H)) (2*H), ‖y t‖≤3*d/4 ∧
        HasDerivAt y (vector (canonicalDatum ρ) ν (ν*p.1.2) (y t)) t) ∧
      ∀ h∈Icc (-(2*H)) (2*H), dividedEndpoint φ ν p.1 (y (w.sign*h))=g p h := by
  have sg : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  have sq : w.sign^2=1 := by cases w <;> norm_num [Wing.sign]
  let I := Icc (-(2*H)) (2*H)
  have zero : (0:ℝ)∈I := ⟨by linarith,by linarith⟩
  have signed (t : ℝ) (ht : t∈I) : w.sign*t∈I := by
    apply abs_le.mp
    rw [abs_mul,sg,one_mul]
    exact abs_le.mpr ht
  have support := buf.support₀ p.1 nz
  have travel (t : ℝ) (ht : t∈I) :
      ‖(g p t).1-p.1‖≤min m (1/32:ℝ) := by
    have b := flow.baseTravel p t ht
    have h := mul_le_mul_of_nonneg_right ν1 (mul_nonneg K0 (abs_nonneg t))
    have e := mul_le_mul_of_nonneg_left (abs_le.mpr ht) K0
    nlinarith only [b,h,e,move]
  have one (t : ℝ) (ht : t∈I) : buf.χ₁ (g p t).1=1 := buf.buffer _ nz _ (travel t ht)
  have xbd (t : ℝ) (ht : t∈I) : |(g p t).1.1|≤9*U.δ/4 := by
    have b := (norm_fst_le ((g p t).1-p.1)).trans ((travel t ht).trans (min_le_left ..))
    change |(g p t).1.1-p.1.1|≤m at b
    have e := abs_add_le ((g p t).1.1-p.1.1) p.1.1
    rw [sub_add_cancel] at e
    linarith only [b,e,support.1,valid.1,ms]
  have vbd (t : ℝ) (ht : t∈I) : |(g p t).2|≤A+2 := by
    have b := (norm_snd_le (g p t-p)).trans (flow.short.travel p t ht)
    change |(g p t).2-p.2|≤K*|t| at b
    have pbound : |p.2|≤A+1 := by
      have e := abs_add_le (p.2-Sf p.1) (Sf p.1)
      rw [sub_add_cancel] at e
      have h : |p.2-Sf p.1|≤1 := ps
      linarith only [e,h,strip p.1]
    have e := abs_add_le ((g p t).2-p.2) p.2
    rw [sub_add_cancel] at e
    nlinarith only [b,e,pbound,mul_le_mul_of_nonneg_left (abs_le.mpr ht) K0,small]
  let y := fun t : ℝ =>
    let a := g p (w.sign*t)
    (a.1.1,a.1.1^2+ν*a.2)
  refine ⟨y,?_,?_,?_⟩
  · have φ0 : φ p.1.1=p.1.1^2 := curve _ (by linarith only [support.1,ms,valid.1])
    simp [y,flow.short.initial,chartInput,liftHeight,φ0]
  · intro t ht
    have st := signed t ht
    let q := g p (w.sign*t)
    refine ⟨room _ _ (xbd _ st) (vbd _ st),?_⟩
    have a := flow.exactRate p ps (w.sign*t) st
    have a' : HasDerivAt (g p) (((-ν*w.sign*q.2,0):Plane),
        w.sign*(q.1.1-ν*q.1.2+2*q.1.1*q.2)) (w.sign*t) := by
      change HasDerivAt (g p) (dividedAmbientRate w ν κ buf.χ₁ Sf q) (w.sign*t) at a
      rw [show dividedAmbientRate w ν κ buf.χ₁ Sf q =
        (((-ν*w.sign*q.2,0):Plane),w.sign*(q.1.1-ν*q.1.2+2*q.1.1*q.2)) by
        unfold dividedAmbientRate canonicalCompletedField
        rw [show buf.χ₁ q.1=1 from one _ st]
        apply Prod.ext
        · apply Prod.ext
          · dsimp; ring
          · rfl
        · dsimp; ring] at a
      exact a
    have xx := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane ℝ)).hasFDerivAt.comp_hasDerivAt _ a'
    have vx := (ContinuousLinearMap.snd ℝ Plane ℝ).hasFDerivAt.comp_hasDerivAt _ a'
    have dx : HasDerivAt (fun u : ℝ=>(g p (w.sign*u)).1.1) (-ν*q.2) t := by
      have e := xx.comp t ((hasDerivAt_id t).const_mul w.sign)
      convert e using 1
      · rfl
      · cases w <;> simp [Wing.sign]
    have dv : HasDerivAt (fun u : ℝ=>(g p (w.sign*u)).2)
        (q.1.1-ν*q.1.2+2*q.1.1*q.2) t := by
      have e := vx.comp t ((hasDerivAt_id t).const_mul w.sign)
      convert e using 1
      · rfl
      · cases w <;> simp [Wing.sign]
    have yd := dx.prodMk ((dx.fun_pow 2).add (dv.const_mul ν))
    rw [canonical_vector]
    apply yd.congr_deriv
    have l : q.1.2=p.1.2 := flow.frozen p _ st
    change (_,_)=_
    apply Prod.ext
    · dsimp [y,q]; ring
    · dsimp only
      rw [←l]
      dsimp [y,q]
      ring
  · intro h hh
    have τ : w.sign*(w.sign*h)=h := by rw [←mul_assoc,←pow_two,sq,one_mul]
    unfold y dividedEndpoint dividedHeight
    rw [τ,curve _ (by linarith only [xbd h hh,valid.1])]
    apply Prod.ext
    · exact Prod.ext rfl (flow.frozen p h hh).symm
    · dsimp; field_simp [νp.ne']; ring

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
