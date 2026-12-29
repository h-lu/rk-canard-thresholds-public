module
public import RKPilot.GeneralTableau.MatchedCommonNumericalTangent

/-! A local differentiability argument for the actual invariant
Lipschitz graph. Only the derivative at the source point is used in
the secant remainder, so the graph need not initially be C¹. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow BoundedContinuousFunction
open scoped Topology ContDiff BigOperators NNReal BoundedContinuousFunction
noncomputable section

set_option maxHeartbeats 2200000 in
/-- The actual graph secant minus its candidate tangent has a
one-step local error bound. The coefficient is the vertical column
of the numerical derivative after subtracting the target plane. -/
theorem numerical_tangent_transport_error {P : State→State} {S : Plane→ℝ}
    {H : Plane→Plane→L[ℝ] ℝ} {k m ℓ : ℝ} (l1 : 1≤ℓ)
    (slope : ∀ z u, |S z-S u|≤ℓ*‖z-u‖) (bound : ∀ z, ‖H z‖≤ℓ)
    (fixed : ∀ z, (P (z,S z)).2=S (P (z,S z)).1)
    (compat : numericalInvariantTangent P S H)
    (reg : ∀ z, DifferentiableAt ℝ P (z,S z))
    (bcol : ∀ z, ‖(verticalColumn P (z,S z)).1‖≤k)
    (vcol : ∀ z, |(verticalColumn P (z,S z)).2|≤m)
    (z : Plane) {ε : ℝ} (εp : 0<ε) :
    ∀ᶠ u in 𝓝 z,
      |S (numericalGraphBase P S u)-S (numericalGraphBase P S z)-
        H (numericalGraphBase P S z) (numericalGraphBase P S u-numericalGraphBase P S z)|≤
        (m+ℓ*k)*|S u-S z-H z (u-z)|+ε*‖u-z‖ := by
  let y := numericalGraphBase P S z
  let p : State := (z,S z)
  let lift := fun u : Plane=>(u,S u)
  let X := fderiv ℝ (fun q=>(P q).1) p
  let Y := fderiv ℝ (fun q=>(P q).2) p
  let L := Y-(H y).comp X
  let residual := fun q : State=>(P q).2-H y (P q).1
  have dx : HasFDerivAt (fun q=>(P q).1) X p := (reg z).fst.hasFDerivAt
  have dy : HasFDerivAt (fun q=>(P q).2) Y p := (reg z).snd.hasFDerivAt
  have df : HasFDerivAt residual L p := dy.fun_sub ((H y).hasFDerivAt.comp p dx)
  have kill : L.comp (graphPlane (H z))=0 := by
    dsimp [L]
    rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_assoc]
    exact sub_eq_zero.mpr (compat z)
  have vx : X verticalUnit=(verticalColumn P p).1 := by
    dsimp [X]
    rw [(reg z).hasFDerivAt.fst.fderiv]
    rfl
  have vy : Y verticalUnit=(verticalColumn P p).2 := by
    dsimp [Y]
    rw [(reg z).hasFDerivAt.snd.fderiv]
    rfl
  have l0 : 0≤ℓ := zero_le_one.trans l1
  have vb : |L verticalUnit|≤m+ℓ*k := by
    change |Y verticalUnit-H y (X verticalUnit)|≤_
    rw [vx,vy]
    exact (abs_sub ..).trans (add_le_add (vcol z)
      (((H y).le_of_opNorm_le (bound y) _).trans (mul_le_mul_of_nonneg_left (bcol z) l0)))
  have liftLip : LipschitzWith ⟨ℓ,l0⟩ lift := LipschitzWith.of_dist_le_mul fun u v=>by
    rw [dist_eq_norm,dist_eq_norm]
    exact numerical_graph_lift_lip l1 slope u v
  have rem := Asymptotics.isLittleO_iff.mp df.isLittleO (div_pos εp (zero_lt_one.trans_le l1))
  have near := liftLip.continuous.continuousAt (x:=z).tendsto.eventually rem
  filter_upwards [near] with u hu
  have decomp :
      lift u-p=graphPlane (H z) (u-z)+(S u-S z-H z (u-z)) • verticalUnit := by
    apply Prod.ext
    · change u-z=(u-z)+(S u-S z-H z (u-z)) • (0:Plane)
      rw [smul_zero,add_zero]
    · change S u-S z=H z (u-z)+(S u-S z-H z (u-z))*1
      ring
  have killed : L (graphPlane (H z) (u-z))=0 :=
    congrArg (fun M : Plane→L[ℝ] ℝ=>M (u-z)) kill
  have linear : |L (lift u-p)|≤(m+ℓ*k)*|S u-S z-H z (u-z)| := by
    rw [decomp,map_add,killed,zero_add,map_smul,smul_eq_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left vb (abs_nonneg _)).trans_eq (mul_comm _ _)
  have remainder : |residual (lift u)-residual p-L (lift u-p)|≤ε*‖u-z‖ := by
    calc
      _≤(ε/ℓ)*‖lift u-p‖ := by simpa only [Real.norm_eq_abs] using hu
      _≤(ε/ℓ)*(ℓ*‖u-z‖) := mul_le_mul_of_nonneg_left
        (numerical_graph_lift_lip l1 slope u z) (by positivity)
      _=_ := by field_simp
  have eq : residual (lift u)-residual p=
      S (numericalGraphBase P S u)-S (numericalGraphBase P S z)-
        H (numericalGraphBase P S z) (numericalGraphBase P S u-numericalGraphBase P S z) := by
    dsimp [residual,lift,p,y,numericalGraphBase]
    rw [map_sub,fixed u,fixed z]
    abel
  rw [←eq]
  have tr := abs_add_le (residual (lift u)-residual p-L (lift u-p)) (L (lift u-p))
  rw [sub_add_cancel] at tr
  exact tr.trans ((add_le_add remainder linear).trans_eq (add_comm _ _))

set_option maxHeartbeats 2200000 in
/-- Pull back the local remainders through finitely many actual
numerical predecessors. The depth is chosen before the target
neighborhood. A gap relative to the *sharp* base expansion is
essential; the coarse inverse Lipschitz constant 2 would not close. -/
theorem numerical_hasFDerivAt_of_invariantTangent {P : State→State} {S : Plane→ℝ}
    {H : Plane→Plane→L[ℝ] ℝ} {σ : Plane→Plane} {k m ℓ β : ℝ}
    (l1 : 1≤ℓ) (k0 : 0≤k) (m0 : 0≤m) (gap : m+ℓ*k<β)
    (slope : ∀ z u, |S z-S u|≤ℓ*‖z-u‖) (bound : ∀ z, ‖H z‖≤ℓ)
    (fixed : ∀ z, (P (z,S z)).2=S (P (z,S z)).1)
    (compat : numericalInvariantTangent P S H)
    (reg : ∀ z, DifferentiableAt ℝ P (z,S z))
    (bcol : ∀ z, ‖(verticalColumn P (z,S z)).1‖≤k)
    (vcol : ∀ z, |(verticalColumn P (z,S z)).2|≤m)
    (ic : Continuous σ) (left : Function.LeftInverse σ (numericalGraphBase P S))
    (right : Function.RightInverse σ (numericalGraphBase P S))
    (lower : ∀ z u, β*‖σ z-σ u‖≤‖z-u‖) :
    ∀ z, HasFDerivAt S (H z) z := by
  let N := m+ℓ*k
  let T := numericalGraphBase P S
  have lp : 0≤ℓ := zero_le_one.trans l1
  have np : 0≤N := add_nonneg m0 (mul_nonneg lp k0)
  have bp : 0<β := np.trans_lt gap
  let q := (1+N/β)/2
  have q0 : 0<q := by dsimp [q]; positivity
  have q1 : q<1 := by
    have := (div_lt_one bp).mpr gap
    dsimp [q]; linarith
  have slack : 0<q*β-N := by
    dsimp [q]
    nlinarith only [div_mul_cancel₀ N bp.ne',gap]
  let error := fun z t=>|S t-S z-H z (t-z)|
  let near := fun M : ℝ=>∀ z, ∀ᶠ t in 𝓝 z, error z t≤M*‖t-z‖
  have improve {M : ℝ} (pos : 0<M) (old : near M) : near (q*M) := by
    intro y
    let z := σ y
    have ey : T z=y := right y
    have step := numerical_tangent_transport_error l1 slope bound fixed compat reg bcol vcol z
      (mul_pos slack pos)
    have localBound : ∀ᶠ x in 𝓝 z, error (T z) (T x)≤q*M*‖T x-T z‖ := by
      filter_upwards [step,old z] with x hx hs
      have low : β*‖x-z‖≤‖T x-T z‖ := by
        have e := lower (T x) (T z)
        change β*‖σ (numericalGraphBase P S x)-σ (numericalGraphBase P S z)‖≤_ at e
        rwa [left x,left z] at e
      calc
        error (T z) (T x)≤N*error z x+(q*β-N)*M*‖x-z‖ := hx
        _≤N*(M*‖x-z‖)+(q*β-N)*M*‖x-z‖ := by gcongr
        _=q*M*(β*‖x-z‖) := by ring
        _≤_ := mul_le_mul_of_nonneg_left low (mul_nonneg q0.le pos.le)
    have pulled := ic.continuousAt (x:=y).tendsto.eventually localBound
    filter_upwards [pulled] with t ht
    change error (T z) (T (σ t))≤q*M*‖T (σ t)-T z‖ at ht
    simpa only [ey,show ∀ v, T (σ v)=v from right] using ht
  let M := 1+2*ℓ
  have pos : 0<M := by dsimp [M]; positivity
  have init : near M := by
    intro z
    apply Eventually.of_forall
    intro t
    exact (abs_sub ..).trans ((add_le_add (slope t z) ((H z).le_of_opNorm_le (bound z) (t-z))).trans
      (by dsimp [M]; linarith only [norm_nonneg (t-z)]))
  have iter (n : ℕ) : near (q^n*M) := by
    induction n with
    | zero => simpa only [pow_zero,one_mul] using init
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact improve (mul_pos (pow_pos q0 n) pos) ih
  intro z
  apply HasFDerivAt.of_isLittleO
  apply Asymptotics.isLittleO_iff.mpr
  intro ε εp
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos εp pos) q1
  have h := (lt_div_iff₀ pos).mp hn
  filter_upwards [iter n z] with t ht using ht.trans (mul_le_mul_of_nonneg_right h.le (norm_nonneg _))

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
