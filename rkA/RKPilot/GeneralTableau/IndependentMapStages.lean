module
public import RKPilot.GeneralTableau.IndependentFlowShield
import all RKPilot.GeneralTableau.StageMap
import all RKPilot.GeneralTableau.Collar

/-! Bounds read from mapOK for an independently admitted RK wing.
The stage arguments never assume positivity of the tableau weights.
An inverse branch is taken from the given selection, not from a
chosen phase of the parent's graph. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.IndependentWings
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit BridgeDetuning FlowLimit NumericRoot
open ActualGluedWingReadback
noncomputable section

def admittedFastBudget (U : Uniform) (K : ℝ) : ℝ := 2*(U.driftHi+K)

/-- Independent step tests for the arbitrary-map comparison; no
inverse power of r occurs. -/
structure AdmissionStepSmall (U : Uniform) (B K h : ℝ) : Prop where
  positive : 0 < h
  upper : h ≤ 1
  contraction : h*B*K ≤ 1/2
  consistency : 2*B^2*K*h ≤ 1/2
  drift : 2*B^2*K*h*(admittedFastBudget U K+K) ≤ U.driftLo/4
  horizontal : 2*B^2*K*h*(1+K) ≤ 1/4
  travel : h*B*K ≤ U.δ/4

/-- State-norm and first-order drift estimates with the actual
physical stages. -/
theorem vector_at_point_bound {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ}
    {b K η r L : ℝ} {p : Plane} (box : FieldBox Ω ρ G b K η) (hj : J ∈ G)
    (room : ‖p‖ ≤ b) (ep : r^2 ≤ b) (lp : |r^2*L| ≤ b) :
    ‖vector J (r^2) (r^2*L) p‖ ≤ |(parts J (r^2) (r^2*L) p).1|+K*r^2 := by
  have K0 := zero_le_one.trans box.bound_one
  have slow := (norm_snd_le _).trans (box.bounded J hj p (r^2) (r^2*L)
    (coords_le room (by simpa [abs_of_nonneg (sq_nonneg r)] using ep) lp))
  rw [norm_prod_le_iff]
  refine ⟨le_add_of_nonneg_right (mul_nonneg K0 (sq_nonneg r)),?_⟩
  change |r^2*(parts J (r^2) (r^2*L) p).2| ≤ _
  rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
  exact (mul_le_mul_of_nonneg_left slow (sq_nonneg r)).trans (by nlinarith only [abs_nonneg ((parts J (r^2) (r^2*L) p).1)])

theorem admitted_map_fast {n : ℕ} {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ}
    {T : Table n} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
    {b K η B d r h L x : ℝ} {M : Selection}
    (box : FieldBox Ω ρ G b K η) (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (hj : J ∈ G) (η0 : 0 ≤ η) (_B0 : 0 ≤ B)
    (valid : U.valid) (region : U.stageRegion = ball 0 d) (da : d ≤ b)
    (rp : 0 < r) (r1 : r ≤ 1) (ep : r^2 ≤ b) (lp : |r^2*L| ≤ b)
    (small : AdmissionStepSmall U B K h) (row : A06.RowBound T.1 B)
    (wt : ∑ i, |T.2.1 i| ≤ B) (ord : orderTwo T)
    (ad : mapOK U φ J T r h M) (hx : x ∈ collar U.δ w ∪ bridge U.δ w)
    (hl : L ∈ Icc U.Llo U.Lhi) :
    let p := (x,M.paste U.δ w x L)
    let f := (parts J (r^2) (r^2*L) p).1
    U.driftLo*r^2/2 ≤ f ∧ |f| ≤ admittedFastBudget U K*r^2 := by
  let p := (x,M.paste U.δ w x L)
  let f := (parts J (r^2) (r^2*L) p).1
  let V := vector J (r^2) (r^2*L)
  let E := 2*B^2*K*h
  have K0 := zero_le_one.trans box.bound_one
  have hp := small.positive
  have E0 : 0 ≤ E := by dsimp [E]; positivity
  have pd := admitted_point_room ad.1 valid region w hx hl
  have r2 : r^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg r,by nlinarith only [mul_le_mul r1 r1 rp.le zero_le_one]⟩
  have slice := field_slice hΩ hn box η0 hj r2 ep lp
  obtain ⟨q,br,_⟩ := (ad.2 w x hx L hl).1
  have drift := ((ad.2 w x hx L hl).2.2.1 q br)
  change U.driftLo*h*r^2 ≤ q.1-x ∧ q.1-x ≤ U.driftHi*h*r^2 ∧ _ at drift
  have raw := continued_endpoint_error (T := T) (V := V) (region ▸ br) hp.le row wt ord.2.1 K0
    (by simpa [abs_of_pos hp] using small.contraction)
    (fun s t hs ht => slice.lip _ _ (hs.trans da) (ht.trans da))
  have err := (norm_fst_le _).trans raw
  change |q.1-x-1*h*f| ≤ 2*B^2*K*(1*h)^2*‖V p‖ at err
  let v := (q.1-x)/h
  have vv : v ∈ Icc (U.driftLo*r^2) (U.driftHi*r^2) :=
    ⟨(le_div_iff₀ hp).mpr (by linarith only [drift.1]),
      (div_le_iff₀ hp).mpr (by linarith only [drift.2.1])⟩
  have N := vector_at_point_bound box hj (pd.trans da) ep lp
  have ef : |v-f| ≤ E*(|f|+K*r^2) := by
    apply (le_of_mul_le_mul_left · hp)
    have ee := err
    rw [one_mul,show q.1-x-h*f = h*(v-f) by dsimp [v]; field_simp [hp.ne'],abs_mul,abs_of_pos hp] at ee
    dsimp [E]
    nlinarith only [ee,mul_le_mul_of_nonneg_left N (show 0 ≤ 2*B^2*K*h^2 by positivity)]
  have vp : 0 ≤ v := (by have := valid.2.2.2.1; positivity : 0 ≤ U.driftLo*r^2).trans vv.1
  have ab := abs_sub_le f v 0
  rw [sub_zero,sub_zero,abs_sub_comm f v,abs_of_nonneg vp] at ab
  have eb : E ≤ 1/2 := small.consistency
  have fbd : |f| ≤ admittedFastBudget U K*r^2 := by
    unfold admittedFastBudget
    nlinarith only [ab,ef,vv.2,mul_le_mul_of_nonneg_right eb (abs_nonneg f),
      mul_le_mul_of_nonneg_right eb (mul_nonneg K0 (sq_nonneg r)),mul_nonneg K0 (sq_nonneg r)]
  have er : |v-f| ≤ U.driftLo/4*r^2 := by
    have b : |f|+K*r^2 ≤ (admittedFastBudget U K+K)*r^2 := by linarith only [fbd]
    exact (ef.trans (mul_le_mul_of_nonneg_left b E0)).trans (by
      have e := mul_le_mul_of_nonneg_right small.drift (sq_nonneg r)
      dsimp [E]; nlinarith only [e])
  refine ⟨?_,fbd⟩
  nlinarith only [vv.1,(abs_le.mp er).2,mul_nonneg valid.2.2.2.1.le (sq_nonneg r)]

/-- Read the outward branch from mapOK and show it stays on the
admitted graph in the half-bridge. The repelling step is forward,
the attracting step is the genuine complementary inverse.
Only the forward drift is an admission premise. -/
theorem admitted_outward_step {n : ℕ} {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ}
    {T : Table n} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
    {b K η B d r h L u : ℝ} {M : Selection}
    (box : FieldBox Ω ρ G b K η) (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (hj : J ∈ G) (η0 : 0 ≤ η) (B0 : 0 ≤ B)
    (valid : U.valid) (region : U.stageRegion = ball 0 d) (da : d ≤ b)
    (rp : 0 < r) (r1 : r ≤ 1) (ep : r^2 ≤ b) (lp : |r^2*L| ≤ b)
    (small : AdmissionStepSmall U B K h) (row : A06.RowBound T.1 B)
    (inv : A06.RowBound (inverseTable T).1 B) (wt : ∑ i, |T.2.1 i| ≤ B) (ord : orderTwo T)
    (ad : mapOK U φ J T r h M) (hu : u ∈ Icc 0 (U.δ/4)) (hl : L ∈ Icc U.Llo U.Lhi) :
    ∃ v ∈ Icc u (U.δ/2),
      branch (inverseTable (oriented T w)) (vector J (r^2) (r^2*L)) U.stageRegion (outward w) h
        (outward w*u,M.u w (outward w*u) L) (outward w*v,M.u w (outward w*v) L) := by
  let σ := outward w
  let x := σ*u
  let p := (x,M.paste U.δ w x L)
  let V := vector J (r^2) (r^2*L)
  let Q := inverseTable (oriented T w)
  let f := (parts J (r^2) (r^2*L) p).1
  have K0 := zero_le_one.trans box.bound_one
  have hp := small.positive
  have sig := outward_abs w
  have xt : x ∈ bridge U.δ w := outward_bridge w
    ⟨hu.1,hu.2.trans (by linarith only [valid.1])⟩
  have hx : x ∈ collar U.δ w ∪ bridge U.δ w := Or.inr xt
  have room := admitted_point_room ad.1 valid region w hx hl
  have fast := admitted_map_fast box hΩ hn hj η0 B0 valid region da rp r1 ep lp small row wt ord ad hx hl
  change U.driftLo*r^2/2 ≤ f ∧ |f| ≤ _ at fast
  obtain ⟨o,ob,owt⟩ := outward_table ord row inv wt w
  have r2 : r^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg r,by nlinarith only [mul_le_mul r1 r1 rp.le zero_le_one]⟩
  have slice := field_slice hΩ hn box η0 hj r2 ep lp
  have ex : ∃ q, branch Q V U.stageRegion σ h p q ∧
      ∀ q', branch Q V U.stageRegion σ h p q' →
        q'.1 ∈ collar U.δ w ∪ bridge U.δ w → q' = (q'.1,M.paste U.δ w q'.1 L) := by
    cases w
    · obtain ⟨q,bq,_⟩ := (ad.2 .attracting x hx L hl).2.1
      exact ⟨q,bq,(ad.2 .attracting x hx L hl).2.2.2⟩
    · obtain ⟨q,bq,_⟩ := (ad.2 .repelling x hx L hl).1
      refine ⟨q,by simpa only [Q,oriented,twice_inverse,σ,outward] using bq,?_⟩
      intro q' bq' hit
      have b := (ad.2 .repelling x hx L hl).2.2.1 q'
        (by simpa only [Q,oriented,twice_inverse,σ,outward] using bq')
      exact b.2.2 hit
  obtain ⟨q,br,invgraph⟩ := ex
  have raw := continued_endpoint_error (T := Q) (V := V) (region ▸ br) hp.le ob owt o.2.1 K0
    (by rw [abs_mul,sig,one_mul,abs_of_pos hp]; exact small.contraction)
    (fun s t hs ht => slice.lip _ _ (hs.trans da) (ht.trans da))
  have normV := vector_at_point_bound box hj (room.trans da) ep lp
  have bN : ‖V p‖ ≤ (admittedFastBudget U K+K)*r^2 := by change ‖V p‖ ≤ _ at normV; linarith only [normV,fast.2]
  let v := σ*q.1
  have eqx : q.1 = σ*v := by cases w <;> simp [v,σ,outward]
  have vq : |v-u-h*f| ≤ (U.driftLo/4)*h*r^2 := by
    have e := (norm_fst_le _).trans raw
    change |q.1-x-σ*h*f| ≤ 2*B^2*K*(σ*h)^2*‖V p‖ at e
    change |q.1-σ*u-σ*h*f| ≤ _ at e
    rw [eqx,show σ*v-σ*u-σ*h*f = σ*(v-u-h*f) by ring,abs_mul,sig,one_mul,
      show (σ*h)^2 = h^2 by rw [← sq_abs,abs_mul,sig,one_mul,sq_abs]] at e
    have q := mul_le_mul_of_nonneg_left bN (show 0 ≤ 2*B^2*K*h^2 by positivity)
    have b := mul_le_mul_of_nonneg_right small.drift (show 0 ≤ h*r^2 by positivity)
    nlinarith only [e,q,b]
  have move : ‖q-p‖ ≤ h*B*K := by
    obtain ⟨s,_,_,st,out⟩ := br
    rw [out,stepOutput,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_mul,sig,one_mul,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left (weighted_sum _ _ owt K0 (fun i =>
      slice.bounded _ ((mem_ball_zero_iff.mp (region ▸ (st h ⟨hp.le,le_rfl⟩).2.1 i)).le.trans da))) hp.le).trans_eq (by ring)
  have moveX := (norm_fst_le _).trans move
  change |q.1-x| ≤ h*B*K at moveX
  rw [eqx,show σ*v-x=σ*(v-u) by dsimp [x]; ring,abs_mul,sig,one_mul] at moveX
  have hv : v ∈ Icc u (U.δ/2) := ⟨by
    have f := mul_le_mul_of_nonneg_left fast.1 hp.le
    nlinarith only [(abs_le.mp vq).1,f,mul_nonneg hp.le (mul_nonneg valid.2.2.2.1.le (sq_nonneg r))],
    by linarith only [hu.2,(abs_le.mp moveX).2,small.travel]⟩
  have hit : q.1 ∈ bridge U.δ w := by
    rw [eqx]; exact outward_bridge w ⟨hu.1.trans hv.1,hv.2.trans (by linarith only [valid.1])⟩
  have graph := invgraph q br (Or.inr hit)
  refine ⟨v,hv,?_⟩
  have pEq : p = (σ*u,M.u w (σ*u) L) := by
    dsimp [p,x]; rw [paste_on_bridge ad.1 w xt hl]
  have qEq : q = (σ*v,M.u w (σ*v) L) := by
    calc
      q = (q.1,M.paste U.δ w q.1 L) := graph
      _ = _ := by rw [paste_on_bridge ad.1 w hit hl,eqx]
  rwa [← pEq,← qEq]

end
end RKPilot.SmallStep.CompactFold.IndependentWings
