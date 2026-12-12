module
public import RKPilot.GeneralTableau.IndependentMapSlope

/-! A homogeneous common-target estimate for two genuine numerical
wings of the same dynamics. Iterate on the parent's actual stopped
chain, but evaluate the other graph's own stages at each common
input. In particular the independently admitted graph need not
supply, or coincide with, the parent's selected phase history. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.IndependentWings
open Set Metric Physical FlowLimit NumericRoot OverlapOrbit CoupledTransport.SelectedWing BridgeDetuning
open ActualGluedWingReadback ParallelWeightedTransport Finset
noncomputable section

def mapTransportLoss (U : Uniform) (B K Kf : ℝ) := 2*B*K+2*mapSlopeLoss U K Kf

theorem map_loss_nonneg (U : Uniform) (valid : U.valid) {B K Kf : ℝ}
    (B0 : 0 ≤ B) (K0 : 0 ≤ K) (Kf0 : 0 ≤ Kf) : 0 ≤ mapTransportLoss U B K Kf := by
  unfold mapTransportLoss mapSlopeLoss mapTubeBudget admittedFastBudget
    responseLoss slowErrorBudget tubeBudget detuningWidth
  have := valid.2.2.1
  have := valid.2.2.2.2.1
  positivity

/-- Eliminate the horizontal source difference at the actual common
outer target. The special case of equal input heights needs no secant
division. The same-dynamics recurrence has no inhomogeneous term. -/
theorem common_output_gap_lower {r h u s v E D P B K C : ℝ}
    (rp : 0 < r) (r1 : r ≤ 1) (hp : 0 < h)
    (u0 : 0 ≤ u) (B0 : 0 ≤ B) (K0 : 0 ≤ K) (C0 : 0 ≤ C)
    (hor : |v-s+h*E| ≤ (h/2)* |E|)
    (ver : |D-E| ≤ 2*B*K*h*r^2* |E|)
    (low : u/1152-C*r ≤ P) :
    (1+h*(u/2304-(2*B*K+2*C)*r))* |E| ≤ |D-P*(v-s)| := by
  by_cases e0 : E=0
  · simp [e0]
  let a := -(v-s)/(h*E)
  let b := (D-E)/(h*E)
  have hn := mul_ne_zero hp.ne' e0
  have eqx : v-s = -a*(h*E) := by dsimp [a]; field_simp [hn]
  have eqy : D-E = b*(h*E) := by dsimp [b]; field_simp [hn]
  rw [eqx,show -a*(h*E)+h*E = (1-a)*(h*E) by ring,abs_mul,abs_mul,abs_of_pos hp] at hor
  have aB : a ∈ Icc (1/2:ℝ) (3/2) := by
    have k : |1-a| ≤ 1/2 := by
      apply le_of_mul_le_mul_right _ (mul_pos hp (abs_pos.mpr e0))
      linarith only [hor]
    exact ⟨by linarith only [(abs_le.mp k).2],by linarith only [(abs_le.mp k).1]⟩
  rw [eqy,abs_mul,abs_mul,abs_of_pos hp] at ver
  have bB : |b| ≤ 2*B*K*r^2 := by
    apply le_of_mul_le_mul_right _ (mul_pos hp (abs_pos.mpr e0))
    linarith only [ver]
  have ap : 0 ≤ a := by linarith only [aB.1]
  have q : u/2304-2*C*r ≤ a*P := by
    nlinarith only [mul_le_mul_of_nonneg_left low ap,
      mul_le_mul_of_nonneg_right aB.1 (show 0≤u/1152 by positivity),
      mul_le_mul_of_nonneg_right aB.2 (mul_nonneg C0 rp.le),mul_nonneg C0 rp.le]
  have r2 : r^2≤r := by nlinarith only [mul_le_mul_of_nonneg_right r1 rp.le]
  have loss : -(2*B*K*r) ≤ b := by
    nlinarith only [(abs_le.mp bB).1,mul_le_mul_of_nonneg_left r2 (show 0≤2*B*K by positivity)]
  have factor : 1+h*(u/2304-(2*B*K+2*C)*r) ≤ 1+h*b+h*a*P := by
    nlinarith only [mul_le_mul_of_nonneg_left q hp.le,mul_le_mul_of_nonneg_left loss hp.le]
  have ident : D-P*(v-s)=(1+h*b+h*a*P)*E := by rw [eqx]; linarith only [eqy]
  rw [ident,abs_mul]
  exact mul_le_mul_of_nonneg_right (factor.trans (le_abs_self _)) (abs_nonneg _)

/-- A positive lower multiplier for the outward gap gives an
inward logarithmic damping estimate, including at the section. -/
theorem reciprocal_factor_damping {H z s D : ℝ}
    (Hp : 0 < H) (H1 : H ≤ 1) (z0 : 0 ≤ z) (D0 : 0 ≤ D)
    (loss : D*H ≤ 1/2) (space : H*z ≤ 1) (mesh : s-z ≤ 3*H) :
    let q := 1+H*z/2304-D*H
    0 < q ∧ 0 < q⁻¹ ∧ Real.log q⁻¹ ≤ -(1/4608:ℝ)*H*s+(2*D+1)*H := by
  let q := 1+H*z/2304-D*H
  have lower : 1/2≤q := by dsimp [q]; nlinarith only [loss,mul_nonneg Hp.le z0]
  have upper : q≤2 := by dsimp [q]; nlinarith only [space,mul_nonneg D0 Hp.le]
  have qp : 0<q := by linarith only [lower]
  have log := Real.log_le_sub_one_of_pos (inv_pos.mpr qp)
  rw [Real.log_inv] at log
  have e : H*z/4608-2*D*H ≤ (q-1)/q := by
    apply (le_div_iff₀ qp).mpr
    change (H*z/4608-2*D*H)*q ≤ _
    have b := mul_le_mul_of_nonneg_left upper (show 0≤H*z/4608 by positivity)
    have c := mul_le_mul_of_nonneg_left lower (show 0≤2*D*H by positivity)
    dsimp [q] at b c ⊢
    linarith only [b,c]
  have identity : (q-1)/q=1-q⁻¹ := by field_simp [qp.ne']
  rw [identity] at e
  have mesh' : H*s ≤ H*z+3*H := by
    nlinarith only [mul_le_mul_of_nonneg_left mesh Hp.le,mul_le_mul_of_nonneg_right H1 Hp.le]
  refine ⟨qp,inv_pos.mpr qp,?_⟩
  rw [Real.log_inv]
  linarith only [log,e,mesh',Hp]

def mapShieldRates (U : Uniform) (B K Kf : ℝ) (valid : U.valid)
    (B0 : 0 ≤ B) (K0 : 0 ≤ K) (Kf0 : 0 ≤ Kf) : Rates :=
  { lower := 1/8, upper := 3, decay := 1/4608, loss := 2*mapTransportLoss U B K Kf+1
    lower_pos := by norm_num, upper_pos := by norm_num, decay_pos := by norm_num
    loss_nonneg := by have := map_loss_nonneg U valid B0 K0 Kf0; positivity }

def mapShieldAmplitude (U : Uniform) (B K Kf d : ℝ) :=
  2*d*Real.exp ((8*(2*mapTransportLoss U B K Kf+1))^2/(4*comparisonExponent))

set_option maxHeartbeats 1000000 in
/-- Same-map Gaussian shielding for any mapOK selection at the
literal paper section, relative to the selected stopped chain.
No extra regularity of the latter is required here; the arbitrary
graph's admitted second spatial derivative suffices for alignment. -/
theorem admitted_map_shield {n : ℕ} {ρ Ω : Radii} {G : Set (Data ρ)} {J : Data ρ}
    {T : Table n} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
    {b K η B d r h L Kf : ℝ} {M M₀ : Selection} {Y : Plane → ℝ}
    (box : FieldBox Ω ρ G b K η) (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (hJ : J ∈ G) (η0 : 0 ≤ η) (η1 : η ≤ 1/2)
    (B0 : 0 ≤ B) (tiny : B*η ≤ 1/128)
    (valid : U.valid) (region : U.stageRegion = ball 0 d) (dp : 0 < d) (da : d ≤ b)
    (rp : 0 < r) (r1 : r ≤ 1) (wide : 2*r ≤ U.δ/2) (Kf0 : 0 ≤ Kf)
    (ep : r^2 ≤ b) (lp : |r^2*L| ≤ b)
    (small : AdmissionStepSmall U B K h) (row : A06.RowBound T.1 B)
    (inv : A06.RowBound (inverseTable T).1 B) (wt : ∑ i, |T.2.1 i| ≤ B) (ord : orderTwo T)
    (loss : h*mapTransportLoss U B K Kf ≤ 1/2) (space : h*U.δ ≤ 1)
    (cap : 3*(h*r) ≤ U.δ/(4*r))
    (ad : mapOK U φ J T r h M) (hl : L ∈ Icc U.Llo U.Lhi)
    (ref : ReferenceSlice J U w b d r L K Kf Y)
    (chain : ∃ k z, PaperStoppedChain T J U w d r h L 0 M₀ k z) :
    |M.u w 0 L-M₀.u w 0 L| ≤ mapShieldAmplitude U B K Kf d*Real.exp (-shieldDecay U/r^2) := by
  let H := h*r
  let D := mapTransportLoss U B K Kf
  let C := mapSlopeLoss U K Kf
  let σ := outward w
  let I := Icc 0 (U.δ/2)
  let m := fun u => M.u w (σ*u) L
  let y := fun t => M₀.paste U.δ w (σ*(r*t)) L
  let e := fun t => m (r*t)-y t
  let A := mapShieldRates U B K Kf valid B0 (zero_le_one.trans box.bound_one) Kf0
  have hp := small.positive
  have Hp : 0 < H := mul_pos hp rp
  have H1 : H ≤ 1 := (mul_le_of_le_one_right hp.le r1).trans small.upper
  have K0 := zero_le_one.trans box.bound_one
  have C0 : 0≤C := by
    unfold C mapSlopeLoss mapTubeBudget admittedFastBudget responseLoss slowErrorBudget tubeBudget detuningWidth
    have := valid.2.2.1
    have := valid.2.2.2.2.1
    positivity
  have D0 := map_loss_nonneg U valid B0 K0 Kf0
  have DH : D*H ≤ 1/2 := by
    have q := mul_le_of_le_one_right (mul_nonneg hp.le D0) r1
    change h*D*r≤h*D at q
    dsimp [H]; linarith only [q,loss]
  have σsq : σ^2=1 := by cases w <;> norm_num [σ,outward]
  have slopes := admitted_map_slope (w := w) box hΩ hn hJ η0 η1 B0 valid region da rp r1 wide Kf0 ep lp small row wt ord ad hl ref
  have md := admitted_inner_slice ad.1 valid valid.2.2.1.le w hl
  obtain ⟨k,z,chain⟩ := chain
  obtain ⟨N,Nk,Np,stop,first,nodes⟩ := actual_inner_prefix valid rp hp cap chain
  have zero : z 0=0 := chain.node0.trans (zero_div _)
  let q := fun j => 1+H*z j/2304-D*H
  let W := fun j => (q j)⁻¹
  have phys (j : ℕ) (hj : j≤N) : r*z j ∈ I :=
    ⟨mul_nonneg rp.le (nodes j hj).1,by
      have b := (le_div_iff₀ (by positivity : 0<2*r)).mp (nodes j hj).2
      linarith only [b]⟩
  have cell (j : ℕ) (hj : j<N) : q j* |e (z j)| ≤ |e (z (j+1))| := by
    let t := z j
    let s := z (j+1)
    let u := r*t
    let v₀ := r*s
    have ut : u∈Icc 0 (U.δ/4) := ⟨(phys j hj.le).1,by
      have a := (lt_div_iff₀ (by positivity : 0<4*r)).mp (first j hj)
      dsimp [u,t]; linarith only [a]⟩
    have v₀t : v₀∈I := phys (j+1) (by omega)
    have mesh := chain.mesh j (hj.trans_le Nk)
    have uv : u≤v₀ := by dsimp [u,v₀,t,s]; nlinarith only [mul_le_mul_of_nonneg_left mesh.1 rp.le, mul_nonneg rp.le (by positivity : 0≤H/8)]
    obtain ⟨v,hv,br₁⟩ := admitted_outward_step (w := w) box hΩ hn hJ η0 B0 valid region da rp r1 ep lp
      small row inv wt ord ad ut hl
    have hvI : v∈I := ⟨ut.1.trans hv.1,hv.2⟩
    have br₀ := (chain.return_branch j (hj.trans_le Nk) _).mpr rfl
    have bdir : -w.sign=σ := by cases w <;> norm_num [σ,outward,Wing.sign]
    rw [bdir] at br₀
    change branch (inverseTable (oriented T w)) (vector J (r^2) (r^2*L)) U.stageRegion σ h
      (σ*u,y t) (σ*v₀,y s) at br₀
    obtain ⟨ord',row',wt'⟩ := outward_table ord row inv wt w
    obtain ⟨hor,ver⟩ := actual_map_vertical_secant box hΩ hn hJ η0 B0 tiny da rp r1 ep lp
      (outward_abs w) small row' wt' ord'.2.1 (region ▸ br₁) (region ▸ br₀)
    change |σ*(σ*v-σ*v₀)+h*e t| ≤ h/2* |e t| at hor
    rw [show σ*(σ*v-σ*v₀)=σ^2*(v-v₀) by ring,σsq,one_mul] at hor
    change |m v-y s-e t| ≤ 2*B*K*h*r^2* |e t| at ver
    obtain ⟨ξ,hξ,gap⟩ := closed_interval_secant (fun x hx => (md.1 x hx).1) v₀t hvI
    have ξI := (convex_Icc ..).ordConnected.uIcc_subset v₀t hvI hξ
    have uξ : u≤ξ := by
      rcases le_total v₀ v with h|h
      · rw [uIcc_of_le h] at hξ; exact uv.trans hξ.1
      · rw [uIcc_of_ge h] at hξ; exact hv.1.trans hξ.1
    have low : u/1152-C*r ≤ derivWithin m I ξ := by
      have a := slopes ξ ξI
      change ξ/1152-C*r≤_ at a
      linarith only [uξ,a]
    have b := common_output_gap_lower rp r1 hp ut.1 B0 K0 C0 hor ver low
    have ident : m v-y s-derivWithin m I ξ*(v-v₀)=e s := by
      change m v-m v₀=derivWithin m I ξ*(v-v₀) at gap
      dsimp [e,v₀,s]; dsimp [s,v₀] at gap; linarith only [gap]
    rw [ident] at b
    change q j* |e t|≤|e s|
    dsimp [q,H,u,t,D,mapTransportLoss,C] at b ⊢
    exact le_trans (le_of_eq (by ring)) b
  have damp (j : ℕ) (hj : j<N) : 0<W j ∧ Real.log (W j) ≤ -A.decay*H*z (j+1)+A.loss*H := by
    have space' : H*z j≤1 := by
      have b := mul_le_mul_of_nonneg_left (phys j hj.le).2 hp.le
      dsimp [H]; nlinarith only [b,space]
    have d := reciprocal_factor_damping Hp H1 (nodes j hj.le).1 D0 DH space' (chain.mesh j (hj.trans_le Nk)).2
    exact ⟨d.2.1,d.2.2⟩
  have recurrence (j : ℕ) (hj : j<N) : |e (z j)|≤W j* |e (z (j+1))| := by
    have qp : 0<q j := by dsimp [q]; nlinarith only [DH,mul_nonneg Hp.le (nodes j hj.le).1]
    have b := (le_div_iff₀ qp).mpr (by linarith only [cell j hj] : |e (z j)| *q j≤|e (z (j+1))|)
    exact b.trans_eq (by dsimp [W]; ring)
  have acc (j : ℕ) (hj : j≤N) : |e (z 0)|≤(∏ i∈Finset.range j,W i)* |e (z j)| := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_range_succ, mul_assoc]
      exact (ih (by omega)).trans (mul_le_mul_of_nonneg_left (recurrence j (by omega))
        (Finset.prod_nonneg fun i hi => (damp i (by have := Finset.mem_range.mp hi; omega)).1.le))
  have terminal : |e (z N)|≤2*d := by
    have hh := phys N le_rfl
    have xb : σ*(r*z N)∈bridge U.δ w := outward_bridge w ⟨hh.1,hh.2.trans (by linarith only [valid.1])⟩
    have mroom := admitted_point_room ad.1 valid region w (Or.inr xb) hl
    rw [paste_on_bridge ad.1 w xb hl] at mroom
    have mv := (norm_snd_le ((σ*(r*z N),m (r*z N)):Plane)).trans mroom
    have yv := (norm_snd_le (chainPoint M₀ U w r L (z N))).trans (chain.room N Nk)
    change |m (r*z N)|≤d at mv
    change |y (z N)|≤d/2 at yv
    exact (abs_sub ..).trans (by linarith only [mv,yv,dp])
  have weights := gaussian_segment A (i := 0) (j := N) Hp (Nat.zero_le _) (nodes 0 (Nat.zero_le _)).1
    (z := z) (M := W) (fun j hj => by
      have m := chain.mesh j ((Finset.mem_Ico.mp hj).2.trans_le Nk)
      refine ⟨?_,m.2⟩
      change (1/8:ℝ)*H≤_
      exact (show (1/8:ℝ)*H=H/8 by ring).symm ▸ m.1)
    (fun j hj => damp j (Finset.mem_Ico.mp hj).2)
  have prod : (∏ j∈Finset.range N,W j)≤
      Real.exp ((8*(2*D+1))^2/(4*comparisonExponent)-comparisonExponent*(z N)^2) := by
    have b := weights.2
    rw [zero] at b
    have ex : A.exponent=comparisonExponent := by norm_num [A,mapShieldRates,Rates.exponent,comparisonExponent]
    unfold Rates.envelope at b
    rw [ex] at b
    have lift : A.loss/A.lower=8*(2*D+1) := by dsimp [A,mapShieldRates,D]; ring
    rw [lift,zero_pow (by decide : (2:ℕ)≠0),sub_zero,Nat.Ico_zero_eq_range] at b
    exact b
  have stop' : shieldDecay U/r^2≤comparisonExponent*(z N)^2 := by
    have lo := nodes N le_rfl
    have δp : 0<U.δ/(4*r) := div_pos valid.1 (by positivity)
    have b := mul_le_mul stop.1 stop.1 δp.le lo.1
    calc
      _ = comparisonExponent*(U.δ/(4*r))^2 := by unfold shieldDecay; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [b]) (by norm_num [comparisonExponent])
  have at0 : e (z 0)=M.u w 0 L-M₀.u w 0 L := by
    rw [zero]
    dsimp [e,m,y]
    rw [mul_zero,mul_zero]
    unfold Selection.paste
    have not : (0:ℝ)∉collar U.δ w := by
      intro h
      cases w
      · have a : (0:ℝ)≤ -U.δ/2 := h.2
        linarith only [a,valid.1]
      · have a : U.δ/2≤(0:ℝ) := h.1
        linarith only [a,valid.1]
    rw [ite_eq_right not]
  rw [← at0]
  calc
    _ ≤ (∏ j∈Finset.range N,W j)* |e (z N)| := acc N le_rfl
    _ ≤ Real.exp ((8*(2*D+1))^2/(4*comparisonExponent)-comparisonExponent*(z N)^2)*(2*d) :=
      mul_le_mul prod terminal (abs_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp ((8*(2*D+1))^2/(4*comparisonExponent)-shieldDecay U/r^2)*(2*d) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [stop'])) (by positivity)
    _ = _ := by unfold mapShieldAmplitude; dsimp [D]; rw [sub_eq_add_neg,Real.exp_add]; rw [← neg_div]; ring

end
end RKPilot.SmallStep.CompactFold.IndependentWings
