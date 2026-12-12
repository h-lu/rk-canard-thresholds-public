module
public import RKPilot.GeneralTableau.AdmissionBridgeFlowStep

/-! For a fixed target, the actual graph law and the uniform quadratic
remainder identify the vector field of the glued zero-step limit.
The limiting identity is on the original field, not a limiting
model or just a reference trajectory. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Metric Physical ReferenceJets FlowLimit CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning
open scoped ContDiff Topology
noncomputable section

set_option maxHeartbeats 1800000 in
theorem tangent_of_glued_steps {n : ℕ} {T : Table n} {V : Plane→Plane}
    {I Λ : Set ℝ} {x L d σ B K J₀ vmin vmax : ℝ}
    {f : ℕ→Plane→ℝ} {g : Plane→ℝ} {h : ℕ→ℝ} (u : Ultrafilter ℕ)
    (hx : x∈I) (hl : L∈Λ) (conv : Convex ℝ (I ×ˢ Λ)) (uni : UniqueDiffOn ℝ (I ×ˢ Λ))
    (sig : |σ|=1) (vmin0 : 0≤vmin) (K0 : 0≤K) (J0 : 0≤J₀)
    (rows : A06.RowBound T.1 B) (wt : ∑ i, |T.2.1 i|≤B) (ord : orderTwo T)
    (bound : ∀ p, ‖p‖≤d → ‖V p‖≤K)
    (lip : ∀ p q, ‖p‖≤d → ‖q‖≤d → ‖V p-V q‖≤K*‖p-q‖)
    (hp : ∀ i, 0<h i) (hlim : Tendsto h (u : Filter ℕ) (𝓝 0))
    (reg : ∀ i, ContDiffOn ℝ 2 (f i) (I ×ˢ Λ))
    (cap : ∀ i p, p∈I ×ˢ Λ → ‖iteratedFDerivWithin ℝ 2 (f i) (I ×ˢ Λ) p‖≤J₀)
    (room : ∀ i, ‖(x,f i (x,L))‖≤d)
    (value : Tendsto (fun i => f i (x,L)) (u : Filter ℕ) (𝓝 (g (x,L))))
    (column : Tendsto (fun i => fderivWithin ℝ (f i) (I ×ˢ Λ) (x,L) (1,0)) (u : Filter ℕ)
      (𝓝 (fderivWithin ℝ g (I ×ˢ Λ) (x,L) (1,0))))
    (actual : ∀ᶠ i in (u : Filter ℕ), ∃ v∈I,
      branch T V (ball 0 d) σ (h i) (x,f i (x,L)) (v,f i (v,L)) ∧
      σ*(v-x)∈Icc (vmin*h i) (vmax*h i)) :
    let v := V (x,g (x,L))
    v.2=fderivWithin ℝ g (I ×ˢ Λ) (x,L) (1,0)*v.1 ∧
      v.1∈Icc vmin vmax := by
  classical
  let p : Plane := (x,L)
  let z := fun i => (x,f i p)
  let q := (x,g p)
  let V₀ := V q
  let s := I ×ˢ Λ
  have pm : p∈s := ⟨hx,hl⟩
  have sig2 : σ^2=1 := by rw [← sq_abs,sig]; norm_num
  have sig0 : σ≠0 := by intro e; rw [e,abs_zero] at sig; norm_num at sig
  have selection (i : ℕ) : ∃ v : ℝ,
      (∃ v∈I, branch T V (ball 0 d) σ (h i) (z i) (v,f i (v,L)) ∧
        σ*(v-x)∈Icc (vmin*h i) (vmax*h i)) →
      v∈I ∧ branch T V (ball 0 d) σ (h i) (z i) (v,f i (v,L)) ∧
        σ*(v-x)∈Icc (vmin*h i) (vmax*h i) := by
    by_cases ex : ∃ v∈I, branch T V (ball 0 d) σ (h i) (z i) (v,f i (v,L)) ∧
        σ*(v-x)∈Icc (vmin*h i) (vmax*h i)
    · obtain ⟨v,vh⟩ := ex
      exact ⟨v,fun _ => vh⟩
    · exact ⟨x,fun h => (ex h).elim⟩
  choose v selected using selection
  have good := actual.mono fun i hi => selected i hi
  let a := fun i => (v i-x)/(σ*h i)
  let b := fun i => (f i (v i,L)-f i p)/(σ*h i)
  have zlim : Tendsto z (u : Filter ℕ) (𝓝 q) := tendsto_const_nhds.prodMk_nhds value
  have qroom : ‖q‖≤d := le_of_tendsto zlim.norm (Eventually.of_forall room)
  have cont : ContinuousOn V (closedBall 0 d) := by
    apply (LipschitzOnWith.of_dist_le_mul (K := ⟨K,K0⟩) _).continuousOn
    intro p hp q hq
    rw [dist_eq_norm,dist_eq_norm]
    exact lip p q (mem_closedBall_zero_iff.mp hp) (mem_closedBall_zero_iff.mp hq)
  have Vlim : Tendsto (fun i => V (z i)) (u : Filter ℕ) (𝓝 V₀) :=
    (cont q (mem_closedBall_zero_iff.mpr qroom)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨zlim,Eventually.of_forall fun i => mem_closedBall_zero_iff.mpr (room i)⟩)
  have small : ∀ᶠ i in (u : Filter ℕ), |σ*h i| * B*K≤1/2 := by
    have t : Tendsto (fun i => h i*B*K) (u : Filter ℕ) (𝓝 0) := by
      simpa using (hlim.mul_const B).mul_const K
    filter_upwards [t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with i hi
    rw [abs_mul,sig,abs_of_pos (hp i),one_mul]
    exact hi.le
  let E := 2*B^2*K^2
  have err : ∀ᶠ i in (u : Filter ℕ), |a i-(V (z i)).1|≤E*h i ∧
      |b i-(V (z i)).2|≤E*h i := by
    filter_upwards [good,small] with i hi hs
    have er := continued_endpoint_error hi.2.1 (hp i).le rows wt ord.2.1 K0 hs lip
    rw [mul_pow,sig2,one_mul] at er
    have normerr : ‖(v i,f i (v i,L))-z i-(σ*h i) • V (z i)‖≤E*(h i)^2 := er.trans
      ((mul_le_mul_of_nonneg_left (bound _ (room i)) (by positivity : 0≤2*B^2*K*(h i)^2)).trans_eq
        (by dsimp [E]; ring))
    have first : |v i-x-σ*h i*(V (z i)).1|≤E*(h i)^2 := (norm_fst_le _).trans normerr
    have second : |f i (v i,L)-f i p-σ*h i*(V (z i)).2|≤E*(h i)^2 := (norm_snd_le _).trans normerr
    have divide {v t : ℝ} (e : |v-σ*h i*t|≤E*(h i)^2) :
        |v/(σ*h i)-t|≤E*h i := by
      rw [show v/(σ*h i)-t=(v-σ*h i*t)/(σ*h i) by field_simp [sig0,(hp i).ne'],
        abs_div,abs_mul,sig,abs_of_pos (hp i),one_mul,div_le_iff₀ (hp i)]
      exact e.trans_eq (by ring)
    exact ⟨divide first,divide second⟩
  have alim : Tendsto a (u : Filter ℕ) (𝓝 V₀.1) := error_tendsto hlim
    (continuous_fst.continuousAt.tendsto.comp Vlim) (err.mono fun _ h => h.1)
  have blim : Tendsto b (u : Filter ℕ) (𝓝 V₀.2) := error_tendsto hlim
    (continuous_snd.continuousAt.tendsto.comp Vlim) (err.mono fun _ h => h.2)
  have aeq (i : ℕ) : a i=σ*(v i-x)/h i := by
    dsimp [a]
    field_simp [sig0,(hp i).ne']
    rw [sig2,mul_one]
  have speed : V₀.1∈Icc vmin vmax := isClosed_Icc.mem_of_tendsto alim
    (good.mono fun i hi => by rw [aeq]; exact ⟨(le_div_iff₀ (hp i)).mpr hi.2.2.1,
      (div_le_iff₀ (hp i)).mpr hi.2.2.2⟩)
  let col := fun i => fderivWithin ℝ (f i) s p (1,0)
  have rem : ∀ᶠ i in (u : Filter ℕ), |b i-col i*a i|≤J₀*vmax^2*h i := by
    filter_upwards [good] with i hi
    let Δ := v i-x
    have pos : 0≤σ*Δ := (mul_nonneg vmin0 (hp i).le).trans hi.2.2.1
    have absΔ : |Δ|=σ*Δ := by rw [← abs_of_nonneg pos,abs_mul,sig,one_mul]
    have capΔ : |Δ|≤vmax*h i := absΔ.trans_le hi.2.2.2
    have e := NumericRoot.vector_quadratic_remainder conv J0
      (fun t ht => ((reg i).differentiableOn (by decide) t ht).hasFDerivWithinAt)
      (derivative_lipschitz conv uni (reg i) (cap i)) pm (show (v i,L)∈s from ⟨hi.1,hl⟩)
    rw [show (v i,L)-p=Δ • ((1,0):Plane) by ext <;> simp [Δ,p],map_smul,smul_eq_mul,
      norm_smul,Real.norm_eq_abs,show ‖((1,0):Plane)‖=1 by norm_num [Prod.norm_def],mul_one] at e
    change |f i (v i,L)-f i p-Δ*col i|≤J₀*|Δ|^2 at e
    change |(f i (v i,L)-f i p)/(σ*h i)-col i*(Δ/(σ*h i))|≤_
    rw [show (f i (v i,L)-f i p)/(σ*h i)-col i*(Δ/(σ*h i))=
      (f i (v i,L)-f i p-Δ*col i)/(σ*h i) by field_simp [sig0,(hp i).ne'],
      abs_div,abs_mul,sig,abs_of_pos (hp i),one_mul,div_le_iff₀ (hp i)]
    exact e.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg Δ) capΔ 2) J0).trans_eq (by ring))
  have other : Tendsto b (u : Filter ℕ) (𝓝 (fderivWithin ℝ g s p (1,0)*V₀.1)) :=
    error_tendsto hlim (column.mul alim) rem
  exact ⟨tendsto_nhds_unique blim other,speed⟩

end
end RKPilot.SmallStep.CompactFold.AdmissionJets
