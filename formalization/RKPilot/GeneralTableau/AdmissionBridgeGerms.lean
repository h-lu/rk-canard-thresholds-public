module
public import RKPilot.GeneralTableau.AdmissionBridgeSeed
public import RKPilot.GeneralTableau.AdmissionBridgeTransport
import all RKPilot.GeneralTableau.BridgeTransportColumns
import all RKPilot.GeneralTableau.InnerProjectionJet
import all RKPilot.GeneralTableau.ActualInnerTube

/-! Genuine high-order target charts of the actual retained RK phase
images. The implicit inverse is local, so no derivative of the discrete
last-cell count or of a clamped launch phase is taken. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning
open scoped ContDiff Topology
noncomputable section

variable {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ→ℝ}
  {U : Uniform} {w : Wing} {d r h A E M W C K Q ℓ B : ℝ}
  {S : Plane→ℝ} {e : Plane≃ₜ Plane} {a : ℝ→ℝ} {N : ℝ→ℕ} {y : ℝ→ℝ}

def scaledPhase (T : Table n) (J : Data ρ) (φ : ℝ→ℝ) (w : Wing)
    (d r h : ℝ) (S : Plane→ℝ) (i : ℕ) (b : Plane) : Plane :=
  let p := point T J φ w d r h S i b
  (innerRadius w r p,dividedHeight φ (r^2) p)

theorem scaledPhase_zero (rp : 0<r) :
    scaledPhase T J φ w d r h S 0 = fun b => (b.1/r,S (base w b.2 b.1)) := by
  funext b
  apply Prod.ext
  · change radius w (collarGraphPoint φ (r^2) S (base w b.2 b.1))/r=b.1/r
    change radius w (base w b.2 b.1)/r=b.1/r
    rw [radius_base]
  · change (φ (base w b.2 b.1).1+r^2*S (base w b.2 b.1)-φ (base w b.2 b.1).1)/r^2=_
    field_simp [rp.ne']; ring

def phaseInput (q : Plane→Plane) (b : Plane) : BaseInput := (target q b,(q b).2)

theorem scaled_input_recovers (rp : 0<r) (i : ℕ) (b : Plane) :
    (bridgeInput w r (phaseInput (scaledPhase T J φ w d r h S i) b)).1 =
      ((point T J φ w d r h S i b).1,b.2) := by
  apply Prod.ext
  · change outward w*r*(radius w (point T J φ w d r h S i b)/r)=_
    rw [mul_assoc,mul_div_cancel₀ _ rp.ne',signed_distance]
  · rfl

/-- Exact equation on the actual iterates, as a function identity.
The normal value is reconstructed at the target of the same RK step. -/
theorem scaled_phase_step (rp : 0<r) (i : ℕ) (b : Plane) :
    let q := scaledPhase T J φ w d r h S
    bridgeBase T J φ w d r h (phaseInput (q i) b)=target (q (i+1)) b ∧
      bridgeNormal T J φ w d r h (phaseInput (q i) b)= (q (i+1) b).2 := by
  let p := point T J φ w d r h S i b
  let p' := point T J φ w d r h S (i+1) b
  let s := bridgeInput w r (phaseInput (scaledPhase T J φ w d r h S i) b)
  have sx : s.1=(p.1,b.2) := scaled_input_recovers rp i b
  have sv : s.2=dividedHeight φ (r^2) p := rfl
  have src : chartInput φ (r^2) s.2 s.1=p := by
    rw [sx,sv]
    apply Prod.ext
    · rfl
    · change φ p.1+r^2*((p.2-φ p.1)/r^2)=p.2
      field_simp [rp.ne']; ring
  have out : rawOutput T J φ w d (r^2) h s=p' := by
    unfold rawOutput chartOutput chartStages
    rw [src,sx]
    exact (point_succ (T := T) (J := J) (φ := φ) (w := w) (d := d) (r := r) (h := h) (S := S) i b).symm
  constructor
  · apply Prod.ext
    · change outward w*(rawOutput T J φ w d (r^2) h s).1/r=radius w p'/r
      rw [out]; rfl
    · rfl
  · change dividedHeight φ (r^2) (rawOutput T J φ w d (r^2) h s)=dividedHeight φ (r^2) p'
    rw [out]

theorem HighBridgeSeed.source_bounds (g : HighBridgeSeed T J φ U w d r h A E M W C K Q ℓ B S e a N y)
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (Mp : 0≤M) (cap : M*(1+W)+1≤A)
    (width : ∀ L∈Icc U.Llo U.Lhi, |L|≤W)
    {L t : ℝ} (hl : L∈Icc U.Llo U.Lhi) (ht : t∈Icc (3*U.δ/4) (a L)) {i : ℕ} (hi : i≤N L) :
    let p := point T J φ w d r h S i (t,L)
    radius w p∈Ioc 0 (7*U.δ/8) ∧ |dividedHeight φ (r^2) p|≤A ∧
      |excess J φ (r^2) L p|≤min (1/64) (K*r) := by
  let p := fun j => point T J φ w d r h S j (t,L)
  obtain ⟨m,live,ret⟩ := g.retained L hl t ht
  have pos : 0<radius w (p i) := (div_pos_iff_of_pos_right rp).mp (ret.positive i (hi.trans live))
  have ex : |excess J φ (r^2) L (p i)|≤min (1/64) (K*r) := ret.height i (hi.trans live)
  have upper (j : ℕ) (hj : j≤N L+1) : radius w (p j)≤7*U.δ/8 := by
    induction j with
    | zero => exact (radius_base w L t).trans_le (ht.2.trans (g.launch L hl).2)
    | succ j ih =>
      have d := (ret.edge j (show j≤m by omega)).2.1
      change h*r/8≤radius w (p j)/r-radius w (p (j+1))/r at d
      have diff := (div_le_div_iff_of_pos_right rp).mp (show radius w (p (j+1))/r≤radius w (p j)/r by
        linarith only [d,mul_pos hp rp])
      exact diff.trans (ih (by omega))
  have upper' := upper i (by omega)
  have hx : |(p i).1|≤U.δ := (radius_abs w (p i) pos.le).trans_le (upper'.trans (by linarith only [valid.1]))
  have nx : (p i).1≠0 := by intro z; have eq := radius_abs w (p i) pos.le; rw [z,abs_zero] at eq; linarith
  have c := (g.reference.height (p i).1 L hx nx).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (width L hl)) Mp)
  have b := norm_le_norm_sub_add (dividedHeight φ (r^2) (p i)) (collarGamma J φ ((p i).1,L))
  change |dividedHeight φ (r^2) (p i)|≤|excess J φ (r^2) L (p i)|+|collarGamma J φ ((p i).1,L)| at b
  exact ⟨⟨pos,upper'⟩,by linarith only [b,c,ex.trans (min_le_left ..),cap],ex⟩

theorem HighBridgeSeed.phase_ambient (g : HighBridgeSeed T J φ U w d r h A E M W C K Q ℓ B S e a N y)
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (Mp : 0≤M) (cap : M*(1+W)+1≤A)
    (width : ∀ L∈Icc U.Llo U.Lhi, |L|≤W)
    {L t : ℝ} (hl : L∈Icc U.Llo U.Lhi) (ht : t∈Icc (3*U.δ/4) (a L)) {i : ℕ} (hi : i≤N L) :
    BridgeAmbient T J φ w d r h Q 7 (phaseInput (scaledPhase T J φ w d r h S i) (t,L)) := by
  obtain ⟨loc,height,_⟩ := g.source_bounds valid rp hp Mp cap width hl ht hi
  apply g.ambient
  · rw [scaled_input_recovers rp]
    have x := (radius_abs w _ loc.1.le).trans_le (loc.2.trans (by linarith only [valid.1] : 7*U.δ/8≤5*U.δ/2))
    exact ⟨abs_le.mp x,⟨by linarith only [hl.1],by linarith only [hl.2]⟩⟩
  · exact height.trans (by linarith)

theorem HighBridgeSeed.phase_high_regular
    (g : HighBridgeSeed T J φ U w d r h A E M W C K Q ℓ B S e a N y)
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (Mp : 0≤M) (cap : M*(1+W)+1≤A)
    (width : ∀ L∈Icc U.Llo U.Lhi, |L|≤W)
    {L t : ℝ} (hl : L∈Icc U.Llo U.Lhi) (ht : t∈Icc (3*U.δ/4) (a L)) :
    ∀ i≤N L+1, ContDiffAt ℝ 7 (scaledPhase T J φ w d r h S i) (t,L) := by
  let q := scaledPhase T J φ w d r h S
  intro i hi
  induction i with
  | zero =>
    rw [scaledPhase_zero rp]
    exact (contDiffAt_fst.div_const r).prodMk
      (g.joint.1.contDiffAt.comp (t,L) (show ContDiffAt ℝ 7 (fun b : Plane => base w b.2 b.1) (t,L) by
        unfold base; fun_prop))
  | succ i ih =>
    have r₀ := ih (by omega)
    have ambient := g.phase_ambient valid rp hp Mp cap width hl ht (show i≤N L by omega)
    have baseReg : ContDiffAt ℝ 7 (bridgeBase T J φ w d r h) (phaseInput (q i) (t,L)) := by
      have reg := ambient.base_increment.regular.of_le (by simp : (7:ℕ∞ω)≤ω)
      have eq : bridgeBase T J φ w d r h = fun p => (bridgeBase T J φ w d r h p-p.1)+p.1 := by
        funext p; abel
      rw [eq]
      exact reg.add contDiffAt_fst
    have inpReg : ContDiffAt ℝ 7 (phaseInput (q i)) (t,L) :=
      (r₀.fst.prodMk contDiffAt_snd).prodMk r₀.snd
    have eq : q (i+1) = fun b => ((bridgeBase T J φ w d r h (phaseInput (q i) b)).1,
        bridgeNormal T J φ w d r h (phaseInput (q i) b)) := by
      funext b
      have x := scaled_phase_step (T := T) (J := J) (φ := φ) (w := w)
        (d := d) (h := h) (S := S) rp i b
      exact Prod.ext (congrArg Prod.fst x.1).symm x.2.symm
    change ContDiffAt ℝ 7 (q (i+1)) (t,L)
    rw [eq]
    exact ((baseReg.comp (t,L) inpReg).fst).prodMk
      ((ambient.normal_regular.of_le (by simp : (7:ℕ∞ω)≤ω)).comp (t,L) inpReg)

/-- The full order-seven implicit target inverse. Its C² projection is
the existing TargetChart, used by the parent's seam and overlap lemmas. -/
theorem target_chart_c7 {q : Plane→Plane} {b : Plane}
    (reg : ContDiffAt ℝ 7 q b) (pos : 0<(fderiv ℝ q b (1,0)).1) :
    ∃ g : TargetChart q b, ContDiffAt ℝ 7 g.phase (target q b) := by
  let c := target q b
  let f := fun u : Plane × ℝ => (q (u.2,u.1.2)).1-u.1.1
  have smooth : ContDiffAt ℝ 7 f (c,b.1) :=
    (reg.fst.comp (f := fun u : Plane × ℝ => (u.2,u.1.2)) (c,b.1) (by fun_prop)).sub
      (contDiffAt_fst.comp _ contDiffAt_fst)
  have axis := (smooth.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt b.1
    ((hasDerivAt_const b.1 c).prodMk (hasDerivAt_id' b.1))
  have col := (reg.differentiableAt (by decide)).hasFDerivAt.fst.comp_hasDerivAt b.1
    ((hasDerivAt_id' b.1).prodMk (hasDerivAt_const b.1 b.2))
  have eq : fderiv ℝ f (c,b.1) (0,1) = (fderiv ℝ q b (1,0)).1 := axis.unique (col.sub_const c.1)
  have inv : ((fderiv ℝ f (c,b.1)).comp (.inr ℝ Plane ℝ)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ pos.ne'),ContinuousLinearMap.ext_ring ?_⟩
    simpa using eq.symm
  let pre := smooth.implicitFunction (by decide) inv
  have preReg : ContDiffAt ℝ 7 pre c := smooth.contDiffAt_implicitFunction (by decide) inv
  refine ⟨⟨pre,smooth.implicitFunction_apply_self (by decide) inv,preReg.of_le (by decide),?_,?_⟩,preReg⟩
  · filter_upwards [smooth.eventually_apply_implicitFunction (by decide) inv] with p hp
    exact sub_eq_zero.mp (hp.trans (sub_self _))
  · have back : ContinuousAt (fun u : Plane => (target q u,u.1)) b :=
      (reg.continuousAt.fst.prodMk continuousAt_snd).prodMk continuousAt_fst
    filter_upwards [back.tendsto.eventually (smooth.eventually_apply_eq_iff_implicitFunction (by decide) inv)] with z hz
    exact hz.mp (by simp [f,c,target])

theorem target_height_c7 {q : Plane→Plane} {b : Plane} (g : TargetChart q b)
    (reg : ContDiffAt ℝ 7 q b) (smooth : ContDiffAt ℝ 7 g.phase (target q b)) :
    ContDiffAt ℝ 7 g.height (target q b) := by
  have eq : (g.phase (target q b),(target q b).2)=b := Prod.ext g.atTarget rfl
  exact (eq ▸ reg.snd).comp (f := fun p : Plane => (g.phase p,p.2)) (target q b)
    (smooth.prodMk contDiffAt_snd)

theorem scaled_projection_positive {L t : ℝ} (rp : 0<r)
    (arc : SectionArc T J φ U w d r h L C S (a L) (N L))
    {i : ℕ} (hi : i≤N L+1) (ht : t∈Icc (3*U.δ/4) (a L))
    (reg : ContDiffAt ℝ 7 (scaledPhase T J φ w d r h S i) (t,L)) :
    0<(fderiv ℝ (scaledPhase T J φ w d r h S i) (t,L) (1,0)).1 := by
  let x := fun j s => (arcCoordinates T J φ w d r h L S j s).1
  let q := scaledPhase T J φ w d r h S i
  have col := (reg.differentiableAt (by decide)).hasFDerivAt.fst.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t L))
  have same : (fun s : ℝ => (q (s,L)).1*r)=x i := by
    funext s
    change radius w (arcPoint T J φ w d r h L S i s)/r*r=radius w (arcPoint T J φ w d r h L S i s)
    field_simp [rp.ne']
  have d := col.mul_const r
  change HasDerivAt (fun s => (q (s,L)).1*r) ((fderiv ℝ q (t,L) (1,0)).1*r) t at d
  rw [same] at d
  have p : 0<deriv (x i) t := by
    by_cases h : i≤N L
    · exact (arc.distortion i h t ht).1
    · have eq : i=N L+1 := by omega
      obtain ⟨pos,_,range⟩ := arc.distortion (N L) le_rfl t ht
      have lo : (1/2:ℝ)≤deriv (x (N L+1)) t/deriv (x (N L)) t := range.1
      rw [eq]
      change 0<deriv (x (N L)) t at pos
      linarith only [(le_div_iff₀ pos).mp lo,pos]
  rw [d.deriv] at p
  exact pos_of_mul_pos_left p rp.le

/-- The scaled graph height is the actual divided image at its own
target, and its longitudinal derivative is bounded on the entire
closed phase interval, including the two launch endpoints. -/
theorem scaled_spatial_column {L t : ℝ} {i : ℕ} (rp : 0<r) (δp : 3*U.δ/4<a L)
    (arc : SectionArc T J φ U w d r h L C S (a L) (N L)) (hi : i≤N L+1) (ht : t∈Icc (3*U.δ/4) (a L))
    (reg : ContDiffAt ℝ 7 (scaledPhase T J φ w d r h S i) (t,L))
    (g : TargetChart (scaledPhase T J φ w d r h S i) (t,L)) :
    |fderiv ℝ g.height (target (scaledPhase T J φ w d r h S i) (t,L)) (1,0)|≤C*r := by
  let q := scaledPhase T J φ w d r h S i
  let A := fderiv ℝ q (t,L) (1,0)
  have pos : 0<A.1 := scaled_projection_positive rp arc hi ht reg
  have col := (reg.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t L))
  have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t col
  have dv := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t col
  have est := chord_columns δp ht dx dv (fun s hs => arc.divided i hi t ht s hs)
  have e := (g.columns (reg.of_le (by decide)) pos).1
  change _=A.2/A.1 at e
  change |A.2|≤C*r*|A.1| at est
  rw [e,abs_div,abs_of_pos pos,div_le_iff₀ pos]
  exact est.trans_eq (by rw [abs_of_pos pos])

theorem target_height_value {q : Plane→Plane} {b : Plane} (g : TargetChart q b) :
    g.height (target q b)=(q b).2 := by
  unfold TargetChart.height
  rw [g.atTarget]
  rfl

/-- The higher target chart at the initial phase agrees on an open
neighbourhood with precisely the supplied collar graph. -/
theorem scaled_launch_jet (rp : 0<r) (r1 : r≤1) (joint : boundedJointJet 7 B S)
    {b : Plane} (g : TargetChart (scaledPhase T J φ w d r h S 0) b) :
    ∀ k≤7, ‖iteratedFDeriv ℝ k g.height (target (scaledPhase T J φ w d r h S 0) b)‖≤B := by
  let q := scaledPhase T J φ w d r h S 0
  let p := target q b
  let D : Plane→L[ℝ] Plane :=
    ((outward w*r) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have Dn : ‖D‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    apply norm_prod_le_iff.mpr
    refine ⟨?_,norm_snd_le v⟩
    change |outward w*r*v.1|≤_
    rw [abs_mul,abs_mul,show |outward w|=1 by cases w <;> norm_num [outward],one_mul,abs_of_pos rp]
    exact (mul_le_of_le_one_left (abs_nonneg _) r1).trans (norm_fst_le v)
  have germ : g.height =ᶠ[𝓝 p] S ∘ D := by
    filter_upwards [g.right] with u hu
    change (q (g.phase u,u.2)).1=u.1 at hu
    rw [show q=fun b => (b.1/r,S (base w b.2 b.1)) from scaledPhase_zero rp] at hu
    have ph : g.phase u=r*u.1 := by dsimp only at hu; linarith only [(div_eq_iff rp.ne').mp hu]
    change (q (g.phase u,u.2)).2=S (D u)
    rw [show q=fun b => (b.1/r,S (base w b.2 b.1)) from scaledPhase_zero rp,ph]
    apply congrArg S
    apply Prod.ext
    · change outward w*(r*u.1)=outward w*r*u.1; ring
    · rfl
  intro k hk
  rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds]
  have eq : (S ∘ D)=fun v => S (0+D v) := by funext v; simp
  rw [eq]
  have e := affine_jet_norm (g := S) (L := D) (c := 0) (x := p) (k := k)
    (by rw [zero_add]; exact joint.1.contDiffAt.of_le (by exact_mod_cast hk))
    ((norm_nonneg _).trans (joint.2 (D p) 0 (by decide)))
    (by rw [zero_add]; exact joint.2 _ k hk) Dn
  simpa using e

/-- Fixed-target graph law for two consecutive physical phase images.
The two local inverse charts have the same launch b. -/
theorem scaled_graph_law (rp : 0<r) {i : ℕ} {b : Plane}
    (g : TargetChart (scaledPhase T J φ w d r h S i) b)
    (k : TargetChart (scaledPhase T J φ w d r h S (i+1)) b) :
    (fun z => k.height (bridgeBase T J φ w d r h (z,g.height z))) =ᶠ[
      𝓝 (target (scaledPhase T J φ w d r h S i) b)]
      fun z => bridgeNormal T J φ w d r h (z,g.height z) := by
  let q := scaledPhase T J φ w d r h S
  let p := target (q i) b
  let lift := fun z : Plane => (g.phase z,z.2)
  have atB : lift p=b := Prod.ext g.atTarget rfl
  have near : Tendsto lift (𝓝 p) (𝓝 b) := atB ▸ (g.smooth.continuousAt.prodMk continuousAt_snd).tendsto
  filter_upwards [g.right,near.eventually k.on_image] with z hz hk
  have hit : target (q i) (lift z)=z := Prod.ext hz rfl
  have inp : phaseInput (q i) (lift z)=(z,g.height z) := Prod.ext hit rfl
  have law := scaled_phase_step (T := T) (J := J) (φ := φ) (w := w)
    (d := d) (h := h) (S := S) rp i (lift z)
  dsimp only at law
  change bridgeBase T J φ w d r h (phaseInput (q i) (lift z))=target (q (i+1)) (lift z) ∧
    bridgeNormal T J φ w d r h (phaseInput (q i) (lift z))=(q (i+1) (lift z)).2 at law
  rw [inp] at law
  rw [law.1,law.2]
  exact hk

end
end RKPilot.SmallStep.CompactFold.AdmissionJets
