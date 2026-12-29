module
public import RKPilot.GeneralTableau.AdmissionBridgeFlowLimit
import all RKPilot.GeneralTableau.Collar

/-! A single positive-step family retains the genuine completed-collar
limit and its bridge on the same ultrafilter. Tangency is proved first
at the fixed strict interior targets, then at the closed faces by
continuity. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.AdmissionJets
open Set Filter Metric Physical ReferenceJets FlowLimit CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning
open scoped ContDiff Topology
noncomputable section

theorem closed_property_on_closure {s t : Set ℝ} {Z : Set Plane} {f : ℝ→Plane}
    (sub : s⊆t) (dense : t⊆closure s) (reg : ContinuousOn f t) (closed : IsClosed Z)
    (law : MapsTo f s Z) : MapsTo f t Z := by
  intro x hx
  have : NeBot (𝓝[s] x) := mem_closure_iff_nhdsWithin_neBot.mp (dense hx)
  exact closed.mem_of_tendsto ((reg x hx).mono_left (nhdsWithin_mono _ sub))
    ((show ∀ᶠ v in 𝓝[s] x, v∈s from self_mem_nhdsWithin).mono fun v hv => law hv)

theorem paste_interior_closure {δ : ℝ} (δp : 0<δ) (w : Wing) :
    closure {x : ℝ | outward w*x∈Ioo 0 (2*δ)}=collar δ w ∪ bridge δ w := by
  rw [paste_interval δ δp]
  cases w
  · rw [show {x : ℝ | outward Wing.attracting*x∈Ioo 0 (2*δ)}=Ioo (-2*δ) 0 by
      ext x; simp only [mem_ofPred_eq,outward,mem_Ioo,neg_one_mul]
      constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]]
    exact closure_Ioo (by linarith)
  · simpa only [outward,one_mul,ofPred_mem_eq] using closure_Ioo (a := (0:ℝ)) (b := 2*δ) (by linarith)

theorem collar_interior_closure {δ : ℝ} (δp : 0<δ) (w : Wing) :
    closure {x : ℝ | outward w*x∈Ioo (δ/2) (2*δ)}=collar δ w := by
  cases w
  · rw [show {x : ℝ | outward Wing.attracting*x∈Ioo (δ/2) (2*δ)}=Ioo (-2*δ) (-δ/2) by
      ext x; simp only [mem_ofPred_eq,outward,mem_Ioo,neg_one_mul]
      constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]]
    exact closure_Ioo (by linarith)
  · simpa only [outward,one_mul,ofPred_mem_eq,collar] using closure_Ioo (a := (δ/2:ℝ)) (b := 2*δ) (by linarith)

variable {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ→ℝ}
  {U : Uniform} {w : Wing} {d r A E M W C K Q ℓ B D P Bt Kf : ℝ}
  {h : ℕ→ℝ} {S : ℕ→Plane→ℝ} {e : ℕ→Plane≃ₜ Plane}
  {a : ℕ→ℝ→ℝ} {N : ℕ→ℝ→ℕ} {y : ℕ→ℝ→ℝ}

set_option maxHeartbeats 2600000 in
/-- The actual high-jet collar limit and the actual glued bridge limit
use precisely the same selected numerical witnesses and ultrafilter.
The original collar speed bounds are retained; on the full wing the
proved speed bound here is [r²/16,3r²]. -/
theorem flow_bridge_of_actual_steps (u : Ultrafilter ℕ)
    (valid : U.valid) (region : U.stageRegion=ball 0 d) (graphRegion : U.graphRegion=ball 0 (d/2))
    (lo : U.driftLo=1/16) (hi : U.driftHi=1) (dp : 0<d)
    (rp : 0<r) (r1 : r≤1) (B0 : 0≤B) (D0 : 0≤D) (P0 : 0≤P) (Kf0 : 0≤Kf)
    (rows : A06.RowBound T.1 Bt) (inv : A06.RowBound (inverseTable T).1 Bt)
    (wt : ∑ i, |T.2.1 i|≤Bt) (ord : orderTwo T)
    (bound : ∀ L∈Icc U.Llo U.Lhi, ∀ p, ‖p‖≤d → ‖vector J (r^2) (r^2*L) p‖≤Kf)
    (lip : ∀ L∈Icc U.Llo U.Lhi, ∀ p q, ‖p‖≤d → ‖q‖≤d →
      ‖vector J (r^2) (r^2*L) p-vector J (r^2) (r^2*L) q‖≤Kf*‖p-q‖)
    (curve : ∀ x, |x|<3*U.δ → JetBound (𝕜 := ℝ) 7 P φ x)
    (hp : ∀ i, 0<h i) (hlim : Tendsto h (u : Filter ℕ) (𝓝 0))
    (small : ∀ i, U.driftHi*h i*r^2<U.δ/8)
    (seed : ∀ i, HighBridgeSeed T J φ U w d r (h i) A E M W C K Q ℓ B (S i) (e i) (a i) (N i) (y i))
    (jets : ∀ i, ∀ L∈Icc U.Llo U.Lhi, ∀ t∈Icc (3*U.δ/4) (a i L), ∀ k≤N i L+1,
      let q := scaledPhase T J φ w d r (h i) (S i) k
      ∃ c : TargetChart q (t,L), ContDiffAt ℝ 7 c.phase (target q (t,L)) ∧
        ContDiffAt ℝ 7 c.height (target q (t,L)) ∧
        ∀ m≤7, ‖iteratedFDeriv ℝ m c.height (target q (t,L))‖≤D)
    (room : ∀ i, ∀ x∈collar U.δ w ∪ bridge U.δ w, ∀ L∈Icc U.Llo U.Lhi,
      ‖(x,gluedHeight T J φ U w d r (h i) (S i) (a i) (N i) (outward w*x,L))‖≤3*d/8) :
    ∃ Sf g : Plane→ℝ, FlowCollarData J U φ w d r B Sf ∧
      (∀ p∈collar U.δ w ×ˢ Icc U.Llo U.Lhi, g p=φ p.1+r^2*Sf p) ∧
      jetBounds (Function.curry g) (bridge U.δ w) (Icc U.Llo U.Lhi) 4 2 (fun i => (P+max B D)/r^(i-2)) ∧
      (∀ x∈collar U.δ w ∪ bridge U.δ w, ∀ L∈Icc U.Llo U.Lhi, ‖(x,g (x,L))‖≤3*d/8 ∧
        let v := parts J (r^2) (r^2*L) (x,g (x,L))
        r^2*v.2=derivWithin (fun t => g (t,L)) (collar U.δ w ∪ bridge U.δ w) x*v.1 ∧
          v.1∈Icc (r^2/16) (3*r^2)) ∧
      (∀ p, Tendsto (fun i => S i p) (u : Filter ℕ) (𝓝 (Sf p))) ∧
      (∀ p∈(collar U.δ w ∪ bridge U.δ w) ×ˢ Icc U.Llo U.Lhi,
        Tendsto (fun i => gluedHeight T J φ U w d r (h i) (S i) (a i) (N i) (outward w*p.1,p.2))
          (u : Filter ℕ) (𝓝 (g p))) ∧
      ∀ Sf' : Plane→ℝ, (∀ p, Tendsto (fun i => S i p) (u : Filter ℕ) (𝓝 (Sf' p))) → Sf'=Sf := by
  let I := collar U.δ w ∪ bridge U.δ w
  let Λ := Icc U.Llo U.Lhi
  let s := I ×ˢ Λ
  let f := fun i (p : Plane) => gluedHeight T J φ U w d r (h i) (S i) (a i) (N i) (outward w*p.1,p.2)
  let J₀ := P+max B D*(1/r)^7
  have J0 : 0≤J₀ := by dsimp [J₀]; positivity
  have uniX := paste_unique valid.1 w
  have uniL : UniqueDiffOn ℝ Λ := uniqueDiffOn_Icc valid.2.1
  have uni := uniX.prod uniL
  have conv : Convex ℝ s := (paste_convex valid.1 w).prod (convex_Icc ..)
  have smooth (i : ℕ) : ContDiffOn ℝ 7 (f i) s ∧
      ∀ p∈s, ∀ k≤7, ‖iteratedFDerivWithin ℝ k (f i) s p‖≤J₀ :=
    (seed i).paste_joint valid rp r1 B0 P0 (small i) curve (jets i)
  obtain ⟨Sf,Sreg,Sbd,Slim,_⟩ := global_joint_limit u 6 B0 (fun i => (seed i).joint.1) (fun i => (seed i).joint.2)
  obtain ⟨g,gReg,gBound,gLim,gJets⟩ := convex_joint_limit (f := f) u 6 conv uni J0
    (fun i => (smooth i).1) (fun i => (smooth i).2)
  have same (p : Plane) (hp : p∈collar U.δ w ×ˢ Λ) : g p=φ p.1+r^2*Sf p := by
    have eq : ∀ i, f i p=φ p.1+r^2*S i p := by
      intro i
      have cut : U.δ/2≤outward w*p.1 := by
        have h := hp.1
        cases w <;> simp only [collar,mem_Icc,outward,neg_one_mul,one_mul] at h ⊢ <;> linarith only [h.1,h.2]
      have back : outward w*(outward w*p.1)=p.1 := by cases w <;> simp [outward]
      simp [f,gluedHeight,not_lt_of_ge cut,collarHeight,base,back]
    exact tendsto_nhds_unique (gLim p ⟨Or.inl hp.1,hp.2⟩)
      ((((Slim p).const_mul (r^2)).const_add (φ p.1)).congr' (Eventually.of_forall fun i => (eq i).symm))
  have bridgeUni := bridge_unique valid.1 w
  let t := bridge U.δ w ×ˢ Λ
  have sub : t⊆s := fun p hp => ⟨Or.inr hp.1,hp.2⟩
  have tUni := bridgeUni.prod uniL
  have readback : jetBounds (Function.curry g) (bridge U.δ w) Λ 4 2 (fun i => (P+max B D)/r^(i-2)) := by
    apply mixed_of_joint_limit (g := Function.curry g) (f := fun i => Function.curry (f i)) u bridgeUni uniL (gReg.mono sub)
      (fun i => ((smooth i).1.of_le (by decide : (6:ℕ∞ω)≤7)).mono sub)
    · intro p hp k hk
      have eg := iteratedFDerivWithin_subset sub tUni uni (gReg.of_le (by exact_mod_cast hk)) hp
      rw [show Function.uncurry (Function.curry g)=g from rfl,eg]
      exact (gJets p (sub hp) k hk).congr' (Eventually.of_forall fun i =>
        (iteratedFDerivWithin_subset sub tUni uni ((smooth i).1.of_le (by exact_mod_cast (show k≤7 by omega))) hp).symm)
    · intro i
      exact (seed i).glued_mixed valid rp r1 B0 D0 P0 (small i) curve (jets i)
  have limitRoom (x : ℝ) (hx : x∈I) (L : ℝ) (hl : L∈Λ) : ‖(x,g (x,L))‖≤3*d/8 :=
    le_of_tendsto (tendsto_const_nhds.prodMk_nhds (gLim (x,L) ⟨hx,hl⟩)).norm
      (Eventually.of_forall fun i => room i x hx L hl)
  have gf (p : Plane) (hp : p∈s) :
      Tendsto (fun i => fderivWithin ℝ (f i) s p (1,0)) (u : Filter ℕ)
        (𝓝 (fderivWithin ℝ g s p (1,0))) := by
    let v : Fin 1→Plane := fun _ => (1,0)
    have t := (continuous_eval_const v).tendsto _ |>.comp (gJets p hp 1 (by decide))
    have eq (g : Plane→ℝ) : iteratedFDerivWithin ℝ 1 g s p v=fderivWithin ℝ g s p (1,0) :=
      iteratedFDerivWithin_one_apply (uni p hp) v
    change Tendsto (fun i => iteratedFDerivWithin ℝ 1 (f i) s p v) (u : Filter ℕ)
      (𝓝 (iteratedFDerivWithin ℝ 1 g s p v)) at t
    rw [eq g] at t
    exact t.congr' (Eventually.of_forall fun i => eq (f i))
  let V := fun L => vector J (r^2) (r^2*L)
  let Pₓ := fun x L => (x,g (x,L))
  let Fₓ := fun x L => V L (Pₓ x L)
  let col := fun x L => fderivWithin ℝ g s (x,L) (1,0)
  let F := fun L x => ((Fₓ x L).2-col x L*(Fₓ x L).1,(Fₓ x L).1)
  have hνlim : Tendsto (fun i => h i*r^2) (u : Filter ℕ) (𝓝 0) := by simpa using hlim.mul_const (r^2)
  have outer (x L : ℝ) (hl : L∈Λ) (lower : U.δ/2<outward w*x) (upper : outward w*x<2*U.δ) :
      F L x∈{0} ×ˢ Icc (r^2/16) (r^2) := by
    have hx : x∈I := (outward_mem_paste valid.1 w).mpr ⟨by linarith only [lower,valid.1],upper.le⟩
    have near : ∀ᶠ i in (u : Filter ℕ), h i*r^2<min (outward w*x-U.δ/2) (2*U.δ-outward w*x) :=
      hνlim.eventually (gt_mem_nhds (lt_min (sub_pos.mpr lower) (sub_pos.mpr upper)))
    have actual : ∀ᶠ i in (u : Filter ℕ), ∃ v∈I, branch T (V L) (ball 0 d) 1 (h i) (x,f i (x,L)) (v,f i (v,L)) ∧
        1*(v-x)∈Icc ((r^2/16)*h i) (r^2*h i) := by
      filter_upwards [near] with i hi'
      obtain ⟨v,hv,br,dr⟩ := (seed i).outer_step valid lo hi rp (hp i) (x := x) hl
        (by linarith only [(lt_min_iff.mp hi').1]) (by linarith only [(lt_min_iff.mp hi').2])
      exact ⟨v,hv,region ▸ br,⟨by linarith only [dr.1],by linarith only [dr.2]⟩⟩
    have law := tangent_of_glued_steps (f := f) (g := g) u hx hl conv uni (by norm_num) (by positivity) Kf0 J0
      rows wt ord (bound L hl) (lip L hl) hp hlim
      (fun i => (smooth i).1.of_le (by decide)) (fun i p hp => (smooth i).2 p hp 2 (by decide))
      (fun i => (room i x hx L hl).trans (by linarith only [dp])) (gLim (x,L) ⟨hx,hl⟩) (gf (x,L) ⟨hx,hl⟩) actual
    exact ⟨sub_eq_zero.mpr law.1,law.2⟩
  have inner (x L : ℝ) (hl : L∈Λ) (positive : 0<outward w*x) (upper : outward w*x<3*U.δ/4) :
      F L x∈{0} ×ˢ Icc (r^2/16) (3*r^2) := by
    have hx : x∈I := (outward_mem_paste valid.1 w).mpr ⟨positive.le,by linarith only [upper,valid.1]⟩
    have t₀ : Tendsto (fun i => 3*(h i*r^2)) (u : Filter ℕ) (𝓝 0) := by simpa using hνlim.const_mul 3
    have actual : ∀ᶠ i in (u : Filter ℕ), ∃ v∈I, branch (oriented T w) (V L) (ball 0 d) w.sign (h i) (x,f i (x,L)) (v,f i (v,L)) ∧
        w.sign*(v-x)∈Icc ((r^2/16)*h i) ((3*r^2)*h i) := by
      filter_upwards [t₀.eventually (gt_mem_nhds positive)] with i hi'
      obtain ⟨v,hv,br,dr⟩ := (seed i).inner_step valid rp (hp i) (small i) curve hl upper hi'
      exact ⟨v,hv,region ▸ br,⟨by nlinarith only [dr.1,mul_pos (hp i) (sq_pos_of_pos rp)],by linarith only [dr.2]⟩⟩
    obtain ⟨row,_,weights,order⟩ := oriented_bounds T w ord rows inv wt
    have law := tangent_of_glued_steps (f := f) (g := g) u hx hl conv uni (by cases w <;> norm_num [Wing.sign])
      (by positivity) Kf0 J0 row weights order (bound L hl) (lip L hl) hp hlim
      (fun i => (smooth i).1.of_le (by decide)) (fun i p hp => (smooth i).2 p hp 2 (by decide))
      (fun i => (room i x hx L hl).trans (by linarith only [dp])) (gLim (x,L) ⟨hx,hl⟩) (gf (x,L) ⟨hx,hl⟩) actual
    exact ⟨sub_eq_zero.mpr law.1,law.2⟩
  have cont (L : ℝ) (hl : L∈Λ) : ContinuousOn (F L) I := by
    have insert : MapsTo (fun x : ℝ => (x,L)) I s := fun x hx => ⟨hx,hl⟩
    have reg : ContinuousOn (fun x => Pₓ x L) I := continuous_id.continuousOn.prodMk
      (gReg.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn insert)
    have lipV : ContinuousOn (V L) (closedBall 0 d) := by
      apply (LipschitzOnWith.of_dist_le_mul (K := ⟨Kf,Kf0⟩) _).continuousOn
      intro p hp q hq
      rw [dist_eq_norm,dist_eq_norm]
      exact lip L hl p q (mem_closedBall_zero_iff.mp hp) (mem_closedBall_zero_iff.mp hq)
    have vc : ContinuousOn (fun x => Fₓ x L) I := lipV.comp reg
      (fun x hx => mem_closedBall_zero_iff.mpr ((limitRoom x hx L hl).trans (by linarith only [dp])))
    have colc : ContinuousOn (fun x => col x L) I :=
      (ContinuousLinearMap.apply ℝ ℝ (1,0)).continuous.comp_continuousOn
        (((gReg.fderivWithin (m := 5) uni (by norm_num)).continuousOn).comp
          (continuous_id.prodMk continuous_const).continuousOn insert)
    exact (vc.snd.sub (colc.mul vc.fst)).prodMk vc.fst
  have all (x : ℝ) (hx : x∈I) (L : ℝ) (hl : L∈Λ) : F L x∈{0} ×ˢ Icc (r^2/16) (3*r^2) := by
    let V := {x : ℝ | outward w*x∈Ioo 0 (2*U.δ)}
    have cl : closure V=I := paste_interior_closure valid.1 w
    apply closed_property_on_closure (s := V) (subset_closure.trans cl.le) cl.ge (cont L hl)
      (isClosed_singleton.prod isClosed_Icc) _ hx
    intro x hx
    change outward w*x∈Ioo 0 (2*U.δ) at hx
    by_cases h : outward w*x<3*U.δ/4
    · exact inner x L hl hx.1 h
    · obtain ⟨e,sp⟩ := outer x L hl (by linarith only [not_lt.mp h,valid.1]) hx.2
      exact ⟨e,sp.1,sp.2.trans (by nlinarith only [sq_nonneg r])⟩
  have onCollar (x : ℝ) (hx : x∈collar U.δ w) (L : ℝ) (hl : L∈Λ) : F L x∈{0} ×ˢ Icc (r^2/16) (r^2) := by
    let V := {x : ℝ | outward w*x∈Ioo (U.δ/2) (2*U.δ)}
    have cl : closure V=collar U.δ w := collar_interior_closure valid.1 w
    exact closed_property_on_closure (s := V) (subset_closure.trans cl.le) cl.ge
      ((cont L hl).mono (subset_union_left)) (isClosed_singleton.prod isClosed_Icc)
      (fun x hx => outer x L hl hx.1 hx.2) hx
  have sj : boundedJointJet 6 B Sf := ⟨Sreg,Sbd⟩
  have collMixed : jetBounds (fun x L => (φ x+r^2*Sf (x,L))-φ x) (collar U.δ w) Λ 4 2 (fun _ => B*r^2) := by
    apply literal_mixed_bounds (n := 6) (f := fun p => r^2*Sf p) (by decide)
      (collar_uniqueDiff valid w) uniL
    · intro p hp; change φ p.1+r^2*Sf p-φ p.1=r^2*Sf p; ring
    · exact scaled_joint_jet sj
  have derivSlice (x : ℝ) (hx : x∈I) (L : ℝ) (hl : L∈Λ) :
      derivWithin (fun v => g (v,L)) I x=col x L :=
    (partial_within_column (g := Function.curry g) uniX uniL (gReg.differentiableOn (by decide)) true (show (x,L)∈s from ⟨hx,hl⟩))
  have flowCollar : FlowCollarData J U φ w d r B Sf := by
    refine ⟨sj,collMixed,?_,?_⟩
    · intro p hp
      have b := limitRoom p.1 (Or.inl hp.1) p.2 hp.2
      rw [same p hp] at b
      refine ⟨b,?_⟩
      rw [graphRegion,mem_ball_zero_iff]
      exact b.trans_lt (by linarith only [dp])
    · intro x hx L hl
      have eq : derivWithin (fun v => φ v+r^2*Sf (v,L)) (collar U.δ w) x=col x L := by
        have df := (gReg.differentiableOn (by decide) (x,L) ⟨Or.inl hx,hl⟩).hasFDerivWithinAt
        have sl := df.comp_hasDerivWithinAt x (((hasDerivAt_id' x).prodMk (hasDerivAt_const x L)).hasDerivWithinAt)
          (show MapsTo (fun v : ℝ => (v,L)) (collar U.δ w) s from fun v hv => ⟨Or.inl hv,hl⟩)
        exact (HasDerivWithinAt.congr sl (fun v hv => (same (v,L) ⟨hv,hl⟩).symm) ((same (x,L) ⟨hx,hl⟩).symm)).derivWithin
          (collar_uniqueDiff valid w x hx)
      have a := onCollar x hx L hl
      have eqp : collarGraphPoint φ (r^2) Sf (x,L)=Pₓ x L := Prod.ext rfl (same (x,L) ⟨hx,hl⟩).symm
      change (V L (collarGraphPoint φ (r^2) Sf (x,L))).2=
        derivWithin (fun x => φ x+r^2*Sf (x,L)) (collar U.δ w) x*(V L (collarGraphPoint φ (r^2) Sf (x,L))).1 ∧ _
      rw [eqp,eq,lo,hi,one_mul]
      rw [show (1:ℝ)/16*r^2=r^2/16 by ring]
      exact ⟨sub_eq_zero.mp a.1,a.2.1,a.2.2⟩
  refine ⟨Sf,g,flowCollar,same,readback,?_,Slim,gLim,fun Sf' eq => funext fun p => tendsto_nhds_unique (eq p) (Slim p)⟩
  intro x hx L hl
  have law := all x hx L hl
  refine ⟨limitRoom x hx L hl,?_,law.2⟩
  rw [derivSlice x hx L hl]
  exact sub_eq_zero.mp law.1

end
end RKPilot.SmallStep.CompactFold.AdmissionJets
