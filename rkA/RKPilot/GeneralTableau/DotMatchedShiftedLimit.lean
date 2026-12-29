module
public import RKPilot.GeneralTableau.DotMatchedShiftedMap
public import RKPilot.GeneralTableau.EnhancedFlowSelection
import all RKPilot.GeneralTableau.Collar

@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Filter Metric Physical ReferenceJets CoupledTransport.SelectedWing OverlapOrbit
  ActualInnerTube InnerProjection BridgeDetuning IndependentWings AdmissionJets
open CommonCompletion ActualDetuningReadback ActualGluedWingReadback
open FlowLimit EnhancedFlow
open scoped ContDiff Topology
noncomputable section


/-! Passage to a fixed reference on the same rectangle as the numerical
admission. The interior argument below uses only the actual forward map.
The closed-face limit follows AdmissionBridgeLimitGraphs and AdmissionBridgeFlowWing. -/

theorem ShiftedPaste.paste_joint {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ→ℝ}
    {U : Uniform} {w : Wing} {d r h B σ E Kₑ K C D P : ℝ}
    {S : Plane→ℝ} {e : Plane≃ₜ Plane} {a : ℝ→ℝ} {N : ℝ→ℕ} {y : ℝ→ℝ}
    (g : ShiftedPaste T J φ U w d r h B σ E Kₑ K C D S e a N y)
    (valid : U.valid) (rp : 0<r) (r1 : r≤1) (B0 : 0≤B) (P0 : 0≤P)
    (sp : 0<σ)
    (curve : ∀ x, |x|<3*U.δ → JetBound (𝕜 := ℝ) 7 P φ x) :
    let s := (collar U.δ w ∪ bridge U.δ w) ×ˢ Icc U.Llo U.Lhi
    let f := fun q : Plane => gluedHeight T J φ U w d r h S a N (outward w*q.1,q.2)
    ContDiffOn ℝ 7 f s ∧
      ∀ q∈s, ∀ k≤7, ‖iteratedFDerivWithin ℝ k f s q‖≤P+max B D*(1/r)^7 := by
  apply physical_joint_from_local w rp r1 (B0.trans (le_max_left ..)) P0
    ((paste_unique valid.1 w).prod (uniqueDiffOn_Icc valid.2.1))
  · intro q hq
    have x : |q.1|≤2*U.δ := by
      rcases hq.1 with hc|hb
      · exact collar_coordinate_bound valid w hc
      · exact (bridge_coordinate_bound valid w hb).trans (by linarith only [valid.1])
    exact curve q.1 (x.trans_lt (by linarith only [valid.1]))
  · exact g.paste_local valid rp r1 B0 sp

def pasteInterior {n : ℕ} {ρ : Radii} (T : Table n) (J : Data ρ) (φ : ℝ→ℝ) (U : Uniform)
    (w : Wing) (d r h : ℝ) (S : Plane→ℝ) (a : ℝ→ℝ) (N : ℝ→ℕ) :=
  let I := collar U.δ w ∪ bridge U.δ w
  let f := fun x L => gluedHeight T J φ U w d r h S a N (outward w*x,L)
  ∀ x∈I, ∀ L∈Icc U.Llo U.Lhi, 3*(h*r^2)<outward w*x → 3*(h*r^2)<2*U.δ-outward w*x →
    ∃ v∈I, branch T (vector J (r^2) (r^2*L)) U.stageRegion 1 h (x,f x L) (v,f v L) ∧
      1*(v-x)∈Icc ((r^2/16)*h) ((3*r^2)*h)

theorem pasteInterior_of_map {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ→ℝ} {U : Uniform}
    {d r h cap : ℝ} {S : Wing→Plane→ℝ} {a : Wing→ℝ→ℝ} {N : Wing→ℝ→ℕ}
    (valid : U.valid) (lo : U.driftLo=1/16)
    (ok : mapOK (bridgeAdmissionGeometry U cap) φ J T r h (gluedSelection T J φ U d r h S a N)) (w : Wing) :
    pasteInterior T J φ U w d r h (S w) (a w) (N w) := by
  let I := collar U.δ w ∪ bridge U.δ w
  intro x hx L hl lb ub
  obtain ⟨⟨out,step,_⟩,_,forward,_⟩ := ok.2 w x hx L hl
  obtain ⟨a₁,a₂,paste⟩ := forward out step
  change U.driftLo*h*r^2 ≤ out.1-x at a₁
  change out.1-x ≤ 3*h*r^2 at a₂
  rw [lo] at a₁
  have ho : out.1∈I := by
    apply (outward_mem_paste valid.1 w).mpr
    cases w <;> simp only [outward,neg_one_mul,one_mul] at lb ub ⊢ <;>
      constructor <;> nlinarith only [a₁,a₂,lb,ub]
  refine ⟨out.1,ho,?_,by constructor <;> linarith only [a₁,a₂]⟩
  have eq := paste ho
  change out=(out.1,(gluedSelection T J φ U d r h S a N).paste U.δ w out.1 L) at eq
  change branch T (vector J (r^2) (r^2*L)) U.stageRegion 1 h
    (x,(gluedSelection T J φ U d r h S a N).paste U.δ w x L) out at step
  rw [gluedSelection_paste] at eq step
  rw [eq] at step
  exact step

variable {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ→ℝ}
  {U : Uniform} {w : Wing} {d r σ E Kₑ K C B D P Bt Kf : ℝ}
  {h : ℕ→ℝ} {S : ℕ→Plane→ℝ} {e : ℕ→Plane≃ₜ Plane}
  {a : ℕ→ℝ→ℝ} {N : ℕ→ℝ→ℕ} {y : ℕ→ℝ→ℝ}
  {Sf : Plane→ℝ}

set_option maxHeartbeats 2200000 in
theorem shifted_limit (u : Ultrafilter ℕ)
    (valid : U.valid) (sp : 0<σ) (region : U.stageRegion=ball 0 d) (dp : 0<d)
    (rp : 0<r) (r1 : r≤1) (B0 : 0≤B) (D0 : 0≤D) (P0 : 0≤P) (Kf0 : 0≤Kf)
    (rows : A06.RowBound T.1 Bt)
    (wt : ∑ i, |T.2.1 i|≤Bt) (ord : orderTwo T)
    (bound : ∀ L∈Icc U.Llo U.Lhi, ∀ p, ‖p‖≤d → ‖vector J (r^2) (r^2*L) p‖≤Kf)
    (lip : ∀ L∈Icc U.Llo U.Lhi, ∀ p q, ‖p‖≤d → ‖q‖≤d →
      ‖vector J (r^2) (r^2*L) p-vector J (r^2) (r^2*L) q‖≤Kf*‖p-q‖)
    (curve : ∀ x, |x|<3*U.δ → JetBound (𝕜 := ℝ) 7 P φ x)
    (hp : ∀ i, 0<h i) (hlim : Tendsto h (u : Filter ℕ) (𝓝 0))
    (seed : ∀ i, ShiftedPaste T J φ U w d r (h i) B σ E Kₑ K C D (S i) (e i) (a i) (N i) (y i))
    (inside : ∀ i, pasteInterior T J φ U w d r (h i) (S i) (a i) (N i))
    (Slim : ∀ p, Tendsto (fun i => S i p) (u : Filter ℕ) (𝓝 (Sf p)))
    (room : ∀ i, ∀ x∈collar U.δ w ∪ bridge U.δ w, ∀ L∈Icc U.Llo U.Lhi,
      ‖(x,gluedHeight T J φ U w d r (h i) (S i) (a i) (N i) (outward w*x,L))‖≤3*d/8) :
    ∃ g : Plane→ℝ,
      (∀ p∈collar U.δ w ×ˢ Icc U.Llo U.Lhi, g p=φ p.1+r^2*Sf p) ∧
      jetBounds (Function.curry g) (bridge U.δ w) (Icc U.Llo U.Lhi) 4 2 (fun i => (P+max B D)/r^(i-2)) ∧
      (∀ x∈collar U.δ w ∪ bridge U.δ w, ∀ L∈Icc U.Llo U.Lhi, ‖(x,g (x,L))‖≤3*d/8 ∧
        let v := parts J (r^2) (r^2*L) (x,g (x,L))
        r^2*v.2=derivWithin (fun t => g (t,L)) (collar U.δ w ∪ bridge U.δ w) x*v.1 ∧
          v.1∈Icc (r^2/16) (3*r^2)) ∧
      (∀ p∈(collar U.δ w ∪ bridge U.δ w) ×ˢ Icc U.Llo U.Lhi,
        Tendsto (fun i => gluedHeight T J φ U w d r (h i) (S i) (a i) (N i) (outward w*p.1,p.2))
          (u : Filter ℕ) (𝓝 (g p))) := by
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
    (seed i).paste_joint valid rp r1 B0 P0 sp curve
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
      exact (seed i).glued_mixed valid rp r1 B0 D0 P0 sp curve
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
  have inner (x L : ℝ) (hl : L∈Λ) (positive : 0<outward w*x) (upper : outward w*x<2*U.δ) :
      F L x∈{0} ×ˢ Icc (r^2/16) (3*r^2) := by
    have hx : x∈I := (outward_mem_paste valid.1 w).mpr ⟨positive.le,upper.le⟩
    have t₀ : Tendsto (fun i => 3*(h i*r^2)) (u : Filter ℕ) (𝓝 0) := by simpa using hνlim.const_mul 3
    have actual : ∀ᶠ i in (u : Filter ℕ), ∃ v∈I, branch T (V L) (ball 0 d) 1 (h i) (x,f i (x,L)) (v,f i (v,L)) ∧
        1*(v-x)∈Icc ((r^2/16)*h i) ((3*r^2)*h i) := by
      filter_upwards [t₀.eventually (gt_mem_nhds positive),t₀.eventually (gt_mem_nhds (sub_pos.mpr upper))] with i hl₁ hl₂
      rw [← region]
      exact inside i x hx L hl hl₁ hl₂
    have law := tangent_of_glued_steps (f := f) (g := g) u hx hl conv uni (by norm_num) (by positivity) Kf0 J0
      rows wt ord (bound L hl) (lip L hl) hp hlim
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
    exact inner x L hl hx.1 hx.2
  have derivSlice (x : ℝ) (hx : x∈I) (L : ℝ) (hl : L∈Λ) :
      derivWithin (fun v => g (v,L)) I x=col x L :=
    (partial_within_column (g := Function.curry g) uniX uniL (gReg.differentiableOn (by decide)) true (show (x,L)∈s from ⟨hx,hl⟩))
  refine ⟨g,same,readback,?_,gLim⟩
  intro x hx L hl
  have law := all x hx L hl
  refine ⟨limitRoom x hx L hl,?_,law.2⟩
  rw [derivSlice x hx L hl]
  exact sub_eq_zero.mp law.1

end
end RKPilot.SmallStep.CompactFold.CommonGeometry
