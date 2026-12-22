module
public import RKPilot.GeneralTableau.ActualCollar
public import RKPilot.SelectedMidpointWing
import all RKPilot.StoppedSelectedWing
import all RKPilot.GeneralTableau.StageMap

/-! The first physical segment of the bridge of Definition 3.3. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold
open Set Metric Physical CoupledTransport.SelectedWing
noncomputable section

namespace OverlapOrbit

/-- Outward physical distance is `u = r z` in the frozen signed chart. -/
def base (w : Wing) (L u : ℝ) : Plane := (outward w*u,L)
def radius (w : Wing) (p : Plane) : ℝ := outward w*p.1
def inward (w : Wing) (e : Plane ≃ₜ Plane) (L u : ℝ) : ℝ := radius w (e (base w L u))

private theorem sign_sq (w : Wing) : outward w*outward w = 1 := by cases w <;> norm_num [outward]
private theorem sign_abs (w : Wing) : |outward w| = 1 := by cases w <;> norm_num [outward]

@[simp] theorem radius_base (w : Wing) (L u : ℝ) : radius w (base w L u) = u := by
  dsimp [base,radius]
  rw [← mul_assoc,sign_sq,one_mul]

private theorem rebase {w : Wing} {p : Plane} {L : ℝ} (hp : p.2 = L) :
    base w L (radius w p) = p := by
  apply Prod.ext _ hp.symm
  dsimp [base,radius]
  rw [← mul_assoc,sign_sq,one_mul]

private theorem base_dist (w : Wing) (L u v : ℝ) : ‖base w L u-base w L v‖ = |u-v| := by
  simp [base,Prod.norm_def,Real.norm_eq_abs,← mul_sub,sign_abs]

private theorem band_inside {U : Uniform} {w : Wing} {σ L u : ℝ}
    (valid : U.valid) (narrow : σ ≤ U.δ/128) (hL : L ∈ Icc U.Llo U.Lhi)
    (hu : u ∈ Icc (U.δ/2-σ) U.δ) : base w L u ∈ normalBase U w := by
  obtain ⟨ul,ur⟩ := hu
  obtain ⟨ll,lr⟩ := hL
  have dp := valid.1
  constructor
  · change |outward w*u-(-w.sign*(5*U.δ/4))| < 49*U.δ/64
    cases w <;> simp only [outward,Wing.sign,one_mul,neg_one_mul] <;> apply abs_lt.mpr <;> constructor <;> linarith
  · change |L-(U.Llo+U.Lhi)/2| < (U.Lhi-U.Llo)/2+1/4
    apply abs_lt.mpr
    constructor <;> linarith

private theorem in_collar {U : Uniform} (w : Wing) {u L : ℝ} (dp : 0 < U.δ)
    (hu : u ∈ Icc (U.δ/2) U.δ) (hL : L ∈ Icc U.Llo U.Lhi) :
    base w L u ∈ collar U.δ w ×ˢ Icc U.Llo U.Lhi := by
  refine ⟨?_,hL⟩
  obtain ⟨lo,hi⟩ := hu
  cases w <;> simp only [base,outward,collar,mem_Icc,one_mul,neg_one_mul] <;> constructor <;> linarith

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
variable {d ν h A κ C ℓ M B B₂ : ℝ} {a1 : 1 ≤ A} {χ Q : Plane → ℝ}
variable {E : ℝ → Plane ≃ₜ Plane} {P : Plane → ℝ → ℝ}
variable {D : (Plane × ℝ) ≃ₜ (Plane × ℝ)} {S : Plane → ℝ} {e : Plane ≃ₜ Plane}
variable (c : actualNumericalCollar T J φ U w d ν h A κ C ℓ M B B₂ a1 χ Q E P D S e)
include c in
private theorem increment (L u v : ℝ) :
    |(inward w e L u-u)-(inward w e L v-v)| ≤ C*(1+ℓ)*(h*ν)*|u-v| := by
  let b := base w L
  have iden (t) : inward w e L t-t = outward w*((e (b t)).1-(b t).1) := by
    simp only [b,inward,radius,base,mul_sub,← mul_assoc,sign_sq,one_mul]
  rw [iden,iden,← mul_sub,abs_mul,sign_abs,one_mul]
  have col := (norm_fst_le ((e (b u)-b u)-(e (b v)-b v))).trans (c.location.step.inverse.increment (b u) (b v))
  rw [base_dist] at col
  exact col.trans_eq (by ring)

include c in
private theorem collar_drop {L u : ℝ} (hu : base w L u ∈ collar U.δ w ×ˢ Icc U.Llo U.Lhi)
    (flo : U.driftLo = 1/16) (fhi : U.driftHi = 1)
    (small : C*(1+ℓ)*(h*ν) ≤ 1/2) (pos : 0 < h*ν) :
    h*ν/32 ≤ u-inward w e L u ∧ u-inward w e L u ≤ 2*(h*ν) := by
  obtain ⟨lo,hi⟩ := c.drift _ hu
  rw [flo] at lo
  rw [fhi,one_mul] at hi
  cases w with
  | attracting =>
    simp only [inward,radius,base,outward,forwardCollarBase,neg_one_mul] at lo hi ⊢
    constructor <;> linarith only [lo,hi,pos]
  | repelling =>
    let y := e.symm (base .repelling L u)
    have det : y.2 = L := (c.location.faces _ hu).2.2.1
    let v := radius .repelling y
    have ret : inward .repelling e L v = u := by
      unfold inward
      rw [show base .repelling L v = y from rebase det,e.apply_symm_apply,radius_base]
    change 1/16*h*ν ≤ y.1-(base .repelling L u).1 at lo
    change y.1-(base .repelling L u).1 ≤ h*ν at hi
    have low : h*ν/16 ≤ v-u := by simpa [v,radius,base,outward,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using lo
    have high : v-u ≤ h*ν := by simpa [v,radius,base,outward] using hi
    have dv : 0 ≤ v-u := by linarith only [low,pos]
    have a := increment c L v u
    rw [ret,abs_of_nonneg dv] at a
    have err := abs_le.mp (a.trans (mul_le_mul_of_nonneg_right small dv))
    constructor <;> linarith only [err.1,err.2,low,high,pos]

include c in
/-- The selected inward branch on a fixed physical strip crossing the inner collar face.
Every edge has its exact opposite branch in the original stage region. -/
theorem strip {σ L : ℝ} (valid : U.valid) (flo : U.driftLo = 1/16) (fhi : U.driftHi = 1)
    (pos : 0 < h*ν) (kp : 0 ≤ C*(1+ℓ)) (small : C*(1+ℓ)*(h*ν) ≤ 1/2)
    (narrow : σ ≤ U.δ/128) (width : C*(1+ℓ)*σ ≤ 1/64) (hL : L ∈ Icc U.Llo U.Lhi) :
    let f := inward w e L
    StrictMono f ∧ ∀ u ∈ Icc (U.δ/2-σ) U.δ,
      u-f u ∈ Icc (h*ν/64) (3*(h*ν)) ∧
      e (base w L u) = base w L (f u) ∧
      collarEndpoint T J φ U w ν h S e (base w L u) := by
  let f := inward w e L
  have inc := increment c L
  refine ⟨?_,?_⟩
  · intro u v huv
    have b := inc v u
    rw [abs_of_pos (sub_pos.mpr huv)] at b
    have err := (abs_le.mp (b.trans (mul_le_mul_of_nonneg_right small (sub_nonneg.mpr huv.le)))).1
    change inward w e L u < inward w e L v
    linarith only [err,huv]
  intro u hu
  have eq := c.location.endpoint _ (band_inside valid narrow hL hu)
  have fixed := rebase (w := w) eq.1
  refine ⟨?_,fixed.symm,eq⟩
  let face := U.δ/2
  have drop (t) (ht : t ∈ Icc face U.δ) := collar_drop c (in_collar w valid.1 ht hL) flo fhi small pos
  by_cases ins : face ≤ u
  · obtain ⟨lo,hi⟩ := drop u ⟨ins,hu.2⟩
    constructor <;> linarith only [lo,hi,pos]
  · have b := inc face u
    rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge ins))] at b
    have span : face-u ≤ σ := by change U.δ/2-u ≤ σ; linarith only [hu.1]
    have err := b.trans (calc
      _ ≤ C*(1+ℓ)*(h*ν)*σ := mul_le_mul_of_nonneg_left span (mul_nonneg kp pos.le)
      _ = (C*(1+ℓ)*σ)*(h*ν) := by ring
      _ ≤ 1/64*(h*ν) := mul_le_mul_of_nonneg_right width pos.le)
    have faceDrop := drop face ⟨le_rfl,by dsimp [face]; linarith only [valid.1]⟩
    obtain ⟨lo,hi⟩ := abs_le.mp err
    constructor <;> linarith only [lo,hi,faceDrop.1,faceDrop.2,pos]


/-- Successive predecessors of the prescribed target for the very same graph. -/
def node (w : Wing) (e : Plane ≃ₜ Plane) (L t : ℝ) (i : ℕ) : Plane :=
  (e.symm : Plane → Plane)^[i] (base w L t)

/-- The stopping convention of (3.33), localized to the proved strip. The
outer endpoint of the fundamental interval is excluded, also at an exact hit. -/
structure FirstHit (w : Wing) (e : Plane ≃ₜ Plane) (L lo hi cut a t : ℝ) (N : ℕ) : Prop where
  retained : ∀ i ≤ N, radius w (node w e L t i) ∈ Icc lo hi ∧ (node w e L t i).2 = L
  first : ∀ i < N, radius w (node w e L t i) < cut
  terminal : radius w (node w e L t N) ∈ Ico cut a

private theorem zero_hit {w : Wing} {e : Plane ≃ₜ Plane} {L lo hi cut a t : ℝ}
    (ht : t ∈ Icc lo hi) (arc : t ∈ Ico cut a) : FirstHit w e L lo hi cut a t 0 := by
  refine ⟨?_,by omega,?_⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨by simpa [node] using ht,rfl⟩
  · simpa [node] using arc

private theorem FirstHit.prepend {w : Wing} {e : Plane ≃ₜ Plane} {L lo hi cut a t x : ℝ} {N : ℕ}
    (p : FirstHit w e L lo hi cut a x N) (here : t ∈ Icc lo hi) (before : t < cut)
    (edge : e (base w L x) = base w L t) : FirstHit w e L lo hi cut a t (N+1) := by
  have next (i : ℕ) : node w e L t (i+1) = node w e L x i := by
    simp only [node,Function.iterate_succ_apply,← edge,e.symm_apply_apply]
  refine ⟨?_,?_,(next N) ▸ p.terminal⟩
  · rintro (_|i) hi
    · exact ⟨by simpa [node] using here,rfl⟩
    · rw [next]; exact p.retained i (by omega)
  · rintro (_|i) hi
    · simpa [node] using before
    · rw [next]; exact p.first i (by omega)

theorem FirstHit.unique {w : Wing} {e : Plane ≃ₜ Plane} {L lo hi cut a t : ℝ} {N M : ℕ}
    (p : FirstHit w e L lo hi cut a t N) (q : FirstHit w e L lo hi cut a t M) : N = M := by
  rcases lt_trichotomy N M with h | h | h
  · exact ((q.first N h).not_ge p.terminal.1).elim
  · exact h
  · exact ((p.first M h).not_ge q.terminal.1).elim

/-- Apply the existing inward trace continuation to the predicate that the
actual inverse iterates reach the half-open fundamental interval. -/
private theorem stop_on_interval {w : Wing} {e : Plane ≃ₜ Plane} {L lo hi cut m M : ℝ}
    (loCut : lo ≤ cut-M) (room : cut+M ≤ hi) (mp : 0 < m) (mpM : m ≤ M)
    (mono : StrictMono (inward w e L))
    (law : ∀ u ∈ Icc lo hi, u-inward w e L u ∈ Icc m M ∧
      e (base w L u) = base w L (inward w e L u)) :
    ∃ a ∈ Icc (cut+m) (cut+M), inward w e L a = cut ∧
      ∀ t ∈ Icc lo cut, ∃! N, FirstHit w e L lo hi cut a t N := by
  let f := inward w e L
  have cont : Continuous f := by
    change Continuous (fun u : ℝ => outward w*(e (outward w*u,L)).1)
    fun_prop
  have Mp : 0 < M := mp.trans_le mpM
  have sub : Icc cut (cut+M) ⊆ Icc lo hi := Icc_subset_Icc (by linarith) room
  have atCut := law cut (sub ⟨le_rfl,by linarith⟩)
  have outer := law (cut+M) (sub ⟨by linarith,le_rfl⟩)
  obtain ⟨a,ha,ea⟩ := intermediate_value_Icc (by linarith : cut ≤ cut+M) cont.continuousOn
    (show cut ∈ Icc (f cut) (f (cut+M)) from ⟨by linarith only [atCut.1.1,mp],by linarith only [outer.1.2]⟩)
  have atA := law a (sub ha)
  change f a = cut at ea
  have aLo : cut+m ≤ a := by
    have lower : m ≤ a-f a := atA.1.1
    rw [ea] at lower
    linarith
  have ca : cut < a := by linarith
  refine ⟨a,⟨aLo,ha.2⟩,ea,?_⟩
  let P := fun t => ∃ N, FirstHit w e L lo hi cut a t N
  have trace (t) (ht : t ∈ Icc (f cut) cut) : P t := by
    have tlo : lo ≤ t := by linarith only [atCut.1.2,loCut,ht.1]
    have inside : t ∈ Icc lo hi := ⟨tlo,by linarith only [ht.2,room,Mp]⟩
    rcases ht.2.eq_or_lt with eq | lt
    · exact ⟨0,zero_hit inside ⟨eq.ge,eq ▸ ca⟩⟩
    · obtain ⟨x,hx,hxt⟩ := intermediate_value_Icc ca.le cont.continuousOn
        (show t ∈ Icc (f cut) (f a) by rwa [ea])
      have xin := sub (Icc_subset_Icc_right ha.2 hx)
      have xlt : x < a := mono.lt_iff_lt.mp (show f x < f a by rwa [hxt,ea])
      have full := (law x xin).2
      change e (base w L x) = base w L (f x) at full
      rw [hxt] at full
      exact ⟨1,(zero_hit xin ⟨hx.1,xlt⟩).prepend inside lt full⟩
  have next (x) (hx : x ∈ Icc lo cut) (ht : f x ∈ Icc lo cut) (fromArc : P x) : P (f x) := by
    obtain ⟨N,p⟩ := fromArc
    have hcut : cut ≤ hi := by linarith
    have src := law x (Icc_subset_Icc_right hcut hx)
    exact ⟨N+1,p.prepend (Icc_subset_Icc_right hcut ht) (by linarith only [src.1.1,mp,hx.2]) src.2⟩
  -- Translate only the real interval in the reusable trace lemma.
  let g := fun u => f (lo+u)-lo
  have cg : Continuous g := cont.comp (continuous_const.add continuous_id) |>.sub continuous_const
  have shift (x : ℝ) (hx : x ∈ Icc 0 (cut-lo)) : lo+x ∈ Icc lo cut :=
    ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have all := MidpointGraph.continue_trace (Z := cut-lo) (H := 4*m) (by linarith) (by positivity)
    g cg.continuousOn (fun u hu => by
      have h := law (lo+u) (Icc_subset_Icc_right (by linarith : cut ≤ hi) (shift u hu))
      dsimp [g,f]; linarith only [h.1.1]) (fun u => P (lo+u))
    (fun u hu => trace _ ⟨by simpa [g] using (show g (cut-lo)+lo ≤ lo+u by linarith only [hu.1]),
      by linarith only [hu.2]⟩)
    (fun u hu hg p => by
      have eq : lo+g u = f (lo+u) := by dsimp [g]; ring
      rw [eq]
      exact next _ (shift u hu) (eq ▸ shift (g u) hg) p)
  intro t ht
  have p := all (t-lo) ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  rw [add_sub_cancel] at p
  obtain ⟨N,hN⟩ := p
  exact ⟨N,hN,fun _ h => h.unique hN⟩


/-- A fixed-width piece of the bridge and its physical first-entry dynamics. -/
structure PhysicalOverlap (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform) (w : Wing)
    (ν h σ L : ℝ) (S : Plane → ℝ) (e : Plane ≃ₜ Plane) : Prop where
  ordered : StrictMono (inward w e L)
  exact_step : ∀ u ∈ Icc (U.δ/2-σ) U.δ,
    u-inward w e L u ∈ Icc (h*ν/64) (3*(h*ν)) ∧
    e (base w L u) = base w L (inward w e L u) ∧ collarEndpoint T J φ U w ν h S e (base w L u)
  stop : ∃ a ∈ Icc (3*U.δ/4+h*ν/64) (3*U.δ/4+3*(h*ν)), inward w e L a = 3*U.δ/4 ∧
    (∀ u ∈ Icc (3*U.δ/4) a, (base w L u).1 ∈ collar U.δ w ∩ bridge U.δ w) ∧
    ∀ t ∈ Icc (U.δ/2-σ) (3*U.δ/4), ∃! N, FirstHit w e L (U.δ/2-σ) U.δ (3*U.δ/4) a t N

include c in
theorem physical_overlap {σ L : ℝ} (valid : U.valid) (flo : U.driftLo = 1/16) (fhi : U.driftHi = 1)
    (pos : 0 < h*ν) (kp : 0 ≤ C*(1+ℓ)) (small : C*(1+ℓ)*(h*ν) ≤ 1/2)
    (sp : 0 < σ) (narrow : σ ≤ U.δ/128) (width : C*(1+ℓ)*σ ≤ 1/64)
    (room : 3*(h*ν) ≤ U.δ/4) (hL : L ∈ Icc U.Llo U.Lhi) :
    PhysicalOverlap T J φ U w ν h σ L S e := by
  obtain ⟨mono,law⟩ := strip c valid flo fhi pos kp small narrow width hL
  obtain ⟨a,ha,edge,stop⟩ := stop_on_interval (lo := U.δ/2-σ) (hi := U.δ) (cut := 3*U.δ/4)
    (by linarith) (by linarith) (by linarith : 0 < h*ν/64) (by linarith : h*ν/64 ≤ 3*(h*ν))
    mono (fun u hu => ⟨(law u hu).1,(law u hu).2.1⟩)
  refine ⟨mono,law,a,ha,edge,?_,stop⟩
  intro u hu
  have uLo : U.δ/2 ≤ u := by linarith only [hu.1,valid.1]
  have uHi : u ≤ U.δ := by linarith only [hu.2,ha.2,room]
  refine ⟨(in_collar w valid.1 ⟨uLo,uHi⟩ hL).1,?_⟩
  cases w <;> simp only [base,outward,bridge,mem_Icc,one_mul,neg_one_mul] <;> constructor <;>
    linarith only [uLo,uHi,valid.1]

/-- Transfer a tangent trial velocity through the actual simultaneous
stages, with signed rows and weights. At the entrance the velocity is
ν(Q,g₀) and the physical trial-rate error has size ν². -/
theorem tangent_output {V : Plane → Plane} {q v : Plane} {d H B K η τ : ℝ}
    (path : StagePath T V d H B q) (time : |τ| ≤ H)
    (bp : 0 ≤ B) (kp : 0 ≤ K) (ep : 0 ≤ η) (small : |τ| *B*K ≤ 1/2)
    (rows : A06.RowBound T.1 B) (weights : ∑ j, |T.2.1 j| ≤ B) (one : ∑ j, T.2.1 j = 1)
    (trial : Fin n → Plane) (line : ∀ i, trial i = q+τ • ((∑ j, T.1 i j) • v))
    (rates : ∀ i, ‖V (trial i)-v‖ ≤ η)
    (lip : ∀ i, ‖V (path.stages τ i)-V (trial i)‖ ≤ K*‖path.stages τ i-trial i‖) :
    ‖path.out τ-(q+τ • v)‖ ≤ 2*|τ| *B*η := by
  let err := fun i => V (path.stages τ i)-v
  have row (b : Fin n → ℝ) (hb : ∑ j, |b j| ≤ B) :
      ‖stepOutput b V τ q (path.stages τ)-(q+τ • ((∑ j, b j) • v))‖ ≤ |τ| *B*‖err‖ := by
    have eq : stepOutput b V τ q (path.stages τ)-(q+τ • ((∑ j, b j) • v)) =
        τ • ∑ j, b j • err j := by
      simp only [stepOutput,err,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,add_sub_add_left_eq_sub]
    rw [eq,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (weighted_sum _ _ hb (norm_nonneg _) (norm_le_pi_norm err)) (abs_nonneg _)
  have bound : ‖err‖ ≤ K*(|τ| *B*‖err‖)+η := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have move := row (T.1 i) (rows i)
    rw [← line i,show stepOutput (T.1 i) V τ q (path.stages τ) = path.stages τ i
        from (path.rows τ time i).symm] at move
    exact (norm_sub_le_norm_sub_add_norm_sub _ (V (trial i)) _).trans
      (add_le_add ((lip i).trans (mul_le_mul_of_nonneg_left move kp)) (rates i))
  have absorbed : ‖err‖ ≤ 2*η := by
    linarith only [bound,mul_le_mul_of_nonneg_right small (norm_nonneg err)]
  have output := row T.2.1 weights
  rw [one,one_smul] at output
  exact output.trans ((mul_le_mul_of_nonneg_left absorbed (mul_nonneg (abs_nonneg _) bp)).trans_eq (by ring))

include c in
/-- Pointwise test for the sharper O(ν) incoming height in the proof after
(S2.21). It uses one physical RK output launched at Γ at the same source.
No invariant reference graph or target height of Γ enters the test. -/
theorem entry_normal_balance {σ L u : ℝ} (patch : PhysicalOverlap T J φ U w ν h σ L S e)
    (valid : U.valid) (narrow : σ ≤ U.δ/128) (hL : L ∈ Icc U.Llo U.Lhi)
    (hu : u ∈ Icc (U.δ/2-σ) U.δ) (hp : 0 < h) (vp : 0 < ν) (kp : 0 < κ) (lp : 0 ≤ ℓ)
    (stripQ : ∀ z, |Q z| ≤ A) (plateau : ∀ z ∈ normalBase U w, Q z = collarGamma J φ z) :
    let z := base w L u
    let γ := collarGamma J φ z
    ∃ out, (∀ y, branch (oriented T w) (vector J ν (ν*L)) U.stageRegion w.sign h
                     (chartInput φ ν γ z) y ↔ y = out) ∧
      κ*h*|S z-γ| ≤ |dividedHeight φ ν out-γ|+3*ℓ*h*ν ∧
      |dividedHeight φ ν out-γ| ≤ 3*h*|S z-γ|+3*ℓ*h*ν := by
  let z := base w L u
  let γ := collarGamma J φ z
  have hz : z ∈ normalBase U w := band_inside valid narrow hL hu
  have bounded : |γ| ≤ A := by
    change |collarGamma J φ z| ≤ A
    rw [← plateau z hz]
    exact stripQ z
  obtain ⟨out,physical,_,normal⟩ := c.location.chart.fixed.agreement z hz γ (by linarith)
  refine ⟨out,physical,?_⟩
  change κ*h*|S z-γ| ≤ |dividedHeight φ ν out-γ|+3*ℓ*h*ν ∧
    |dividedHeight φ ν out-γ| ≤ 3*h*|S z-γ|+3*ℓ*h*ν
  rw [← normal]
  obtain ⟨mesh,step,_⟩ := patch.exact_step u hu
  have move := c.location.slope z (e z)
  change e z = _ at step
  have travel : ‖z-e z‖ ≤ 3*(h*ν) := by
    rw [step,base_dist,abs_of_nonneg (by linarith only [mesh.1,mul_pos hp vp] : 0 ≤ u-inward w e L u)]
    exact mesh.2
  have inv : S (e z) = P z (S z) := by
    rw [c.location.step.inverse.forward]; exact c.location.invariant.2.1 z
  rw [inv] at move
  have slide := move.trans (mul_le_mul_of_nonneg_left travel lp)
  have fiber := c.location.chart.fixed.normal.2.2.2 z
  have loss := fiber.2.2.1 (S z) γ
  have inc := normal_increment_secant (fiber.1.differentiable (by decide)) fiber.2.1 hp.le kp.le γ (S z)
  rw [abs_sub_comm γ (S z)] at inc
  refine ⟨?_,?_⟩
  · linarith only [abs_sub_le (S z) (P z (S z)) γ,abs_sub_le (P z (S z)) (P z γ) γ,loss,slide]
  · have tri := abs_sub_le (P z γ-γ) (P z (S z)-S z) 0
    rw [abs_sub_comm (S z)] at slide
    simp only [sub_zero] at tri
    linarith only [tri,inc,slide]

/-- On this specific orbit the next whole point is the unique physical predecessor.
The opposite branch has the same stages' physical endpoints in reverse. -/
theorem FirstHit.physical_edge {σ L a t : ℝ} {N i : ℕ}
    (patch : PhysicalOverlap T J φ U w ν h σ L S e)
    (p : FirstHit w e L (U.δ/2-σ) U.δ (3*U.δ/4) a t N) (hi : i < N) :
    let z := node w e L t
    let pt := collarGraphPoint φ ν S
    let V := vector J ν (ν*L)
    radius w (z (i+1))-radius w (z i) ∈ Icc (h*ν/64) (3*(h*ν)) ∧
    (∀ out, branch (oriented T w) V U.stageRegion w.sign h (pt (z (i+1))) out ↔ out = pt (z i)) ∧
    (∀ pre, branch (inverseTable (oriented T w)) V U.stageRegion (-w.sign) h (pt (z i)) pre ↔
      pre = pt (z (i+1))) := by
  let z := node w e L t
  let x := radius w (z (i+1))
  obtain ⟨inside,det⟩ := p.retained (i+1) (by omega)
  have src : base w L x = z (i+1) := rebase det
  have recur : e (z (i+1)) = z i := by simp only [z,node,Function.iterate_succ_apply',e.apply_symm_apply]
  obtain ⟨mesh,_,branchEq⟩ := patch.exact_step x inside
  have target : inward w e L x = radius w (z i) := by rw [inward,src,recur]
  rw [src] at branchEq
  obtain ⟨_,go,back⟩ := branchEq
  rw [recur,det] at go back
  exact ⟨target ▸ mesh,go,back⟩

/-- A second physical chain meeting the target at its entire point follows
the same suffix. No graph condition is imposed on that chain. -/
theorem FirstHit.identify {σ L a t : ℝ} {N k : ℕ}
    (patch : PhysicalOverlap T J φ U w ν h σ L S e)
    (p : FirstHit w e L (U.δ/2-σ) U.δ (3*U.δ/4) a t N) (y : ℕ → Plane)
    (meet : y 0 = collarGraphPoint φ ν S (base w L t))
    (realized : ∀ i < k, branch (inverseTable (oriented T w)) (vector J ν (ν*L)) U.stageRegion
      (-w.sign) h (y i) (y (i+1))) :
    ∀ i ≤ min k N, y i = collarGraphPoint φ ν S (node w e L t i) := by
  intro i hi
  induction i with
  | zero => exact meet
  | succ i ih =>
    have bound := le_min_iff.mp hi
    have cell := realized i (by omega)
    rw [ih (by omega)] at cell
    exact ((p.physical_edge patch (by omega : i < N)).2.2 _).mp cell

include c in
/-- The very chart used to select S has a stationary core. On the strip
where its base cutoff vanishes its invariant divided height is zero. -/
theorem completion_core {K L u : ℝ} (cut : ChartCutoff U w χ K) (kp : 0 < κ) (hp : 0 < h)
    (inner : u < 7*U.δ/16) :
    let z := base w L u
    e z = z ∧ S z = 0 ∧ ∀ i, node w e L u i = z := by
  let z := base w L u
  have off : χ z = 0 := by
    by_contra on
    have side := (cut.support z on).1.2
    cases w <;> simp only [z,base,Wing.sign,outward,one_mul,neg_one_mul] at side <;>
      linarith only [side,inner]
  have fixed : e z = z := by
    rw [c.location.step.inverse.forward,baseOnGraph,c.location.chart.fixed.cutoff]
    simp [off]
  have inv : S (e z) = P z (S z) := by
    rw [c.location.step.inverse.forward]; exact c.location.invariant.2.1 z
  have law := (c.location.chart.normal_formula z).1 (S z) (by linarith [c.location.invariant.1 z])
  rw [fixed,law,off] at inv
  have vanish : κ*h*S z = 0 := by linarith only [inv]
  have back := congrArg e.symm fixed
  rw [e.symm_apply_apply] at back
  refine ⟨fixed,(mul_eq_zero.mp vanish).resolve_left (mul_pos kp hp).ne',?_⟩
  intro i
  exact Function.iterate_fixed back.symm i


section Polynomial
open CoupledTransport A06
open CommonTarget (source)

/-- The A05 excess in the existing stopped-chain coordinates, evaluated directly on S. -/
def polynomialExcess (w : Wing) (φ : ℝ → ℝ) (S : Plane → ℝ) (r c L z : ℝ) : ℝ :=
  (collarGraphPoint φ (r^2) S (base w L (r*z))).2/r^2 - A05.graph (outward w*r*c) 0 z

private theorem polynomial_critical {c₀ x L : ℝ} (hc : critical (A05.datum ρ c₀) U φ)
    (hx : |x| < 2*U.δ) (xn : x ≠ 0) :
    φ x = x^2 ∧ collarGamma (A05.datum ρ c₀) φ (x,L) = c₀*x-1/2 := by
  have fast (v lam t y : ℝ) : (parts (A05.datum ρ c₀) v lam (t,y)).1 = t^2-y+c₀*t*v :=
    congrArg Prod.fst (A05.datum_vector ρ c₀ v lam (t,y))
  have crit (t : ℝ) (ht : |t| < 2*U.δ) : φ t = t^2 := by
    obtain ⟨lo,hi⟩ := abs_lt.mp ht
    have zero := (hc.2.2 t ⟨by linarith,hi.le⟩).1
    rw [fast] at zero
    linarith only [zero]
  have localEq : φ =ᶠ[nhds x] (fun t => t^2) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with t ht using crit t ht
  have dφ : deriv φ x = 2*x := by rw [localEq.deriv_eq]; simp
  have dq : (parts (A05.datum ρ c₀) 0 0 (x,φ x)).2 = x := by
    simp [parts,A05.datum,extend]
  refine ⟨crit x hx,?_⟩
  unfold collarGamma
  simp only [fast,dq,dφ,mul_zero,add_zero,deriv_const,sub_zero]
  rw [show deriv (fun ε => x^2-φ x+c₀*x*ε) 0 = c₀*x by simp,
    show deriv (fun y => x^2-y) (φ x) = -1 by simp]
  field_simp
  ring

/-- At a retained A05 source both inputs to its physical stage certificate follow
from S2.17 and the common stage neighbourhood. Rfit depends only on that
neighbourhood and its critical parabola. -/
theorem polynomial_source_bounds {c₀ : ℝ} (valid : U.valid) (hc : critical (A05.datum ρ c₀) U φ) :
    ∃ Rfit > (0:ℝ), ∀ {r σ L z : ℝ},
      actualNumericalCollar T (A05.datum ρ c₀) φ U w d (r^2) h A κ C ℓ M B B₂ a1 χ Q E P D S e →
      r ∈ Ioc 0 Rfit → σ ≤ U.δ/128 → L ∈ Icc U.Llo U.Lhi →
      r*z ∈ Icc (U.δ/2-σ) U.δ → |outward w*r*c₀| ≤ 1 → (2*M/κ)*(h+r^2) ≤ 1/8 →
      let W := polynomialExcess w φ S r c₀ L
      z ∈ Icc 0 (U.δ/r) ∧ |W z| ≤ 1/8 ∧
        scale (outward w) r '' stageTube (outward w*r*c₀) z (W z) ⊆ U.stageRegion := by
  obtain ⟨Rfit,Rpos,fit⟩ := stageRoom_of_critical valid hc
  refine ⟨Rfit,Rpos,?_⟩
  intro r σ L z g hr narrow hL hu tilt small
  let u := r*z
  let x := outward w*u
  have dp := valid.1
  have up : 0 < u := by dsimp [u]; linarith only [hu.1,narrow,dp]
  have hx : |x| = u := by rw [abs_mul,sign_abs,one_mul,abs_of_pos up]
  have xn : x ≠ 0 := abs_pos.mp (hx ▸ up)
  obtain ⟨eq,ref⟩ := polynomial_critical (L := L) hc (x := x) (by rw [hx]; linarith only [hu.2,dp]) xn
  have xsq : x^2 = r^2*z^2 := by dsimp [x,u]; cases w <;> norm_num [outward] <;> ring
  have inside := band_inside (w := w) valid narrow hL hu
  have location := g.location.location _ inside
  change |S (x,L)-collarGamma (A05.datum ρ c₀) φ (x,L)| ≤ _ at location
  rw [ref] at location
  let W := polynomialExcess w φ S r c₀ L
  have excess : W z = S (x,L)-(c₀*x-1/2) := by
    change (φ x+r^2*S (x,L))/r^2 - (z^2+outward w*r*c₀*z-1/2+0) = _
    rw [eq,xsq]
    field_simp [hr.1.ne']
    dsimp [x,u]; ring
  have bound : |W z| ≤ 1/8 := by rw [excess]; exact location.trans small
  have hz : z ∈ Icc 0 (U.δ/r) := ⟨((mul_pos_iff_of_pos_left hr.1).mp up).le,
    (le_div_iff₀ hr.1).mpr (by simpa [mul_comm] using hu.2)⟩
  -- A stage tube depends only on its center at the source.
  exact ⟨hz,bound,fit w r c₀ (fun _ => W z) hr tilt (fun _ _ => bound) z hz⟩

/-- Identification with the polynomial chain's whole inward step at a retained source.
Only the source tube and its stage room enter the polynomial stage solve. -/
theorem polynomial_step {r c L σ z : ℝ}
    (patch : PhysicalOverlap T (A05.datum ρ c) φ U w (r^2) h σ L S e) (hr : 0 < r)
    (box : Box (method T w) (outward w*r*c) (outward w*r*L) (h*r) (U.δ/r))
    (hx : z ∈ Icc 0 (U.δ/r)) (retained : r*z ∈ Icc (U.δ/2-σ) U.δ)
    (bound : |polynomialExcess w φ S r c L z| ≤ 1/8)
    (room : scale (outward w) r '' stageTube (outward w*r*c) z (polynomialExcess w φ S r c L z)
      ⊆ U.stageRegion) :
    let k := outward w*r*c
    let l := outward w*r*L
    let W := polynomialExcess w φ S r c L
    let f := inward w e L
    r*graphBase (method T w) k l (h*r) W z = f (r*z) ∧
      scale (outward w) r (step (method T w) k l (h*r) (source z (graphHeight k W z))) =
        collarGraphPoint φ (r^2) S (base w L (f (r*z))) := by
  let s := outward w
  let k := s*r*c
  let l := s*r*L
  let W := polynomialExcess w φ S r c L
  let q := source z (graphHeight k W z)
  let o := step (method T w) k l (h*r) q
  let p := collarGraphPoint φ (r^2) S
  let f := inward w e L
  have val : graphHeight k W z = (p (base w L (r*z))).2/r^2 := by
    dsimp [graphHeight,W,polynomialExcess,p,k,s,A05.graph]
    ring
  have src : scale s r q = p (base w L (r*z)) := by
    apply Prod.ext
    · change s*r*z = s*(r*z); ring
    · change r^2*graphHeight k W z = _
      rw [val,mul_comm,div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')]
  have cert := (source_certificate ρ hr box hx bound).1
  change branch (method T w) _ (scale s r '' stageTube k z (straighten k q).2) (-s) h
    (scale s r q) (scale s r o) at cert
  rw [show (straighten k q).2 = W z from congrArg Prod.snd (straighten_graph k (W z) z)] at cert
  have edge := branch_mono room cert
  have direction : -s = w.sign := by cases w <;> norm_num [s,outward,Wing.sign]
  have tableau : method T w = oriented T w := by cases w <;> rfl
  rw [direction,tableau,src] at edge
  obtain ⟨_,baseEq,phys⟩ := patch.exact_step (r*z) retained
  have out : scale s r o = p (base w L (f (r*z))) := ((phys.2.1 _).mp edge).trans (congrArg p baseEq)
  have xeq := congrArg Prod.fst out
  change s*r*o.1 = s*f (r*z) at xeq
  rw [mul_assoc] at xeq
  have sn : s ≠ 0 := by cases w <;> norm_num [s,outward]
  have fst : o.1 = graphBase (method T w) k l (h*r) W z := step_graph_fst ..
  exact ⟨fst ▸ mul_left_cancel₀ sn xeq,out⟩

/-- The unpropagated global completion fails the polynomial stopped-chain tube
already at its prescribed section node. -/
theorem polynomial_core {c₀ r K L : ℝ}
    (g : actualNumericalCollar T (A05.datum ρ c₀) φ U w d (r^2) h A κ C ℓ M B B₂ a1 χ Q E P D S e)
    (cut : ChartCutoff U w χ K) (δp : 0 < U.δ) (kp : 0 < κ) (hp : 0 < h) (hr : 0 < r)
    (origin : φ 0 = 0) :
    polynomialExcess w φ S r c₀ L 0 = 1/2 ∧ ¬ TubeProfile (U.δ/r) (polynomialExcess w φ S r c₀ L) := by
  obtain ⟨_,height,_⟩ := completion_core g cut kp hp (u := 0) (L := L) (by positivity)
  have hzero : S (0,L) = 0 := by simpa [base] using height
  have zero : polynomialExcess w φ S r c₀ L 0 = 1/2 := by
    simp [polynomialExcess,collarGraphPoint,chartInput,liftHeight,A05.graph,base,origin,hzero]
  exact ⟨zero,fun prof => by
    have fail := prof.bound 0 ⟨le_rfl,(div_pos δp hr).le⟩
    rw [zero] at fail
    norm_num at fail⟩

end Polynomial
end OverlapOrbit
open OverlapOrbit

/-- The strip width precedes the fold, wing, tableau, radius, step, and
detuning quantifiers. The selected graph is taken only once per parameter tuple. -/
theorem uniform_actual_overlap {ρ Ω : Radii} {G : Set (Data ρ)} (hΩ : ∀ i, 0 < Ω i ∧ Ω i < ρ i)
    (hn : normalized G) (F : Family) (CW A₀ ℓ₀ : ℝ) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ), ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∃ ℓ > max 1 ℓ₀, ∃ M > (0:ℝ),
      ∃ B > (0:ℝ), ∃ B₂ > (0:ℝ), ∃ A : ℝ, ∃ ap : max 1 A₀ < A, ∃ U : Uniform,
      ∃ φ : Data ρ → ℝ → ℝ, ∃ d > (0:ℝ), ∃ χ : Wing → Plane → ℝ, ∃ K > (0:ℝ), ∃ σ > (0:ℝ),
      σ ≤ U.δ/128 ∧ U.valid ∧ U.stageRegion = ball 0 d ∧ U.driftLo = 1/16 ∧ U.driftHi = 1 ∧
      (∀ J ∈ G, critical J U (φ J)) ∧ (∀ w, ChartCutoff U w (χ w) K) ∧
      (∀ J ∈ G, ∀ r ∈ Ioc 0 R, ∀ L, |L-center J| ≤ CW*r → L ∈ Icc U.Llo U.Lhi) ∧
      (∀ r ∈ Ioc 0 R, ∀ L ∈ Icc U.Llo U.Lhi, ∀ p ∈ U.stageRegion, coords p (r^2) (r^2*L) ∈ disc Ω) ∧
      ∀ J ∈ G, ∀ w, ∃ Q : Plane → ℝ, (∀ z, cutoffCriticalRate J (φ J) w κ (χ w) z (Q z) = 0) ∧
        graphSlope ℓ Q ∧ (∀ z, |Q z| ≤ A) ∧ (∀ z ∈ normalBase U w, Q z = collarGamma J (φ J) z) ∧
        ∀ (θ : F.Param) r, r ∈ Ioc 0 R → ∀ h ∈ Ioc 0 H, ∃ E P D S e,
          actualNumericalCollar (F.atParam θ) J (φ J) U w d (r^2) h A κ C ℓ M B B₂
            ((le_max_left 1 A₀).trans ap.le) (χ w) Q E P D S e ∧
          ∀ L ∈ Icc U.Llo U.Lhi, PhysicalOverlap (F.atParam θ) J (φ J) U w (r^2) h σ L S e := by
  obtain ⟨R,rp,H,hp,κ,κp,C,Cp,ℓ,lp,M,Mp,B,Bp,B₂,B₂p,A,ap,U,φ,d,dp,χ,K,Kp,
    valid,reg,flo,fhi,crit,cut,win,dom,family⟩ := uniform_actual_numerical_collar hΩ hn F CW A₀ ℓ₀
  let k := C*(1+ℓ)
  have lpos := zero_lt_one.trans_le ((le_max_left 1 ℓ₀).trans lp.le)
  have kp : 0 < k := by dsimp [k]; positivity
  let σ := min (U.δ/128) ((1/64)/k)
  have δp := valid.1
  have sp : 0 < σ := lt_min (by positivity) (by positivity)
  have sw : k*σ ≤ 1/64 := by
    rw [mul_comm]; exact (le_div_iff₀ kp).mp (min_le_right ..)
  let H' := min H (min (U.δ/12) ((1/2)/k))
  have H'p : 0 < H' := lt_min hp (lt_min (by positivity) (by positivity))
  have rCap {r : ℝ} (hr : r ∈ Ioc 0 (min R 1)) : r ∈ Ioc 0 R := ⟨hr.1,hr.2.trans (min_le_left ..)⟩
  refine ⟨min R 1,lt_min rp zero_lt_one,H',H'p,κ,κp,C,Cp,ℓ,lp,M,Mp,B,Bp,B₂,B₂p,A,ap,U,
    φ,d,dp,χ,K,Kp,σ,sp,min_le_left ..,valid,reg,flo,fhi,crit,cut,
    fun J hJ r hr => win J hJ r (rCap hr),fun r hr => dom r (rCap hr),?_⟩
  intro J hJ w
  obtain ⟨Q,root,slope,bound,plateau,selected⟩ := family J hJ w
  refine ⟨Q,root,slope,bound,plateau,?_⟩
  intro θ r hr h hh
  obtain ⟨E,P,D,S,e,c⟩ := selected θ r (rCap hr) h ⟨hh.1,hh.2.trans (min_le_left ..)⟩
  have r1 := hr.2.trans (min_le_right .. : min R 1 ≤ 1)
  have ν1 : r^2 ≤ 1 := pow_le_one₀ hr.1.le r1
  have dt := mul_le_of_le_one_right hh.1.le ν1
  have cap := hh.2.trans (min_le_right .. : H' ≤ min (U.δ/12) ((1/2)/k))
  have small := (le_div_iff₀ kp).mp (dt.trans (cap.trans (min_le_right ..)))
  have room : h*r^2 ≤ U.δ/12 := dt.trans (cap.trans (min_le_left ..))
  exact ⟨E,P,D,S,e,c,fun _ hL => physical_overlap c valid flo fhi (mul_pos hh.1 (sq_pos_of_pos hr.1))
    kp.le (by change k*(h*r^2) ≤ 1/2; rwa [mul_comm]) sp (min_le_left ..) sw (by linarith only [room]) hL⟩

end
end RKPilot.SmallStep.CompactFold
