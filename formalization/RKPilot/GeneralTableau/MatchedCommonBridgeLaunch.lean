module
public import RKPilot.GeneralTableau.MatchedCommonBridgePhysicalStep
import all RKPilot.GeneralTableau.OverlapOrbit
import all RKPilot.GeneralTableau.ActualInnerTube
import all RKPilot.GeneralTableau.MatchedCommonCompletionField
import all RKPilot.GeneralTableau.MatchedCollarFirstResponseTransport

/-! Pass the literal R18 numerical graph from the original
outer first-entry strip to the original fundamental bridge arc.
The discrete predecessor is the accepted actual inverse.
The physical inner propagation starts from the full reached
point, not from a newly selected collar. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonCompletion
open Set Filter Metric Physical MatchedCollar ReferenceJets AdmissionJets EnhancedFlow
open OverlapOrbit ActualInnerTube InnerProjection CoupledTransport.SelectedWing
open scoped Topology ContDiff BigOperators NNReal
noncomputable section

theorem canonical_bridge_reference_center {ν δ A B W : ℝ} {Sf : Plane→ℝ} {z : Plane}
    (ν0 : 0≤ν) (δp : 0<δ) (A0 : 0≤A) (_B0 : 0≤B)
    (hx : δ/2≤|z.1|) (hl : |z.2|≤W) (value : |Sf z|≤A)
    (slope : |axisPartial (1,0) Sf z|≤B)
    (tang : z.1-ν*z.2+2*z.1*Sf z+ν*Sf z*axisPartial (1,0) Sf z=0) :
    |Sf z+1/2|≤((W+A*B)/δ)*ν := by
  have eq : 2*z.1*(Sf z+1/2)=ν*(z.2-Sf z*axisPartial (1,0) Sf z) := by linear_combination tang
  have b := congrArg abs eq
  rw [abs_mul (2*z.1),abs_mul (2:ℝ),abs_mul ν,abs_of_nonneg zero_le_two,abs_of_nonneg ν0] at b
  have l : |z.2-Sf z*axisPartial (1,0) Sf z|≤W+A*B := by
    have e := abs_sub z.2 (Sf z*axisPartial (1,0) Sf z)
    rw [abs_mul (Sf z)] at e
    exact e.trans (add_le_add hl (mul_le_mul value slope (abs_nonneg _) A0))
  have v := mul_le_mul_of_nonneg_left l ν0
  have w := mul_le_mul_of_nonneg_right hx (abs_nonneg (Sf z+1/2))
  exact ((le_div_iff₀ δp).mpr (show |Sf z+1/2| *δ≤ν*(W+A*B) by nlinarith only [b,v,w])).trans_eq (by ring)

/-- The actual radial base and its actual inverse on a detuning
slice. No orientation or source phase is reset. -/
def completedInwardRadius (P : State→State) (S : Plane→ℝ) (w : Wing) (L u : ℝ) : ℝ :=
  OverlapOrbit.radius w (numericalGraphBase P S (base w L u))

def completedOutwardRadius (σ : Plane→Plane) (w : Wing) (L u : ℝ) : ℝ :=
  OverlapOrbit.radius w (σ (base w L u))

theorem actual_radial_inverse {P : State→State} {S : Plane→ℝ} {σ : Plane→Plane}
    {w : Wing} {L : ℝ}
    (left : Function.LeftInverse σ (numericalGraphBase P S))
    (right : Function.RightInverse σ (numericalGraphBase P S))
    (frozen : ∀ z,(numericalGraphBase P S z).2=z.2) :
    Function.LeftInverse (completedOutwardRadius σ w L) (completedInwardRadius P S w L) ∧
      Function.RightInverse (completedOutwardRadius σ w L) (completedInwardRadius P S w L) := by
  have invFrozen (z : Plane) : (σ z).2=z.2 := by rw [←frozen (σ z),right z]
  constructor
  · intro t
    unfold completedOutwardRadius completedInwardRadius
    rw [OverlapOrbit.rebase (show (numericalGraphBase P S (base w L t)).2=L from frozen _),left,radius_base]
  · intro t
    unfold completedInwardRadius completedOutwardRadius
    rw [OverlapOrbit.rebase (show (σ (base w L t)).2=L from invFrozen _),right,radius_base]

theorem actual_radial_base_strict_mono {P : State→State} {S : Plane→ℝ} {w : Wing} {L A k ℓ : ℝ}
    (k0 : 0≤k) (l1 : 1≤ℓ) (small : k*ℓ≤1/2)
    (cap : ∀ z, |S z|≤A+1) (sl : ∀ z u, |S z-S u|≤ℓ*‖z-u‖)
    (jets : ∀ p : State, |p.2|<A+2 → FiniteJetBound 1 k (fun q=>(P q).1-q.1) p) :
    StrictMono (completedInwardRadius P S w L) := by
  intro u v uv
  let F := completedInwardRadius P S w L
  let z := base w L u
  let s := base w L v
  let du := (numericalGraphBase P S z)-z
  let dv := (numericalGraphBase P S s)-s
  have j := ambient_base_increment_lipschitz jets (s,S s) (z,S z) (cap s) (cap z)
  have d : ‖dv-du‖≤(1/2)*|v-u| := by
    have a := numerical_graph_lift_lip l1 sl s z
    rw [OverlapOrbit.base_dist] at a
    exact j.trans ((mul_le_mul_of_nonneg_left a k0).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right small (abs_nonneg (v-u))]))
  have b := (norm_fst_le (dv-du)).trans d
  have e : F v-v-(F u-u)=outward w*(dv-du).1 := by
    unfold F completedInwardRadius du dv OverlapOrbit.radius z s base
    cases w <;> dsimp [outward] <;> ring
  have sg : |outward w|=1 := by cases w <;> norm_num [outward]
  have k : |F v-v-(F u-u)|≤(1/2)*|v-u| := by
    rw [e,abs_mul,sg,one_mul]; exact b
  rw [abs_of_pos (sub_pos.mpr uv)] at k
  linarith only [(abs_le.mp k).1,uv]

/-- Stop the actual outward predecessor at its first exit from
the closed collar. The last retained predecessor is in the
original first-entry strip, not in a relocated launch band. -/
theorem radial_first_entry_chain {F g : ℝ→ℝ} {δ m t : ℝ}
    (δp : 0<δ) (mp : 0<m) (target : t∈Icc (δ/2) (2*δ))
    (_left : Function.LeftInverse g F) (right : Function.RightInverse g F)
    (mono : StrictMono F)
    (drift : ∀ u∈Icc (δ/2) (2*δ), u-F u∈Icc (m/8) (3*m)) :
    ∃ N : ℕ, let u := fun i=>g^[i] t
      (∀ i≤N, u i∈Icc (δ/2) (2*δ)) ∧
      2*δ-u N≤3*m ∧ 2*δ<u (N+1) ∧
      ∀ i, F (u (i+1))=u i := by
  let u := fun i=>g^[i] t
  have next (i : ℕ) : u (i+1)=g (u i) := Function.iterate_succ_apply' ..
  have back (i : ℕ) : F (u (i+1))=u i := by rw [next,right]
  have out (x : ℝ) (hx : x∈Icc (δ/2) (2*δ)) : x<g x := by
    have d := (drift x hx).1
    apply (mono.lt_iff_lt).mp
    rw [right x]
    linarith only [d,mp]
  let ok := fun i=>2*δ<u (i+1)
  have bounds (i : ℕ) (h : ∀ j < i, ¬ok j) :
      u i∈Icc (δ/2) (2*δ) ∧ t+i*(m/8)≤u i := by
    induction i with
    | zero => exact ⟨target,by simp [u]⟩
    | succ i ih =>
      obtain ⟨b,far⟩ := ih (fun j hj=>h j (by omega))
      have bigger := out _ b
      have pos : u i<u (i+1) := next i ▸ bigger
      have upper : u (i+1)≤2*δ := le_of_not_gt (h i (by omega))
      have mem : u (i+1)∈Icc (δ/2) (2*δ) := ⟨b.1.trans pos.le,upper⟩
      have step := (drift _ mem).1
      rw [back] at step
      exact ⟨mem,by push_cast; linarith only [far,step]⟩
  have hit : ∃ i, ok i := by
    by_contra! all
    obtain ⟨i,hi⟩ := exists_nat_gt ((2*δ-t)/(m/8))
    have b := bounds i (fun j _=>all j)
    have a := (div_lt_iff₀ (show 0<m/8 by positivity)).mp hi
    linarith only [a,b.1.2,b.2]
  classical
  let N := Nat.find hit
  have inside (i : ℕ) (hi : i≤N) := (bounds i (fun j hj=>Nat.find_min hit (hj.trans_le hi))).1
  have exit : 2*δ<u (N+1) := Nat.find_spec hit
  have v : F (2*δ)<u N := (mono exit).trans_eq (back N)
  have last := (drift (2*δ) ⟨by linarith,le_rfl⟩).2
  exact ⟨N,inside,by linarith only [v,last],exit,back⟩

/-- The original fixed fundamental arc can be reached exactly
from a true outer first-entry point by the very same physical
inward orbit. The phase is the actual inverse-radius value. -/
theorem actual_entry_to_fundamental_arc {ρ : Radii} {n : ℕ} {T : Table n} {U : Uniform}
    {φ : ℝ→ℝ} {P : State→State} {S : Plane→ℝ} {σ : Plane→Plane} {w : Wing}
    {d r h L k ℓ A : ℝ}
    (valid : U.valid) (rp : 0<r) (hp : 0<h) (hi : U.driftHi=3)
    (k0 : 0≤k) (l1 : 1≤ℓ) (small : k*ℓ≤1/2)
    (room : 3*(h*r^2)≤U.δ/8)
    (cap : ∀ z, |S z|≤A+1) (sl : ∀ z u, |S z-S u|≤ℓ*‖z-u‖)
    (jets : ∀ p : State, |p.2|<A+2 → FiniteJetBound 1 k (fun q=>(P q).1-q.1) p)
    (left : Function.LeftInverse σ (numericalGraphBase P S))
    (right : Function.RightInverse σ (numericalGraphBase P S))
    (frozen : ∀ z,(numericalGraphBase P S z).2=z.2)
    (step : ∀ u∈Icc (U.δ/2) (2*U.δ),
      let p := collarGraphPoint φ (r^2) S (base w L u)
      let v := completedInwardRadius P S w L u
      u-v∈Icc (h*r^2/8) (3*(h*r^2)) ∧
      advance T (canonicalDatum ρ) d (r^2) h L w p=collarGraphPoint φ (r^2) S (base w L v) ∧
      ∀ y, branch (oriented T w) (vector (canonicalDatum ρ) (r^2) (r^2*L)) U.stageRegion w.sign h p y↔
        y=advance T (canonicalDatum ρ) d (r^2) h L w p) :
    ∃ a∈Icc (3*U.δ/4+h*r^2/8) (3*U.δ/4+3*(h*r^2)),
      completedInwardRadius P S w L a=3*U.δ/4 ∧
      let p := fun u=>collarGraphPoint φ (r^2) S (base w L u)
      advance T (canonicalDatum ρ) d (r^2) h L w (p a)=p (3*U.δ/4) ∧
      ∀ t∈Icc (3*U.δ/4) a, ∃ N : ℕ,
        let u := fun i=>(completedOutwardRadius σ w L)^[i] t
        (base w L (u N)).1∈collarFirstEntry U w r h ∧
        2*U.δ<u (N+1) ∧
        (∀ i≤N, u i∈Icc (U.δ/2) (2*U.δ)) ∧
        orbit T (canonicalDatum ρ) d r h L w (p (u N)) N=p t ∧
        ∀ i<N, ∀ y,
          branch (oriented T w) (vector (canonicalDatum ρ) (r^2) (r^2*L)) U.stageRegion w.sign h (p (u (i+1))) y ↔
            y=p (u i) := by
  let F := completedInwardRadius P S w L
  let g := completedOutwardRadius σ w L
  let c := 3*U.δ/4
  let p := fun u=>collarGraphPoint φ (r^2) S (base w L u)
  have δp := valid.1
  have vm : 0<h*r^2 := by positivity
  obtain ⟨li,ri⟩ := actual_radial_inverse (w:=w) (L:=L) left right frozen
  have mono : StrictMono F := actual_radial_base_strict_mono (w:=w) (L:=L) k0 l1 small cap sl jets
  have cin : c∈Icc (U.δ/2) (2*U.δ) := ⟨by dsimp [c]; linarith,by dsimp [c]; linarith⟩
  let a := g c
  have ea : F a=c := ri c
  change Function.LeftInverse g F at li
  change Function.RightInverse g F at ri
  have lc : c<a := by
    apply (mono.lt_iff_lt).mp
    rw [ea]
    linarith only [(step c cin).1.1,vm]
  have capC : c+3*(h*r^2)∈Icc (U.δ/2) (2*U.δ) := by
    dsimp [c]; exact ⟨by linarith only [δp,vm],by linarith only [δp,room]⟩
  have acap : a≤c+3*(h*r^2) := by
    apply (mono.le_iff_le).mp
    rw [ea]
    linarith only [(step _ capC).1.2]
  have ain : a∈Icc (U.δ/2) (2*U.δ) := ⟨cin.1.trans lc.le,acap.trans capC.2⟩
  have arange : a∈Icc (c+h*r^2/8) (c+3*(h*r^2)) :=
    ⟨by have v := (step a ain).1.1; change h*r^2/8≤a-F a at v; rw [ea] at v; linarith,acap⟩
  refine ⟨a,arange,ea,?_ ,?_⟩
  · have e := (step a ain).2.1
    change advance T (canonicalDatum ρ) d (r^2) h L w (p a)=p (F a) at e
    rw [ea] at e
    exact e
  intro t ht
  have tin : t∈Icc (U.δ/2) (2*U.δ) := ⟨cin.1.trans ht.1,ht.2.trans ain.2⟩
  obtain ⟨N,inside,bd,exit,back⟩ := radial_first_entry_chain δp vm tin li ri mono (fun u hu=>(step u hu).1)
  let u := fun i=>g^[i] t
  change ∀ i,F (u (i+1))=u i at back
  have first : (base w L (u N)).1∈collarFirstEntry U w r h := by
    have b := inside N le_rfl
    change (base w L (u N)).1∈collar U.δ w ∧ collarOuterDist U.δ w (base w L (u N)).1≤2*U.driftHi*h*r^2
    have eq : collarOuterDist U.δ w (base w L (u N)).1=2*U.δ-u N := by
      cases w <;> simp [collarOuterDist,outerCollarEnd,base,Wing.sign,outward] ; ring
    rw [hi,eq]
    refine ⟨?_,by nlinarith only [bd,vm]⟩
    cases w <;> simp only [base,outward,collar,mem_Icc,one_mul,neg_one_mul] <;> constructor <;> linarith only [b.1,b.2]
  have edge (i : ℕ) (ii : i<N) : advance T (canonicalDatum ρ) d (r^2) h L w (p (u (i+1)))=p (u i) := by
    have a := (step (u (i+1)) (inside _ (by omega))).2.1
    change _=p (F (u (i+1))) at a
    rw [back i] at a
    exact a
  have chain (i : ℕ) (ii : i≤N) : orbit T (canonicalDatum ρ) d r h L w (p (u i)) i=p t := by
    induction i with
    | zero => rfl
    | succ i ih =>
      unfold orbit
      rw [Function.iterate_succ_apply,edge i (by omega)]
      exact ih (by omega)
  refine ⟨N,first,exit,inside,chain N le_rfl,?_⟩
  intro i ii y
  exact ((step (u (i+1)) (inside _ (by omega))).2.2 y).trans (by rw [edge i ii])

/-- The accepted tube barrier and first-crossing argument, with
the same fixed geometry but a direct time-radius product margin
rather than an unrecorded restriction δ≤1. -/
theorem retain_on_fixed_bridge {ρ : Radii} {n : ℕ} {T : Table n} {J : Data ρ} {φ : ℝ→ℝ} {U : Uniform} {w : Wing} {p : Plane}
    {d r h L B F : ℝ} (rp : 0 < r) (hp : 0 < h) (Fp : 0 ≤ F) (cap : 4*F ≤ B)
    (small : (B+8*F)*r ≤ 1/64) (timeRoom : h*U.δ≤1)
    (start : OverlapOrbit.radius w p ∈ Ioc 0 U.δ) (entry : |excess J φ (r^2) L p| ≤ B*r)
    (cell : ∀ y, radius w y ∈ Ioc 0 U.δ → |excess J φ (r^2) L y| ≤ 1/64 →
      InwardCell T J φ U w (r^2) h L F y (advance T J d (r^2) h L w y)) :
    ∃ N, Retained T J φ U w d r h L (B+8*F) p N := by
  let y := orbit T J d r h L w p
  let u := fun i => OverlapOrbit.radius w (y i)
  let W := fun i => excess J φ (r^2) L (y i)
  let v := h*r^2
  have vp : 0 < v := mul_pos hp (sq_pos_of_pos rp)
  have total (i) : y (i+1) = advance T J d (r^2) h L w (y i) := Function.iterate_succ_apply' ..
  let ok := fun i => u (i+1) ≤ 0
  have inductionBound (i : ℕ) (before : ∀ k < i, ¬ok k) :
      u i ∈ Ioc 0 U.δ ∧ |W i| ≤ barrier B F r (u i) ∧ u i ≤ u 0-i*v/8 := by
    induction i with
    | zero =>
      refine ⟨start,entry.trans ?_,by simp⟩
      dsimp only [barrier]; linarith only [mul_nonneg Fp (le_max_right (r-u 0) 0)]
    | succ i ih =>
      obtain ⟨inside,b,far⟩ := ih (fun k hk => before k (Nat.lt_succ_of_lt hk))
      have a := cell (y i) inside (b.trans ((barrier_bound Fp rp.le inside.1.le).trans small))
      have drift := a.drift
      rw [← total] at drift
      change u i-u (i+1) ∈ Icc (v/8) (3*v) at drift
      have atNext : u (i+1) ∈ Ioc 0 U.δ :=
        ⟨lt_of_not_ge (before i (Nat.lt_succ_self _)),by linarith only [drift.1,inside.2,vp]⟩
      have gain : 0 ≤ 1-h*u i/4 := by
        nlinarith only [(mul_le_mul_of_nonneg_left inside.2 hp.le).trans timeRoom]
      have step := a.damped (total i ▸ atNext.1)
      rw [← total] at step
      refine ⟨atNext,barrier_step Fp rp hp cap gain inside.1.le drift.1 b step,?_⟩
      push_cast; linarith only [drift.1,far]
  have hit : ∃ i, ok i := by
    by_contra! all
    obtain ⟨i,hi⟩ := exists_nat_gt (8*(u 0)/v)
    have cond := inductionBound i (fun k _ => all k)
    have d := (div_lt_iff₀ vp).mp hi
    linarith only [cond.1.1,cond.2.2,d]
  classical
  let N := Nat.find hit
  have before (i) (hi : i < N) : ¬ok i := Nat.find_min hit hi
  have bounds (i) (hi : i ≤ N) := inductionBound i (fun k hk => before k (hk.trans_le hi))
  have stop : u (N+1) ≤ 0 := Nat.find_spec hit
  have realCell (i) (hi : i ≤ N) := cell (y i) (bounds i hi).1
    ((bounds i hi).2.1.trans ((barrier_bound Fp rp.le (bounds i hi).1.1.le).trans small))
  have finalDrift := (realCell N le_rfl).drift
  rw [← total] at finalDrift
  change u N-u (N+1) ∈ Icc (v/8) (3*v) at finalDrift
  have near : u N ≤ 3*v := by linarith only [finalDrift.2,stop]
  have cross : -(3*v) < u (N+1) := by linarith only [finalDrift.2,(bounds N le_rfl).1.1]
  have height (i) (hi : i ≤ N) := (bounds i hi).2.1.trans (barrier_bound Fp rp.le (bounds i hi).1.1.le)
  refine ⟨N,⟨⟨div_pos (bounds N le_rfl).1.1 rp,(div_le_iff₀ rp).mpr (near.trans_eq (by dsimp [v]; ring))⟩,
    ⟨(lt_div_iff₀ rp).mpr ((show -(3*(h*r))*r = -(3*v) by dsimp [v]; ring).trans_lt cross),
      div_nonpos_of_nonpos_of_nonneg stop rp.le⟩,fun i hi => div_pos (bounds i hi).1.1 rp,
      fun i hi => le_min ((height i hi).trans small) (height i hi),?_⟩⟩
  intro i hi
  have a := realCell i hi
  refine ⟨fun dest => (a.physical dest).trans (by rw [← total]),?_⟩
  have drift := a.drift
  rw [← total] at drift
  change u i-u (i+1) ∈ Icc (v/8) (3*v) at drift
  change u i/r-u (i+1)/r ∈ Icc _ _
  rw [← sub_div]
  exact ⟨(le_div_iff₀ rp).mpr ((show h*r/8*r = v/8 by dsimp [v]; ring).trans_le drift.1),
    (div_le_iff₀ rp).mpr (drift.2.trans_eq (by dsimp [v]; ring))⟩

/-- A necessary full-point compatibility for any pre-existing
admitted map selection on this geometry. At the prescribed
launch phase, equality of its collar height with S, not just
closeness, is required to reuse its glued bridge for S. -/
theorem bridge_overlap_compatibility_necessary {U : Uniform} {φ : ℝ→ℝ}
    {S : Plane→ℝ} {m : Selection} {r : ℝ} {w : Wing} {θL : ℝ}
    (valid : U.valid) (hl : θL∈Icc U.Llo U.Lhi)
    (overlap : ∀ x∈collar U.δ w∩bridge U.δ w, ∀ L∈Icc U.Llo U.Lhi,m.m w x L=m.u w x L)
    (outer : ∀ x∈collar U.δ w,m.m w x θL=φ x+r^2*S (x,θL)) :
    let x := (base w θL (3*U.δ/4)).1
    m.u w x θL=φ x+r^2*S (x,θL) := by
  let x := (base w θL (3*U.δ/4)).1
  have hx : x∈collar U.δ w∩bridge U.δ w := by
    have dp := valid.1
    cases w <;> simp [x,base,outward,collar,bridge] <;> constructor <;> constructor <;> linarith
  change m.u w x θL=φ x+r^2*S (x,θL)
  rw [←overlap x hx θL hl,outer x hx.1]

end
end RKPilot.SmallStep.CompactFold.CommonCompletion
