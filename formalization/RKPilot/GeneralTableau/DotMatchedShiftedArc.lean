module
public import RKPilot.GeneralTableau.DotMatchedShiftedEntrance
public import RKPilot.GeneralTableau.AdmissionBridgeSeed
import all RKPilot.GeneralTableau.ActualZeroSection
import all RKPilot.GeneralTableau.OverlapOrbit

/-! The launch and phase arguments of ActualZeroSection localized to the
reached strip. No equality with a fixed point of the old completion is used.
The extra r of room for the finite difference is taken in the original
physical box at every retained positive source. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.CommonGeometry
open Set Metric Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open AdmissionJets BridgeDetuning
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {ρ : Radii} {T : Table n} {J : Data ρ} {φ : ℝ → ℝ} {U : Uniform} {w : Wing}
  {d r h L : ℝ} {S : Plane → ℝ} {e : Plane ≃ₜ Plane}

def ReachedCells (T : Table n) (J : Data ρ) (φ : ℝ → ℝ) (U : Uniform) (w : Wing)
    (d r h L K C : ℝ) : Prop :=
  ∀ q : Plane, q.1 ∈ Ioc 0 (7*U.δ/8) → |q.2-collarGamma J φ (base w L q.1)| ≤ K*r →
    CellJet (InnerProjection.image T J φ w d (r^2) h L) q r h C

private theorem shifted_launch_tangent {ℓ B G : ℝ} (rp : 0 < r) (Gp : 0 ≤ G) (seed : ℓ ≤ B)
    (collar : boundedJointJet 7 ℓ S) (u : ℝ) :
    tangent (arcCoordinates T J φ w d r h L S 0) u (allowance B G r u) := by
  have dx := ((hasDerivAt_id u).const_mul (outward w)).prodMk (hasDerivAt_const u L)
  let dir : Plane := (outward w,0)
  have bd : HasDerivAt (base w L) dir u := by
    change HasDerivAt (fun t : ℝ => (outward w*t,L)) (outward w,0) u
    simpa using dx
  have dn := (collar.1.differentiable (by decide) (base w L u)).hasFDerivAt.comp_hasDerivAt u bd
  have mag : ‖dir‖ = 1 := by cases w <;> norm_num [dir,outward,Prod.norm_def]
  have b₁ := collar.2 (base w L u) 1 (by decide)
  rw [norm_iteratedFDeriv_one] at b₁
  have b := (fderiv ℝ S (base w L u)).le_of_opNorm_le b₁ dir
  rw [mag,mul_one] at b
  rw [launch_coordinates rp]
  refine ⟨1,zero_lt_one,_,b.trans (seed.trans (le_add_of_nonneg_right (mul_nonneg Gp (le_max_right ..)))),?_⟩
  simpa using (hasDerivAt_id u).prodMk dn

private theorem shifted_phase_tangents {ℓ B G C K u : ℝ} {N : ℕ} (rp : 0 < r) (hp : 0 < h)
    (Cp : 0 ≤ C) (Bp : 1 ≤ B) (cap : 8*C+4 ≤ B) (growth : 16*(2*C+1) ≤ G)
    (small : C*r*(1+B+G)^2 ≤ 1) (mesh : h*r ≤ 1/2)
    (seed : ℓ ≤ B) (start : u ≤ 7*U.δ/8) (c : boundedJointJet 7 ℓ S)
    (cells : ReachedCells T J φ U w d r h L K C)
    (kept : Retained T J φ U w d r h L K (collarGraphPoint φ (r^2) S (base w L u)) N) :
    let g := arcCoordinates T J φ w d r h L S
    let x := fun i t => (g i t).1
    (∀ i ≤ N+1, tangent (g i) u (allowance B G r (x i u))) ∧
    ∀ i ≤ N, let D := deriv (x (i+1)) u/deriv (x i) u
      |D-1| ≤ C*(1+B+G)*h*r^2 ∧ D ∈ Icc (1/2:ℝ) (3/2) := by
  let g := arcCoordinates T J φ w d r h L S
  let x := fun i t => (g i t).1
  let f := InnerProjection.image T J φ w d (r^2) h L
  have rec' (i) : g (i+1) = f ∘ g i := next_coordinates rp i
  have pos (i) (hi : i ≤ N) : 0 < x i u := (div_pos_iff_of_pos_right rp).mp (kept.positive i hi)
  have drift (i) (hi : i ≤ N) : h*r^2/8 ≤ x i u-x (i+1) u := by
    have b := (kept.edge i hi).2.1
    change h*r/8 ≤ x i u/r-x (i+1) u/r at b
    rw [← sub_div] at b
    nlinarith only [(le_div_iff₀ rp).mp b]
  have upper (i) (hi : i ≤ N+1) : x i u ≤ 7*U.δ/8 := by
    induction i with
    | zero => simpa [x,g,launch_coordinates rp] using start
    | succ i ih => linarith only [ih (by omega),drift i (by omega),mul_pos hp (sq_pos_of_pos rp)]
  have cell (i) (hi : i ≤ N) : CellJet f (g i u) r h C := by
    apply cells _ ⟨pos i hi,upper i (by omega)⟩
    let p := arcPoint T J φ w d r h L S i u
    have xpos : (base w L (OverlapOrbit.radius w p)).1 = p.1 := by
      cases w <;> simp [base,OverlapOrbit.radius,outward]
    have hgt := (kept.height i hi).trans (min_le_right ..)
    change |dividedHeight φ (r^2) p-collarGamma J φ (p.1,L)| ≤ K*r at hgt
    change |dividedHeight φ (r^2) p-collarGamma J φ (base w L (OverlapOrbit.radius w p))| ≤ _
    rw [show base w L (OverlapOrbit.radius w p) = (p.1,L) from Prod.ext xpos rfl]
    exact hgt
  have step (i) (hi : i ≤ N) (prev : tangent (g i) u (allowance B G r (x i u))) :
      tangent (g (i+1)) u (allowance B G r (x (i+1) u)) ∧
      let D := deriv (x (i+1)) u/deriv (x i) u
      |D-1| ≤ C*(1+B+G)*h*r^2 ∧ D ∈ Icc (1/2:ℝ) (3/2) := by
    obtain ⟨l,lp,k,b,der⟩ := prev
    let j := fderiv ℝ f (g i u) ((1,k):Plane)
    have atNext : f (g i u) = g (i+1) u := by rw [rec']; rfl
    obtain ⟨err,range,tilt⟩ := InnerProjection.transport rp hp (pos i hi) Cp Bp cap growth small mesh (cell i hi)
      (atNext ▸ drift i hi) b
    have jp : 0 < j.1 := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) range.1
    have next := (cell i hi).regular.hasFDerivAt.comp_hasDerivAt u der
    rw [map_smul,← rec'] at next
    have row : HasDerivAt (g (i+1)) (l • j) u := next
    have D0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u der
    have D1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u row
    change HasDerivAt (x i) (l*1) u at D0
    change HasDerivAt (x (i+1)) (l*j.1) u at D1
    refine ⟨⟨l*j.1,mul_pos lp jp,j.2/j.1,by change _ ≤ allowance B G r (g (i+1) u).1; rw [← atNext]; exact tilt,?_⟩,?_⟩
    · convert row using 1
      ext <;> simp
      field_simp
    · dsimp only
      rw [D1.deriv,D0.deriv,mul_one,mul_div_cancel_left₀ _ lp.ne']
      exact ⟨err,range⟩
  have tang (i) (hi : i ≤ N+1) : tangent (g i) u (allowance B G r (x i u)) := by
    induction i with
    | zero =>
      have init : x 0 u = u := by simp [x,g,launch_coordinates rp]
      rw [init]
      exact shifted_launch_tangent rp (by linarith only [growth,Cp]) seed c u
    | succ i ih => exact (step i (by omega) (ih (by omega))).1
  exact ⟨tang,fun i hi => (step i hi (tang i (by omega))).2⟩

theorem shifted_section_of_interval {ℓ σ K C B G : ℝ}
    (rp : 0 < r) (hp : 0 < h) (δp : 0 < U.δ) (sp : 0 < σ) (Cp : 0 ≤ C)
    (Bp : 1 ≤ B) (cap : 8*C+4 ≤ B) (growth : 16*(2*C+1) ≤ G) (seed : ℓ ≤ B)
    (small : C*r*(1+B+G)^2 ≤ 1) (mesh : h*r ≤ 1/2)
    (room : 3*(h*r^2) ≤ U.δ/8)
    (c : boundedJointJet 7 ℓ S) (overlap : PhysicalOverlap T J φ U w (r^2) h σ L S e)
    (arc : ArcRetention T J φ U w d r h L K S e) (center : CenterChange J φ U w L C)
    (cells : ReachedCells T J φ U w d r h L K C) :
    ∃ a ∈ Icc (3*U.δ/4+h*r^2/64) (3*U.δ/4+3*(h*r^2)), inward w e L a = 3*U.δ/4 ∧
      ∃ N > 0, SectionArc T J φ U w d r h L (C*(1+B+G)+B+3*G+C) S a N := by
  obtain ⟨a,range,ea,ret⟩ := arc
  let lo := 3*U.δ/4
  let I := Icc lo a
  let p := arcPoint T J φ w d r h L S
  let g := arcCoordinates T J φ w d r h L S
  let x := fun i t => (g i t).1
  let z := fun i t => x i t/r
  have la : lo ≤ a := by dsimp [lo]; linarith only [range.1,mul_pos hp (sq_pos_of_pos rp)]
  have left : lo ∈ I := left_mem_Icc.mpr la
  have right : a ∈ I := right_mem_Icc.mpr la
  have high {t : ℝ} (ht : t ∈ I) : t < U.δ := by linarith only [ht.2,range.2,room,δp]
  have Gp : 0 ≤ G := by linarith
  choose stop nz cert last using ret
  let N := stop lo left
  have inner : ∀ i ≤ N, 0 < x i lo := fun i hi =>
    (div_pos_iff_of_pos_right rp).mp ((cert lo left).positive i hi)
  have per (t) (ht : t ∈ I) := shifted_phase_tangents rp hp Cp Bp cap growth small mesh seed (show t ≤ 7*U.δ/8 by linarith only [ht.2,range.2,room])
    c cells (cert t ht)
  have mono (i : ℕ) (all : ∀ t, ∀ ht : t ∈ I, i ≤ stop t ht+1) : StrictMonoOn (x i) I := by
    have d (t) (ht : t ∈ I) := tangent_deriv ((per t ht).1 i (all t ht))
    exact strictMonoOn_of_deriv_pos (convex_Icc ..) (fun t ht => (d t ht).2.continuousWithinAt)
      (fun t ht => (d t (interior_subset ht)).1)
  -- A shorter individual lifetime would put a nonpositive vertex on a
  -- strictly increasing image whose inner endpoint is still positive.
  have common (i) (hi : i ≤ N+1) : ∀ t, ∀ ht : t ∈ I, i ≤ stop t ht+1 := by
    induction i with
    | zero => intros; omega
    | succ i ih =>
      have all := ih (by omega)
      have order := mono i all
      intro t ht
      have pos := (inner i (by omega)).trans_le (order.monotoneOn left ht ht.1)
      have pre := all t ht
      by_contra! fail
      have eq : i = stop t ht+1 := by omega
      rw [eq] at pos
      have cross := (cert t ht).crossing.2
      exact (not_lt_of_ge cross) (div_pos pos rp)
  have live (i) (hi : i ≤ N) (t) (ht : t ∈ I) : i ≤ stop t ht := by
    have b := common (i+1) (by omega) t ht
    omega
  have ord (i) (hi : i ≤ N+1) := mono i (common i hi)
  have pos (i) (hi : i ≤ N) (t) (ht : t ∈ I) : 0 < x i t :=
    (inner i hi).trans_le ((ord i (by omega)).monotoneOn left ht ht.1)
  have scale (i t) : z i t = innerRadius w r (p i t) := rfl
  have oz (i) (hi : i ≤ N+1) : StrictMonoOn (z i) I :=
    fun t ht s hs ts => div_lt_div_of_pos_right (ord i hi ht hs ts) rp
  have seam (i) : p (i+1) a = p i lo := by
    let start := fun u => collarGraphPoint φ (r^2) S (base w L u)
    have band : a ∈ Icc (U.δ/2-σ) U.δ := ⟨by dsimp [lo] at la; linarith,(high right).le⟩
    obtain ⟨_,point,law⟩ := overlap.exact_step a band
    have first := ((cert a right).edge 0 (Nat.zero_le _)).1
    have old : advance T J d (r^2) h L w (start a) = start lo := by
      have br := (first _).mpr rfl
      have eq := (law.2.1 _).mp br
      rw [point,ea] at eq
      exact eq
    change (advance T J d (r^2) h L w)^[i+1] (start a) = (advance T J d (r^2) h L w)^[i] (start lo)
    rw [Function.iterate_succ_apply,old]
  have low := (cert lo left).crossing.2
  have low' : z (N+1) lo ≤ 0 := low
  have far : 0 < z (N+1) a := by rw [scale,seam]; exact div_pos (inner N le_rfl) rp
  have tan (i) (hi : i ≤ N+1) (t) (ht : t ∈ I) : tangent (g i) t (B+3*G) := by
    obtain ⟨l,lp,k,kb,der⟩ := (per t ht).1 i (common i hi t ht)
    have floor : -(3/2:ℝ) ≤ x i t/r := by
      by_cases before : i ≤ stop t ht
      · have positiveHere : 0 < x i t/r := (cert t ht).positive i before
        linarith only [positiveHere]
      · have lim := common i hi t ht
        have eq : i = stop t ht+1 := by omega
        rw [eq]
        have b := (cert t ht).crossing.1
        change -(3*(h*r)) < x (stop t ht+1) t/r at b
        linarith only [b,mesh]
    have b : max (1-x i t/r) 0 ≤ 3 := max_le (by linarith only [floor]) (by norm_num)
    exact ⟨l,lp,k,kb.trans (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left b Gp).trans_eq (mul_comm G 3))),der⟩
  have cont (i) (hi : i ≤ N+1) : ContinuousOn (z i) I :=
    fun t ht => ((tangent_deriv (tan i hi t ht)).2.div_const r).continuousWithinAt
  have cover := ContinuousOn.image_Icc_of_monotoneOn la (cont (N+1) le_rfl) (oz _ le_rfl).monotoneOn
  have zero : (0:ℝ) ∈ z (N+1) '' I := cover ▸ ⟨low',far.le⟩
  obtain ⟨t₀,ht₀,hit⟩ := zero
  have zero_iff (i t) : (p i t).1 = 0 ↔ z i t = 0 := by
    have dir : outward w ≠ 0 := by cases w <;> norm_num [outward]
    change _ ↔ outward w*(p i t).1/r = 0
    simp [dir,rp.ne']
  have phase : ∃! t, t ∈ I ∧ (p (N+1) t).1 = 0 :=
    ⟨t₀,⟨ht₀,(zero_iff ..).mpr hit⟩,fun t ht =>
      (oz (N+1) le_rfl).injOn ht.1 ht₀ (((zero_iff ..).mp ht.2).trans hit.symm)⟩
  let Z := C*(1+B+G)+B+3*G+C
  have costp : 0 ≤ C*(1+B+G) := mul_nonneg Cp (by linarith)
  have cost : C*(1+B+G) ≤ Z := by dsimp [Z]; linarith
  have extra : B+3*G+C ≤ Z := by dsimp [Z]; linarith
  have delta (i s t) : r*|z i t-z i s| = |x i t-x i s| := by
    dsimp only [z]; rw [← sub_div,abs_div,abs_of_pos rp,mul_div_cancel₀ _ rp.ne']
  have ub (i) (hi : i ≤ N+1) (t) (ht : t ∈ I) : x i t < U.δ := by
    induction i with
    | zero => simpa [x,g,launch_coordinates rp] using high ht
    | succ i ih =>
      have pre := (cert t ht).edge i (live i (by omega) t ht)
      have drift := pre.2.1
      change h*r/8 ≤ x i t/r-x (i+1) t/r at drift
      have lt : x (i+1) t/r < x i t/r := by linarith only [drift,mul_pos hp rp]
      exact ((div_lt_div_iff_of_pos_right rp).mp lt).trans (ih (by omega))
  refine ⟨a,range,ea,N,nz lo left,⟨pos,fun i hi t ht => ((cert t ht).edge i (live i hi t ht)).1,
    fun i _ => seam i,oz,?_,?_,?_,⟨cover,low',far⟩,phase,?_⟩⟩
  · intro i hi t ht
    obtain ⟨err,rng⟩ := (per t ht).2 i (live i hi t ht)
    exact ⟨(tangent_deriv (tan i (by omega) t ht)).1,err.trans (by nlinarith only [mul_le_mul_of_nonneg_right cost (mul_nonneg hp.le (sq_nonneg r))]),rng⟩
  · intro i hi s hs t ht
    have chord := secant (fun q hq => tan i hi q hq) hs ht
    change |(g i t).2-(g i s).2| ≤ Z*r*|z i t-z i s|
    rw [mul_assoc,delta]
    exact chord.trans (mul_le_mul_of_nonneg_right (by linarith only [extra,Cp]) (abs_nonneg _))
  · intro i hi s hs t ht
    dsimp only
    intro ps pt
    have chord := secant (fun q hq => tan i hi q hq) hs ht
    have γ := center (x i s) ⟨ps,(ub i hi s hs).le⟩ (x i t) ⟨pt,(ub i hi t ht).le⟩
    have xb (b) : base w L (x i b) = ((p i b).1,L) := by
      refine Prod.ext ?_ rfl
      change outward w*(outward w*(p i b).1) = _
      cases w <;> simp [outward]
    rw [xb,xb] at γ
    change |((g i t).2-collarGamma J φ ((p i t).1,L))-((g i s).2-collarGamma J φ ((p i s).1,L))| ≤ Z*r*|z i t-z i s|
    rw [mul_assoc,delta,sub_sub_sub_comm]
    change |(g i t).2-(g i s).2| ≤ (B+3*G)*|x i t-x i s| at chord
    exact (abs_sub ..).trans ((add_le_add chord γ).trans (by nlinarith only [mul_le_mul_of_nonneg_right extra (abs_nonneg (x i t-x i s))]))
  · let y := (p (N+1) t₀).2
    refine ⟨y,⟨N+1,le_rfl,t₀,ht₀,Prod.ext ((zero_iff ..).mpr hit) rfl⟩,?_⟩
    rintro v ⟨i,hi,t,ht,atV⟩
    have fast : (p i t).1 = 0 := congrArg Prod.fst atV
    have last : i = N+1 := by
      by_contra! e
      have zz := (zero_iff i t).mp fast
      exact (ne_of_gt (div_pos (pos i (by omega) t ht) rp)) zz
    subst i
    have same := phase.unique ⟨ht,fast⟩ ⟨ht₀,(zero_iff ..).mpr hit⟩
    subst t
    exact (congrArg Prod.snd atV).symm


end
end RKPilot.SmallStep.CompactFold.CommonGeometry
