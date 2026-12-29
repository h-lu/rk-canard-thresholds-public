module
public import RKPilot.GeneralTableau.BridgeDetuningSelection
import all RKPilot.GeneralTableau.BaseStage
import all RKPilot.GeneralTableau.InnerProjectionJet
import all RKPilot.GeneralTableau.StageMap

/-! Second derivatives of the divided RK map in outward distance and divided height. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.BridgeDetuning
open Set Metric Filter Physical CoupledTransport.SelectedWing OverlapOrbit ActualInnerTube InnerProjection
open scoped Topology ContDiff
noncomputable section

variable {ρ Ω : Radii} {G : Set (Data ρ)} {n : ℕ} {J : Data ρ} {T : Table n}
  {w : Wing} {φ ψ : ℝ → ℝ} {U : Uniform}

/-- A continued solution in the small open stage ball stays there under
small perturbations. Uniqueness in the larger ball identifies both selectors. -/
theorem stage_radius_germ {V : Plane → Plane} {d a τ K B : ℝ} {p : Plane} {s : Fin n → Plane}
    (inside : ‖s‖ < d) (da : d ≤ a) (rows : Stages T.1 V τ p s)
    (regular : ∀ j, ContDiffAt ℝ ω V (s j)) (kp : 0 ≤ K) (row : A06.RowBound T.1 B)
    (small : |τ| *B*K ≤ 1/2) (lip : ∀ y u, ‖y‖ ≤ a → ‖u‖ ≤ a → ‖V y-V u‖ ≤ K*‖y-u‖) :
    boxStages T V d τ =ᶠ[𝓝 p] boxStages T V a τ := by
  let large := boxStages T V a τ
  have uniq {x : Plane} {v t : Fin n → Plane} (hv : ‖v‖ ≤ a) (ht : ‖t‖ ≤ a)
      (rv : Stages T.1 V τ x v) (rt : Stages T.1 V τ x t) : v = t := by
    have dist := update_contraction (p := (τ,x)) kp row lip small hv ht
    rw [show stageUpdate T.1 V (τ,x) v = v from (funext rv).symm,
      show stageUpdate T.1 V (τ,x) t = t from (funext rt).symm] at dist
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [dist]))
  have initial : large p = s := boxStages_eq (inside.trans_le da) rows
    (fun u hu ru => uniq hu.le (inside.le.trans da) ru rows)
  obtain ⟨smooth,solve⟩ := parameter_stage_germ (q := id) (V := fun b : Plane × Plane => V b.2)
    (z := p) (inside.trans_le da) rows contDiffAt_id
    (fun j => (regular j).comp (f := Prod.snd) (p,s j) contDiffAt_snd) kp row small (Eventually.of_forall fun _ => lip)
  have openBall : ∀ᶠ x in 𝓝 p, ‖large x‖ < d :=
    (show ContinuousAt large p from smooth.continuousAt).norm.eventually_lt continuousAt_const (initial ▸ inside)
  filter_upwards [openBall,solve] with x hx rx
  exact boxStages_eq hx rx fun u hu ru => uniq (hu.le.trans da) (hx.le.trans da) ru rx

structure SpatialSecond (f : Plane → Plane) (p : Plane) (r h E : ℝ) : Prop where
  regular : ContDiffAt ℝ 2 f p
  bounds : ∀ v : Plane, let Q := secondVariation f p v v
    |Q.1| ≤ E*h*r^2*‖v‖^2 ∧ |Q.2| ≤ E*h*‖v‖^2

private theorem raw_spatial_second {a r h L A E : ℝ} {p : Plane}
    (raw : RawJets T J ψ U w a r h A E)
    (rect : base w L p.1 ∈ chartRectangle U) (vb : |p.2| ≤ A+1) :
    SpatialSecond (image T J ψ w a (r^2) h L) p r h E := by
  let I := fun q : Plane => argument w L q.1 q.2
  let s := I p
  let out := rawOutput T J ψ w a (r^2) h
  let X := fun b : Plane × ℝ => (out b).1-b.1.1
  let Y := fun b : Plane × ℝ => dividedHeight ψ (r^2) (out b)-b.2
  let σ := outward w
  let F := image T J ψ w a (r^2) h L
  have xb := raw.horizontal _ rect _ vb
  have yb := raw.displacement _ rect _ vb
  have xs : ContDiffAt ℝ 2 X s := xb.1
  have ys : ContDiffAt ℝ 2 Y s := yb.1
  have eqI : I = fun q => (((0,L),0) : Plane × ℝ) + liftDir w q := by
    funext q; ext <;> simp [I,argument,base,liftDir]
  have ireg : ContDiffAt ℝ 2 I p := by rw [eqI]; fun_prop
  have normI (v) : ‖liftDir w v‖ = ‖v‖ := by
    cases w <;> simp [liftDir,Prod.norm_def,outward]
  have pc : ContDiffAt ℝ 2 (fun q => X (I q)) p := xs.comp (f := I) p ireg
  have vc : ContDiffAt ℝ 2 (fun q => Y (I q)) p := ys.comp (f := I) p ireg
  have ex : F = fun q => (q.1+σ*X (I q),q.2+Y (I q)) := by
    funext q
    apply Prod.ext
    · change σ*(out (I q)).1 = q.1+σ*((out (I q)).1-σ*q.1)
      have sq : σ*σ = 1 := by cases w <;> norm_num [σ,outward]
      rw [mul_sub,← mul_assoc,sq,one_mul]; ring
    · change dividedHeight ψ (r^2) (out (I q)) = q.2+(dividedHeight ψ (r^2) (out (I q))-q.2); ring
  have reg : ContDiffAt ℝ 2 F p := ex ▸ (contDiffAt_fst.add (contDiffAt_const.mul pc)).prodMk (contDiffAt_snd.add vc)
  refine ⟨reg,?_⟩
  intro v
  have pull {f : Plane × ℝ → ℝ} (fr : ContDiffAt ℝ 2 f s) :
      secondVariation (fun q => f (I q)) p v v = secondVariation f s (liftDir w v) (liftDir w v) := by
    rw [SecondVariation.comp (g := I) fr ireg,show secondVariation I p v v = 0 by rw [eqI,SecondVariation.affine],
      map_zero,zero_add,(argument_deriv w L p).fderiv]
  let scalar : ℝ →L[ℝ] ℝ := σ • ContinuousLinearMap.id ℝ ℝ
  have qx : (secondVariation F p v v).1 = σ*secondVariation X s (liftDir w v) (liftDir w v) := by
    rw [ex,SecondVariation.prod (contDiffAt_fst.add (contDiffAt_const.mul pc)) (contDiffAt_snd.add vc)]
    change secondVariation (fun q : Plane => q.1 + scalar (X (I q))) p v v = _
    rw [SecondVariation.add (g := fun q => scalar (X (I q))) contDiffAt_fst (scalar.contDiff.contDiffAt.comp p pc),
      show secondVariation Prod.fst p v v = 0 from SecondVariation.linear (.fst ℝ ℝ ℝ) _ _ _,zero_add,SecondVariation.linear_comp scalar pc,pull xs]
    rfl
  have qy : (secondVariation F p v v).2 = secondVariation Y s (liftDir w v) (liftDir w v) := by
    rw [ex,SecondVariation.prod (contDiffAt_fst.add (contDiffAt_const.mul pc)) (contDiffAt_snd.add vc)]
    change secondVariation (fun q : Plane => q.2+Y (I q)) p v v = _
    rw [SecondVariation.add contDiffAt_snd vc,show secondVariation Prod.snd p v v = 0 from SecondVariation.linear (.snd ℝ ℝ ℝ) _ _ _,zero_add,pull ys]
  change |(secondVariation F p v v).1| ≤ _ ∧ |(secondVariation F p v v).2| ≤ _
  rw [qx,qy,abs_mul,show |σ| = 1 by cases w <;> norm_num [σ,outward],one_mul]
  simpa only [X,Y,out,s,I,argument,Real.norm_eq_abs,normI,pow_two,mul_assoc] using And.intro
    (SecondVariation.norm_bound xb.2.2.2 (liftDir w v) (liftDir w v))
    (SecondVariation.norm_bound yb.2.2.2 (liftDir w v) (liftDir w v))

/-- Pull the buffered physical Hessians to the selected stage ball at one
genuine edge. The reference curve agrees on open sets at both abscissae. -/
theorem selected_spatial_second {V : Uniform} {a d r h L A E K B : ℝ} {p dest : Plane}
    (rp : 0 < r) (hp : 0 ≤ h) (raw : RawJets T J ψ V w a r h A E)
    (region : U.stageRegion = ball 0 d) (dp : 0 < d) (da : d ≤ a)
    (agree : ∀ x, |x| < 2*U.δ → φ x = ψ x)
    (source : |p.1| < 2*U.δ) (target : |dest.1| < 2*U.δ)
    (br : branch (oriented T w) (vector J (r^2) (r^2*L)) U.stageRegion w.sign h p dest)
    (rect : (p.1,L) ∈ chartRectangle V) (vb : |dividedHeight φ (r^2) p| ≤ A+1)
    (kp : 0 ≤ K) (row : A06.RowBound (oriented T w).1 B) (small : |w.sign*h| *B*K ≤ 1/2)
    (regular : ∀ u, ‖u‖ ≤ a → ContDiffAt ℝ ω (vector J (r^2) (r^2*L)) u)
    (lip : ∀ y u, ‖y‖ ≤ a → ‖u‖ ≤ a →
      ‖vector J (r^2) (r^2*L) y-vector J (r^2) (r^2*L) u‖ ≤ K*‖y-u‖)
    (curve : ContinuousAt ψ p.1) :
    SpatialSecond (image T J φ w d (r^2) h L) (coordinates φ w r p) r h E := by
  let q := coordinates φ w r p
  let ν := r^2
  let input := fun u : Plane => chartInput ψ ν u.2 (base w L u.1)
  let fast := fun u : Plane => outward w*u.1
  have x0 : fast q = p.1 := by cases w <;> simp [fast,q,coordinates,OverlapOrbit.radius,outward]
  have f0 : input q = p := by
    have same := reconstruct φ w rp L p
    change chartInput φ ν q.2 (base w L q.1) = p at same
    refine Eq.trans (b := chartInput φ ν q.2 (base w L q.1)) (Prod.ext rfl ?_) same
    change ψ (fast q)+ν*q.2 = φ (fast q)+ν*q.2
    rw [x0,agree _ source]
  have xc : Continuous fast := by dsimp [fast]; fun_prop
  have ic : ContinuousAt input q :=
    xc.continuousAt.prodMk (((x0 ▸ curve).comp xc.continuousAt).add (continuousAt_const.mul continuousAt_snd))
  obtain ⟨s,_,_,path,out⟩ := br
  obtain ⟨rows,inside,_⟩ := path h ⟨hp,le_rfl⟩
  have ds : ‖s h‖ < d := (pi_norm_lt_iff dp).mpr fun j => mem_ball_zero_iff.mp (region ▸ inside j)
  have germ := stage_radius_germ ds da rows (fun j => regular _ ((norm_le_pi_norm _ j).trans (ds.le.trans da)))
    kp row small lip
  have sameOut : advance T J d ν h L w =ᶠ[𝓝 p] advance T J a ν h L w := by
    filter_upwards [germ] with v hv
    exact congrArg (stepOutput (oriented T w).2.1 (vector J ν (ν*L)) (w.sign*h) v) hv
  have initial : advance T J a ν h L w p = dest := by
    have eq : boxStages (oriented T w) (vector J ν (ν*L)) a (w.sign*h) p = s h :=
      boxStages_eq (ds.trans_le da) rows (fun u hu ru => by
        have dist := update_contraction (p := (w.sign*h,p)) kp row lip small hu.le (ds.le.trans da)
        rw [show stageUpdate _ _ (w.sign*h,p) u = u from (funext ru).symm,
          show stageUpdate _ _ (w.sign*h,p) (s h) = s h from (funext rows).symm] at dist
        exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [dist])))
    change stepOutput _ _ _ p _ = dest
    rw [eq,out]
  have brg : base w L q.1 = (p.1,L) := Prod.ext x0 rfl
  have bound := raw_spatial_second (p := q) raw (brg ▸ rect) vb
  let wide := image T J ψ w a ν h L
  have back (v : Plane) : outward w*(wide v).1 = (advance T J a ν h L w (input v)).1 := by
    change outward w*(outward w*(advance T J a ν h L w (input v)).1) = _
    cases w <;> simp [outward]
  have cy : ContinuousAt (fun v => outward w*(wide v).1) q :=
    continuousAt_const.mul bound.regular.continuousAt.fst
  have y0 : outward w*(wide q).1 = dest.1 := by rw [back,f0,initial]
  have openX := isOpen_lt continuous_abs (continuous_const (y := 2*U.δ))
  have near : image T J φ w d ν h L =ᶠ[𝓝 q] wide := by
    filter_upwards [(f0 ▸ ic.tendsto).eventually sameOut,
      xc.continuousAt.tendsto.eventually (openX.mem_nhds (x0 ▸ source)),
      cy.tendsto.eventually (openX.mem_nhds (y0 ▸ target))] with v hv hx hy
    have inputEq : chartInput φ ν v.2 (base w L v.1) = input v :=
      Prod.ext rfl (congrArg (·+ν*v.2) (agree (fast v) hx))
    have ht : |(advance T J a ν h L w (input v)).1| < 2*U.δ := back v ▸ hy
    change coordinates φ w r (advance T J d ν h L w (chartInput φ ν v.2 (base w L v.1))) =
      coordinates ψ w r (advance T J a ν h L w (input v))
    rw [inputEq,hv]
    simp only [coordinates,dividedHeight,agree _ ht]
  exact ⟨bound.regular.congr_of_eventuallyEq near,fun v => (SecondVariation.congr near v v) ▸ bound.bounds v⟩

end
end RKPilot.SmallStep.CompactFold.BridgeDetuning
