module
public import RKPilot.GeneralTableau.MatchedCollarFirstResponseLaw
import all RKPilot.GeneralTableau.MatchedCollarTransitionNoQuadratic

/-! A sign calculation for the response trace. The cutoff may oscillate
in its outer transition. Positivity is obtained in a gauge which
eliminates all cutoff derivatives, not by assuming that it is monotone. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.MatchedCollar
open Set Filter Metric Physical ReferenceJets AdmissionJets BridgeDetuning
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem upstream_nonnegative {a d W : ℝ→ℝ} {l u : ℝ}
    (lr : l≤u) (wr : Differentiable ℝ W)
    (a0 : ∀ s∈Icc l u, 0≤a s) (dp : ∀ s∈Icc l u, 0<d s)
    (law : ∀ s∈Icc l u, 0≤a s*deriv W s+d s*W s)
    (wl : 0≤W l) : ∀ s∈Icc l u, 0≤W s := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc l u).Nonempty from ⟨l,le_rfl,lr⟩) wr.continuous.continuousOn
  suffices b : 0≤W t by
    exact fun s hs => b.trans (hm hs)
  by_contra! neg
  have lt : l<t := lt_of_le_of_ne ht.1 (fun e => by rw [← e] at neg; linarith)
  have cone : l-t∈posTangentConeAt (Icc l u) t :=
    sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc l u).segment_subset ht ⟨le_rfl,lr⟩)
  have ds := hm.isLocalMinOn.hasFDerivWithinAt_nonneg
    ((wr t).hasFDerivAt.hasFDerivWithinAt (s:=Icc l u)) cone
  rw [fderiv_eq_smul_deriv,smul_eq_mul] at ds
  have wneg : deriv W t≤0 := nonpos_of_mul_nonneg_right ds (sub_neg.mpr lt)
  have z := law t ht
  linarith only [z,mul_nonpos_of_nonneg_of_nonpos (a0 t ht) wneg,mul_neg_of_pos_of_neg (dp t ht) neg]

private theorem response_propagates_strict {a d W : ℝ→ℝ} {l u : ℝ}
    (lr : l≤u) (ac : Continuous a) (dc : Continuous d) (wr : Differentiable ℝ W)
    (ap : ∀ s∈Icc l u, 0<a s) (w0 : ∀ s∈Icc l u, 0≤W s)
    (law : ∀ s∈Icc l u, 0≤a s*deriv W s+d s*W s)
    (wl : 0<W l) : 0<W u := by
  obtain ⟨K,bd⟩ := isCompact_Icc.bddAbove_image
    ((dc.continuousOn.div ac.continuousOn (fun s hs => (ap s hs).ne')) :
      ContinuousOn (fun s => d s/a s) (Icc l u))
  let V := fun s => Real.exp (K*s)*W s
  have Vder (s : ℝ) : HasDerivAt V (Real.exp (K*s)*(K*W s+deriv W s)) s := by
    convert (((hasDerivAt_id s).const_mul K).exp.mul (wr s).hasDerivAt) using 1
    · rfl
    · simp only [id_eq]; ring
  have Vmono : MonotoneOn V (Icc l u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
      (fun s _ => (Vder s).continuousAt.continuousWithinAt)
      (fun s _ => (Vder s).differentiableAt.differentiableWithinAt)
    intro s hs
    have hs' := interior_subset hs
    have dk' := (div_le_iff₀ (ap s hs')).mp (show d s/a s≤K from bd (mem_image_of_mem _ hs'))
    have b := law s hs'
    have p : 0≤K*W s+deriv W s := by
      have v := mul_le_mul_of_nonneg_right dk' (w0 s hs')
      apply nonneg_of_mul_nonneg_right _ (ap s hs')
      nlinarith only [v,b]
    rw [(Vder s).deriv]
    positivity
  have p : 0<V u := (mul_pos (Real.exp_pos _) wl).trans_le
    (Vmono ⟨le_rfl,lr⟩ ⟨lr,le_rfl⟩ lr)
  exact pos_of_mul_pos_right p (Real.exp_pos _).le

/-- The exact scalar response on the outer half of the actual buffer.
Tangency and the original quadratic forcing imply strict positivity at
the physical outer endpoint. The estimate is at fixed positive ν;
the comparison multiplier need not be uniform as ν tends to zero. -/
theorem canonical_scalar_response_trace {c v V : ℝ→ℝ} {δ κ ν A B : ℝ}
    (δp : 0<δ) (κp : 0<κ) (νp : 0<ν) (A0 : 0≤A) (_B0 : 0≤B)
    (cr : Continuous c) (vr : ContDiff ℝ 2 v) (Vr : Differentiable ℝ V)
    (range : ∀ s, c s∈Icc 0 1)
    (left : c (-3*δ)=0) (right : c (-2*δ)=1)
    (vb : ∀ s, |v s|≤A) (p1 : ∀ s, |deriv v s|≤B)
    (p2 : ∀ s, |iteratedDeriv 2 v s|≤B)
    (small : ν^2*A^2*B+κ*ν*A*B≤κ*δ)
    (damp : ∀ s, 0<κ*(1-c s)-2*c s*s-ν*c s*deriv v s)
    (tang : ∀ s, (κ*(1-c s)-2*c s*s-ν*c s*deriv v s)*v s=c s*s)
    (pde : ∀ s, (-ν*c s*v s)*deriv V s+
        (κ*(1-c s)-2*c s*s-ν*c s*deriv v s)*V s =
      (c s*(2*s^2*(1+2*v s)-ν*v s*(1+2*v s)+ν*s*(1+2*v s)*deriv v s)-
        (ν*c s*v s)^2*iteratedDeriv 2 v s)/2) :
    0<V (-2*δ) := by
  let a := fun s => -ν*c s*v s
  let d := fun s => κ*(1-c s)-2*c s*s-ν*c s*deriv v s
  let H := fun s => (s*(1+2*v s)+ν*v s*deriv v s)/2
  let W := fun s => V s-H s
  let l := -3*δ
  let u := -2*δ
  have lu : l<u := by dsimp [l,u]; linarith
  have vdiff := vr.differentiable (by decide)
  have vpr : ContDiff ℝ 1 (deriv v) := by
    have e : deriv v = fun s => fderiv ℝ v s 1 := by funext s; rw [fderiv_eq_smul_deriv]; simp
    rw [e]
    exact (ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).contDiff.comp (vr.fderiv_right (by decide))
  have vpDiff := vpr.differentiable (by decide)
  have hd (s : ℝ) : HasDerivAt H
      ((1+2*v s+2*s*deriv v s+ν*(deriv v s)^2+ν*v s*iteratedDeriv 2 v s)/2) s := by
    have h1 := (hasDerivAt_id s).mul (((vdiff s).hasDerivAt.const_mul 2).const_add 1)
    have h2 := ((vdiff s).hasDerivAt.mul (vpDiff s).hasDerivAt).const_mul ν
    convert (h1.add h2).div_const 2 using 1
    · funext t; simp [H,Pi.mul_apply]; ring
    · rw [iteratedDeriv_succ,iteratedDeriv_one]; simp only [id_eq]; ring
  have wd (s : ℝ) : HasDerivAt W (deriv V s-deriv H s) s :=
    (Vr s).hasDerivAt.sub ((hd s).deriv ▸ (hd s))
  have wr : Differentiable ℝ W := fun s => (wd s).differentiableAt
  have nonpos (s : ℝ) (hs : s∈Icc l u) : v s≤0 := by
    have m : d s*v s≤0 := (tang s).trans_le (mul_nonpos_of_nonneg_of_nonpos (range s).1
      (hs.2.trans (by dsimp [u]; linarith)))
    exact nonpos_of_mul_nonpos_right m (damp s)
  have apos (s : ℝ) (hs : s∈Icc l u) (cp : 0<c s) : 0<a s := by
    have neg : d s*v s<0 := (tang s).trans_lt (mul_neg_of_pos_of_neg cp
      (hs.2.trans_lt (by dsimp [u]; linarith)))
    have vn : v s<0 := neg_of_mul_neg_right neg (damp s).le
    dsimp [a]; exact mul_pos_of_neg_of_neg (by nlinarith only [mul_pos νp cp]) vn
  have a0 (s : ℝ) (hs : s∈Icc l u) : 0≤a s := by
    dsimp [a]
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr νp.le) (range s).1)
      (nonpos s hs)
  have gauge (s : ℝ) : a s*deriv W s+d s*W s=
      (1-c s)*(c s*ν^2*(v s)^2*iteratedDeriv 2 v s+
        2*κ*s*v s+κ*ν*v s*deriv v s-κ*s)/2 := by
    have cv : c s*(2*H s)=κ*(1-c s)*v s := by
      dsimp [H]
      linear_combination -(tang s)
    have dh : d s*(2*H s)=κ*(1-c s)*s := by
      dsimp only [H,d]
      linear_combination (2*s+ν*deriv v s)*(tang s)
    rw [(wd s).deriv,(hd s).deriv]
    dsimp only [W]
    calc
      _ = (c s*(2*s+ν*deriv v s)*(2*H s)-d s*(2*H s)+
          c s*(1-c s)*ν^2*(v s)^2*iteratedDeriv 2 v s)/2 := by
        dsimp only [a,d,H]
        linear_combination pde s
      _ = _ := by
        linear_combination ((2*s+ν*deriv v s)/2)*cv-dh/2
  have forcing (s : ℝ) (hs : s∈Icc l u) :
      κ*δ≤c s*ν^2*(v s)^2*iteratedDeriv 2 v s+
        2*κ*s*v s+κ*ν*v s*deriv v s-κ*s := by
    have b1 : |c s*ν^2*(v s)^2*iteratedDeriv 2 v s|≤ν^2*A^2*B := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (range s).1,abs_pow,abs_of_nonneg νp.le,abs_pow]
      have b : c s*ν^2≤ν^2 := (mul_le_mul_of_nonneg_right (range s).2 (sq_nonneg ν)).trans_eq (one_mul _)
      gcongr <;> first | exact vb s | exact p2 s
    have b2 : |κ*ν*v s*deriv v s|≤κ*ν*A*B := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_pos κp,abs_of_pos νp]
      gcongr <;> first | exact vb s | exact p1 s
    have pos : 0≤2*κ*s*v s := mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hs.2.trans (by dsimp [u]; linarith)))
      (nonpos s hs)
    have edge : -κ*s≥2*κ*δ := by
      have t := mul_le_mul_of_nonneg_left hs.2 κp.le
      dsimp [u] at t
      linarith only [t]
    linarith only [(abs_le.mp b1).1,(abs_le.mp b2).1,pos,edge,small]
  have law (s : ℝ) (hs : s∈Icc l u) : 0≤a s*deriv W s+d s*W s := by
    rw [gauge]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (range s).2)
      ((mul_pos κp δp).le.trans (forcing s hs))) (by norm_num)
  have lawStrict (s : ℝ) (hs : s∈Icc l u) (c1 : c s<1) :
      0<a s*deriv W s+d s*W s := by
    rw [gauge]
    exact div_pos (mul_pos (sub_pos.mpr c1) ((mul_pos κp δp).trans_le (forcing s hs))) (by norm_num)
  have lv : v l=0 := by
    have t := tang l
    change d l*v l=c l*l at t
    rw [show c l=0 from left,zero_mul] at t
    exact (mul_eq_zero.mp t).resolve_left (damp l).ne'
  have lV : V l=0 := by
    have t := pde l
    rw [show c l=0 from left] at t
    simp at t
    exact t.resolve_left κp.ne'
  have wl : 0≤W l := by
    simp only [W,H,lv,lV,mul_zero,add_zero,zero_mul,zero_sub,l]
    linarith
  have w0 := upstream_nonnegative lu.le wr a0 (fun s _ => damp s) law wl
  -- Last crossing of half a cutoff, followed by a three-quarter point.
  -- This uses no monotonicity of the selected cutoff.
  let K := Icc l u ∩ {s | c s≤1/2}
  have Kl : l∈K := ⟨⟨le_rfl,lu.le⟩,by change c l≤1/2; rw [show c l=0 from left]; norm_num⟩
  have Kc : IsCompact K := isCompact_Icc.inter_right (isClosed_le cr continuous_const)
  obtain ⟨t,ht,tmax⟩ := Kc.exists_isMaxOn ⟨l,Kl⟩ (continuous_id.continuousOn (s:=K))
  have tu : t<u := lt_of_le_of_ne ht.1.2 (fun e => by
    have b : c t≤1/2 := ht.2
    rw [e,show c u=1 from right] at b; norm_num at b)
  have hit : (3/4:ℝ)∈Icc (c t) (c u) := by
    have b : c t≤1/2 := ht.2
    rw [show c u=1 from right]
    exact ⟨b.trans (by norm_num),by norm_num⟩
  obtain ⟨y,hy,cy⟩ := intermediate_value_Icc tu.le cr.continuousOn hit
  have ty : t<y := lt_of_le_of_ne hy.1 (fun e => by
    have b : c t≤1/2 := ht.2
    rw [e,cy] at b; norm_num at b)
  have yu : y<u := lt_of_le_of_ne hy.2 (fun e => by
    rw [e,show c u=1 from right] at cy; norm_num at cy)
  have ymem : y∈Ioo l u := ⟨ht.1.1.trans_lt ty,yu⟩
  have wy : 0<W y := by
    refine lt_of_le_of_ne (w0 y ⟨ymem.1.le,yu.le⟩) ?_
    intro e
    have mn : IsMinOn W (Icc l u) y := by
      intro s hs
      rw [← e]; exact w0 s hs
    have der := (mn.isLocalMin (Icc_mem_nhds ymem.1 ymem.2)).deriv_eq_zero
    have strict := lawStrict y ⟨ymem.1.le,yu.le⟩ (by rw [cy]; norm_num)
    rw [der,← e] at strict
    simp at strict
  have ac : Continuous a := by dsimp [a]; fun_prop
  have dc : Continuous d := by
    have vc := vpr.continuous
    dsimp [d]; fun_prop
  have p := response_propagates_strict yu.le ac dc wr
    (fun s hs => apos s ⟨ymem.1.le.trans hs.1,hs.2⟩ (by
      have cp : 1/2<c s := by
        by_contra! b
        have le := tmax (show s∈K from ⟨⟨ymem.1.le.trans hs.1,hs.2⟩,b⟩)
        exact (not_le.mpr (ty.trans_le hs.1)) le
      linarith))
    (fun s hs => w0 s ⟨ymem.1.le.trans hs.1,hs.2⟩)
    (fun s hs => law s ⟨ymem.1.le.trans hs.1,hs.2⟩) wy
  have zero : H u=0 := by
    have e : d u*(2*H u)=κ*(1-c u)*u := by
      dsimp only [H,d]
      linear_combination (2*u+ν*deriv v u)*(tang u)
    rw [show c u=1 from right] at e
    simp at e
    exact e.resolve_left (damp u).ne'
  change 0<V u-H u at p
  rw [zero,sub_zero] at p
  exact p


private theorem oriented_slice_deriv (w : Wing) {S : Plane→ℝ} (reg : Differentiable ℝ S) (s : ℝ) :
    deriv (fun t => S (w.sign*t,0)) s=w.sign*axisPartial (1,0) S (w.sign*s,0) := by
  let g := fun t : ℝ => (w.sign*t,(0:ℝ))
  have hd : HasDerivAt g (w.sign,0) s := by
    simpa [g] using (((hasDerivAt_id s).const_mul w.sign).prodMk (hasDerivAt_const s (0:ℝ)))
  have dr := ((reg (g s)).hasFDerivAt.comp_hasDerivAt s hd).deriv
  change deriv (S ∘ g) s=_
  rw [dr]
  unfold axisPartial
  rw [show (w.sign,(0:ℝ))=w.sign • ((1,0):Plane) by simp,map_smul,smul_eq_mul]

private theorem oriented_slice_second (w : Wing) {S : Plane→ℝ} (reg : ContDiff ℝ 2 S) (s : ℝ) :
    iteratedDeriv 2 (fun t => S (w.sign*t,0)) s=
      axisPartial (1,0) (axisPartial (1,0) S) (w.sign*s,0) := by
  have d1 := oriented_slice_deriv w (reg.differentiable (by decide))
  have pr : ContDiff ℝ 1 (axisPartial (1,0) S) :=
    (ContinuousLinearMap.apply ℝ ℝ (1,0)).contDiff.comp (reg.fderiv_right (by decide))
  rw [iteratedDeriv_succ,iteratedDeriv_one,funext d1]
  rw [deriv_const_mul]
  · rw [oriented_slice_deriv w (pr.differentiable (by decide))]
    cases w <;> simp [Wing.sign]
  · exact ((pr.comp (by fun_prop : ContDiff ℝ 1 (fun t : ℝ => (w.sign*t,(0:ℝ))))).differentiable (by decide) s)

theorem physical_outer_response_positive {U : Uniform} {w : Wing}
    {χ Sf V : Plane→ℝ} {K B A κ ν : ℝ}
    (valid : U.valid) (cut : ChartCutoff U w χ K) (hl : (0:ℝ)∈Icc U.Llo U.Lhi)
    (κp : 0<κ) (νp : 0<ν) (A0 : 0≤A) (B0 : 0≤B)
    (sf : boundedJointJet 6 B Sf) (strip : ∀ z, |Sf z|≤A) (vr : Differentiable ℝ V)
    (small₁ : ν*B≤min κ (7*U.δ/8)/2)
    (small₂ : ν^2*A^2*B+κ*ν*A*B≤κ*U.δ)
    (tang : ∀ x, responseDamping w ν κ χ Sf (x,0)*Sf (x,0)=χ (x,0)*w.sign*x)
    (law : ∀ z, responseBase w ν χ Sf z*axisPartial (1,0) V z+
      responseDamping w ν κ χ Sf z*V z=responseForcing w ν χ Sf z) :
    0<V (outerCollarEnd U.δ w,0) := by
  let i := fun s : ℝ => (w.sign*s,(0:ℝ))
  let c := χ ∘ i
  let v := Sf ∘ i
  let W := V ∘ i
  have ir : ContDiff ℝ 2 i := by dsimp [i]; fun_prop
  have iv : ContDiff ℝ 2 v := (sf.1.of_le (by decide : (2:ℕ∞ω)≤6)).comp ir
  have ic : Continuous c := cut.smooth.continuous.comp ir.continuous
  have iw : Differentiable ℝ W := vr.comp (ir.differentiable (by decide))
  have dv (s : ℝ) : deriv v s=w.sign*axisPartial (1,0) Sf (i s) :=
    oriented_slice_deriv w (sf.1.differentiable (by decide)) s
  have dw (s : ℝ) : deriv W s=w.sign*axisPartial (1,0) V (i s) :=
    oriented_slice_deriv w vr s
  have d2 (s : ℝ) : iteratedDeriv 2 v s=axisPartial (1,0) (axisPartial (1,0) Sf) (i s) :=
    oriented_slice_second w (sf.1.of_le (by decide)) s
  have ab : |w.sign|=1 := by cases w <;> norm_num [Wing.sign]
  have left : c (-3*U.δ)=0 := by
    by_contra nz
    have b := (cut.support _ nz).1.1
    change |w.sign*(-3*U.δ)|≤5*U.δ/2 at b
    rw [abs_mul,ab,one_mul,abs_of_neg (by linarith only [valid.1])] at b
    linarith only [b,valid.1]
  have outer : i (-2*U.δ)=(outerCollarEnd U.δ w,0) := by
    cases w <;> simp [i,Wing.sign,outerCollarEnd]
  have right : c (-2*U.δ)=1 := by
    apply cut.plateau
    rw [outer]
    apply cut.collar_base
    exact ⟨by cases w <;> simp only [outerCollarEnd,collar,mem_Icc] <;>
      constructor <;> linarith only [valid.1],hl⟩
  have j1 := axis_partial_jet (n:=5) (d:=(1,0)) (by norm_num [Prod.norm_def]) sf
  have j2 := axis_partial_jet (n:=4) (d:=(1,0)) (by norm_num [Prod.norm_def]) j1
  have s1 (s : ℝ) : |deriv v s|≤B := by
    rw [dv,abs_mul,ab,one_mul]
    simpa [norm_iteratedFDeriv_zero] using j1.2 (i s) 0 (by decide)
  have s2 (s : ℝ) : |iteratedDeriv 2 v s|≤B := by
    rw [d2]
    simpa [norm_iteratedFDeriv_zero] using j2.2 (i s) 0 (by decide)
  have damp (s : ℝ) :
      κ*(1-c s)-2*c s*s-ν*c s*deriv v s=responseDamping w ν κ χ Sf (i s) := by
    rw [dv]
    dsimp [c,i,responseDamping]
    cases w <;> simp only [Wing.sign] <;> ring
  have tangent (s : ℝ) : (κ*(1-c s)-2*c s*s-ν*c s*deriv v s)*v s=c s*s := by
    rw [damp]
    change responseDamping w ν κ χ Sf (w.sign*s,0)*Sf (w.sign*s,0)=c s*s
    rw [tang]
    dsimp [c,i]
    cases w <;> simp [Wing.sign]
  have pde (s : ℝ) : (-ν*c s*v s)*deriv W s+
        (κ*(1-c s)-2*c s*s-ν*c s*deriv v s)*W s =
      (c s*(2*s^2*(1+2*v s)-ν*v s*(1+2*v s)+ν*s*(1+2*v s)*deriv v s)-
        (ν*c s*v s)^2*iteratedDeriv 2 v s)/2 := by
    rw [damp,dw,dv,d2]
    have e := law (i s)
    dsimp only [W,c,v,i,Function.comp_apply] at e ⊢
    unfold responseForcing responseRawQuadratic responseBase at e
    cases w <;> simp only [Wing.sign] at e ⊢ <;> linear_combination e
  have p := canonical_scalar_response_trace valid.1 κp νp A0 B0 ic iv iw
    (fun s => cut.range (i s)) left right (fun s => strip (i s)) s1 s2 small₂
    (fun s => (half_pos (lt_min κp (by linarith only [valid.1]))).trans_le
      ((response_damping_lower valid cut κp νp.le sf small₁ (i s)).trans_eq (damp s).symm))
    tangent pde
  change 0<V (i (-2*U.δ)) at p
  rwa [outer] at p

end
end RKPilot.SmallStep.CompactFold.MatchedCollar
