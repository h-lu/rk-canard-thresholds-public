module
public import RKPilot.GeneralTableau.FlowJetCompactness

/-! One mixed derivative is enough to differentiate the spatial graph
equation in detuning. The argument uses rectangular differences and
the two one-dimensional mean value bounds. It does not assume that
the C¹ limit has acquired a C² jet, and it works at all closed faces. -/
@[expose] public section
namespace RKPilot.SmallStep.CompactFold.FlowLimit
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section

theorem spatial_slice_derivative {a lo hi : ℝ} {Y : P → ℝ}
    (reg : ContDiffOn ℝ 1 Y (Icc 0 a ×ˢ Icc lo hi))
    {z L : ℝ} (hz : z ∈ Icc 0 a) (hl : L ∈ Icc lo hi) :
    HasDerivWithinAt (fun s => Y (s,L))
      (fderivWithin ℝ Y (Icc 0 a ×ˢ Icc lo hi) (z,L) (1,0)) (Icc 0 a) z := by
  have line : HasDerivAt (fun s : ℝ => ((s,L):P)) (1,0) z := (hasDerivAt_id' z).prodMk (hasDerivAt_const z L)
  exact (((reg (z,L) ⟨hz,hl⟩).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
    ).comp_hasDerivWithinAt z
      (line.hasDerivWithinAt)
      (show MapsTo (fun s : ℝ => ((s,L):P)) (Icc 0 a) (Icc 0 a ×ˢ Icc lo hi) from fun s hs => ⟨hs,hl⟩)

theorem detuning_slice_derivative {a lo hi : ℝ} {Y : P → ℝ}
    (reg : ContDiffOn ℝ 1 Y (Icc 0 a ×ˢ Icc lo hi))
    {z L : ℝ} (hz : z ∈ Icc 0 a) (hl : L ∈ Icc lo hi) :
    HasDerivWithinAt (fun l => Y (z,l))
      (fderivWithin ℝ Y (Icc 0 a ×ˢ Icc lo hi) (z,L) (0,1)) (Icc lo hi) L := by
  have line : HasDerivAt (fun l : ℝ => ((z,l):P)) (0,1) L := (hasDerivAt_const L z).prodMk (hasDerivAt_id' L)
  exact (((reg (z,L) ⟨hz,hl⟩).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
    ).comp_hasDerivWithinAt L
      (line.hasDerivWithinAt)
      (show MapsTo (fun l : ℝ => ((z,l):P)) (Icc lo hi) (Icc 0 a ×ˢ Icc lo hi) from fun l hl' => ⟨hz,hl'⟩)

/-- If the spatial column has a continuous detuning derivative, the
detuning column has the advertised spatial derivative. No derivative
of the latter in the detuning variable is needed. -/
theorem mixed_from_continuous_partial {a lo hi : ℝ} {Y Q V R : P → ℝ}
    (width : lo < hi)
    (xs : ∀ z ∈ Icc 0 a, ∀ L ∈ Icc lo hi, HasDerivWithinAt (fun s => Y (s,L)) (Q (z,L)) (Icc 0 a) z)
    (ls : ∀ z ∈ Icc 0 a, ∀ L ∈ Icc lo hi, HasDerivWithinAt (fun l => Y (z,l)) (V (z,L)) (Icc lo hi) L)
    (mixed : ∀ z ∈ Icc 0 a, ∀ L ∈ Icc lo hi, HasDerivWithinAt (fun l => Q (z,l)) (R (z,L)) (Icc lo hi) L)
    (cont : ContinuousOn R (Icc 0 a ×ˢ Icc lo hi))
    {z L : ℝ} (hz : z ∈ Icc 0 a) (hl : L ∈ Icc lo hi) :
    HasDerivWithinAt (fun s => V (s,L)) (R (z,L)) (Icc 0 a) z := by
  let I := Icc 0 a
  let J := Icc lo hi
  let c := R (z,L)
  rw [hasDerivWithinAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro ε ep
  obtain ⟨δ,dp,near⟩ := Metric.continuousWithinAt_iff.mp (cont (z,L) ⟨hz,hl⟩) ε ep
  have znear : ∀ᶠ z' in 𝓝[I] z, |z'-z| < δ := by
    have t : Tendsto (fun z' : ℝ => |z'-z|) (𝓝[I] z) (𝓝 0) := by
      simpa only [sub_self,abs_zero] using
        (show ContinuousAt (fun z' : ℝ => |z'-z|) z by fun_prop).continuousWithinAt.tendsto
    exact t.eventually (gt_mem_nhds dp)
  filter_upwards [self_mem_nhdsWithin,znear] with z' hz' close
  let D := fun l : ℝ => Y (z',l)-Y (z,l)-(Y (z',L)-Y (z,L))-c*(z'-z)*(l-L)
  have dD : HasDerivWithinAt D (V (z',L)-V (z,L)-c*(z'-z)) J L := by
    simpa only [D,mul_one] using (((ls z' hz' L hl).fun_sub (ls z hz L hl)).sub_const (Y (z',L)-Y (z,L))).fun_sub
      (((hasDerivAt_id' L).sub_const L).const_mul (c*(z'-z))).hasDerivWithinAt
  have d0 : D L = 0 := by simp [D]
  have nb : (𝓝[J \ {L}] L).NeBot := accPt_principal_iff_nhdsWithin.mp
    ((uniqueDiffOn_Icc width L hl).accPt)
  have lnear : ∀ᶠ l in 𝓝[J \ {L}] L, |l-L| < δ := by
    have t : Tendsto (fun l : ℝ => |l-L|) (𝓝[J \ {L}] L) (𝓝 0) := by
      simpa only [sub_self,abs_zero] using
        (show ContinuousAt (fun l : ℝ => |l-L|) L by fun_prop).continuousWithinAt.tendsto
    exact t.eventually (gt_mem_nhds dp)
  have limit := (hasDerivWithinAt_iff_tendsto_slope.mp dD).abs
  have err : |V (z',L)-V (z,L)-c*(z'-z)| ≤ ε*|z'-z| := by
    apply le_of_tendsto limit
    filter_upwards [self_mem_nhdsWithin,lnear] with l hsl ln
    have hL : l ∈ J := hsl.1
    have nL : l ≠ L := by simpa using hsl.2
    let IZ := uIcc z z'
    let IL := uIcc L l
    have zsub : IZ ⊆ I := uIcc_subset_Icc hz hz'
    have lsub : IL ⊆ J := uIcc_subset_Icc hl hL
    have small (s : ℝ) (hs : s ∈ IZ) (t : ℝ) (ht : t ∈ IL) :
        |R (s,t)-c| ≤ ε := by
      have dist : dist ((s,t):P) (z,L) < δ := by
        rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]
        exact ⟨(abs_sub_left_of_mem_uIcc hs).trans_lt close,(abs_sub_left_of_mem_uIcc ht).trans_lt ln⟩
      simpa only [Real.dist_eq,c] using (near (x := (s,t)) ⟨zsub hs,lsub ht⟩ dist).le
    have qdiff (s : ℝ) (hs : s ∈ IZ) :
        |Q (s,l)-Q (s,L)-c*(l-L)| ≤ ε*|l-L| := by
      let f := fun t : ℝ => Q (s,t)-c*t
      have hder (t : ℝ) (ht : t ∈ IL) : HasDerivWithinAt f (R (s,t)-c) IL t := by
        simpa only [f,mul_one] using (((mixed s (zsub hs) t (lsub ht)).fun_sub (((hasDerivAt_id' t).const_mul c).hasDerivWithinAt))).mono lsub
      have b := (convex_uIcc L l).norm_image_sub_le_of_norm_hasDerivWithin_le
        hder (fun t ht => small s hs t ht) left_mem_uIcc right_mem_uIcc
      have eq : f l-f L = Q (s,l)-Q (s,L)-c*(l-L) := by dsimp [f]; ring
      rwa [eq] at b
    let f := fun s : ℝ => Y (s,l)-Y (s,L)-c*(l-L)*s
    have hder (s : ℝ) (hs : s ∈ IZ) : HasDerivWithinAt f (Q (s,l)-Q (s,L)-c*(l-L)) IZ s := by
      simpa only [f,mul_one] using ((((xs s (zsub hs) l hL).fun_sub (xs s (zsub hs) L hl)).fun_sub
        (((hasDerivAt_id' s).const_mul (c*(l-L))).hasDerivWithinAt))).mono zsub
    have e := (convex_uIcc z z').norm_image_sub_le_of_norm_hasDerivWithin_le
      hder qdiff left_mem_uIcc right_mem_uIcc
    have eq : f z'-f z = D l := by dsimp [f,D]; ring
    rw [eq] at e
    rw [slope_def_field,d0,sub_zero,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr nL))]
    exact e.trans_eq (by rw [Real.norm_eq_abs]; ring)
  simpa only [Real.norm_eq_abs,smul_eq_mul,c,mul_comm (R (z,L))] using err

end
end RKPilot.SmallStep.CompactFold.FlowLimit
