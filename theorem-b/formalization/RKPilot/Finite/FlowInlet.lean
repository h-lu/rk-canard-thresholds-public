module
public import RKPilot.Finite.TurnEquation

/-! Relate the periodic height to the frozen completion, including both tangents at the circle seam. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

variable {w : Wing} {x η p z : ℝ} {v : ℝ → ℝ}

theorem periodic_phase (hv : Function.Periodic v 2) (x : ℝ) : v (phase x) = v x := by
  unfold phase
  rw [mul_comm,← zsmul_eq_mul]
  exact hv.sub_zsmul_eq _

theorem end_rate (w : Wing) (η p z : ℝ) :
    turnRate w η p 1 z = turnRate w η p (-1) z := by
  have h := weight_off (x:=1) (Or.inr (by norm_num))
  have h' := weight_off (x:=-1) (Or.inl (by norm_num))
  simp [turnRate,vertical_eq,base,active,unused,h,h']

theorem seam {G : ℝ → ℝ → ℝ} (hv : Solves (-1) 1 G v) (per : v (-1) = v 1)
    (endpt : ∀ z, G 1 z = G (-1) z) (x : ℝ) :
    HasDerivAt (fun t => v (phase t)) (G (phase x) (v (phase x))) x := by
  let f := fun t => v (phase t)
  have periodic : Function.Periodic f 2 := fun t => by simp only [f,phase_two]
  have agree (t) (ht : t ∈ fullTurn) : f t = v t := by
    rcases ht.2.eq_or_lt with h | h
    · subst t
      have e : phase 1 = -1 := by norm_num [phase]
      exact (congrArg v e).trans per
    · exact congrArg v (phase_on ⟨ht.1,h⟩)
  have df (t) (ht : t ∈ fullTurn) : HasDerivWithinAt f (G t (v t)) fullTurn t :=
    (hv t ht).congr agree (agree t ht)
  have atStart : HasDerivAt f (G (-1) (v (-1))) (-1) := by
    have hr : HasDerivWithinAt f (G (-1) (v (-1))) (Ici (-1)) (-1) :=
      (df _ (by constructor <;> norm_num)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE (by norm_num : (-1:ℝ) < 1))
    have ha : (-1:ℝ)+2 ∈ fullTurn := by constructor <;> norm_num
    have hshift : MapsTo (fun t : ℝ => t + 2) (Icc (-2:ℝ) (-1)) fullTurn :=
      fun _ ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have dl := (df _ ha).comp (-1) ((hasDerivAt_id' (-1:ℝ)).add_const 2).hasDerivWithinAt hshift
    have hl : HasDerivWithinAt f (G (-1) (v (-1))) (Iic (-1)) (-1) := by
      have eq : f ∘ (fun t => t + 2) = f := funext periodic
      rw [eq,show (-1:ℝ)+2=1 by norm_num,mul_one,endpt,← per] at dl
      exact dl.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by norm_num : (-2:ℝ) < -1))
    exact (hl.union hr).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  have d : HasDerivAt f (G (phase x) (v (phase x))) (phase x) := by
    rcases (phase_in x).1.eq_or_lt with hh | hh
    · rw [← hh]; exact atStart
    · exact (df _ (Ico_subset_Icc_self (phase_in x))).hasDerivAt (Icc_mem_nhds hh (phase_in x).2)
  let s := 2*(⌊(x+1)/2⌋:ℝ)
  have eq : f ∘ (fun t => t-s) = f := by
    ext t
    change f (t-2*(⌊(x+1)/2⌋:ℝ)) = f t
    rw [mul_comm,← zsmul_eq_mul]
    exact periodic.sub_zsmul_eq _
  have d' : HasDerivAt f (G (phase x) (v (phase x))) ((fun t => t-s) x) := d
  have hh := d'.comp x ((hasDerivAt_id' x).sub_const s)
  rw [eq,mul_one] at hh
  exact hh

/-- The affine rescaling is applied to the velocity as well as to the graph. -/
theorem chart_velocity (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) (x v : ℝ) :
    (completedField w η (chartAttack η p) (x,v)).1 =
      η * base w (phase x) (chartAttack η p * v) ∧
    chartAttack η p * (completedField w η (chartAttack η p) (x,v)).2 =
      vertical w η p (phase x) (chartAttack η p * v) := by
  have ha := a_pos he hp
  rw [vertical_eq]
  by_cases h : phase x ∈ ramp
  · have hx := localX_eq h
    have ht := tilt_eq w η p (phase x) (source_pos w h)
    have hh : w.sign * (u-sourceU w (phase x)) = -distU (phase x) := by
      rw [source_eq,sub_add_cancel_left,mul_neg,← mul_assoc,sign_sq,one_mul]
    simp only [completedField,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      inwardField,chi_eq,base,active,unused,hx]
    constructor
    · ring
    · unfold rawNumer
      have id : response (sourceU w (phase x)) * (tilt w η p (phase x) *
          (prey (sourceU w (phase x)) + η * (chartAttack η p * v)) -
            2 * distU (phase x) * (chartAttack η p * v)) =
          w.sign * (chartAttack η p * response (sourceU w (phase x))-m) *
            (prey (sourceU w (phase x))+η * (chartAttack η p * v)) +
          2 * (w.sign * (u-sourceU w (phase x))) * response (sourceU w (phase x)) *
            (chartAttack η p*v) := by rw [mul_sub,← mul_assoc,ht,hh]; ring
      rw [id]
      field_simp
      ring
  · have off : weight (phase x) = 0 := weight_off (by
      by_cases h' : phase x ≤ -63/100
      · exact Or.inl h'
      · exact Or.inr (le_of_not_gt (fun hl => h ⟨(not_le.mp h').le,hl.le⟩)))
    simp only [completedField,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      chi_eq,base,active,unused,off,zero_mul,zero_div]
    constructor <;> ring

theorem turn_at_phase (w : Wing) (η p z : ℝ) (hx : x ∈ fullTurn) :
    turnRate w η p (phase x) z = turnRate w η p x z := by
  rcases hx.2.eq_or_lt with eq | lt
  · subst x
    rw [show phase 1 = -1 by norm_num [phase],end_rate]
  · rw [phase_on ⟨hx.1,lt⟩]

theorem flow_inlet_arc (he : η ∈ slowBox) (hp : p ∈ pBox)
    (hv : flowInlet w η (chartAttack η p) v) :
    InletArc w η p (fun x => chartAttack η p * v x) := by
  refine ⟨?_,(fun x _ => strip_to_band he hp (hv.1.2.2 x)),?_⟩
  · intro x hx
    have hd := (hv.2 x).1.const_mul (chartAttack η p)
    rw [← turn_at_phase w η p _ hx,turnRate,← (chart_velocity w he hp x _).1,
      ← (chart_velocity w he hp x _).2,mul_div_assoc]
    exact hd.hasDerivWithinAt
  · simpa only [show (-1:ℝ)+2=1 by norm_num] using
      congrArg (fun t => chartAttack η p * t) (hv.1.1 (-1)).symm

def flowGraph (w : Wing) (η p x : ℝ) := incident w η p (phase x) / chartAttack η p

theorem flow_graph (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) :
    flowInlet w η (chartAttack η p) (flowGraph w η p) := by
  obtain ⟨hv,hb⟩ := incident_spec w he hp
  have ha := a_pos he hp
  have der (x : ℝ) := (seam hv.sol hv.periodic (end_rate w η p) x).div_const (chartAttack η p)
  refine ⟨⟨fun x => by simp only [flowGraph,phase_two],continuous_iff_continuousAt.2
    (fun x => (der x).continuousAt),fun x => inside_to_strip he hp (hb (Ico_subset_Icc_self
      (phase_in x)))⟩,fun x => ?_⟩
  have h := chart_velocity w he hp x (flowGraph w η p x)
  have eq : chartAttack η p * flowGraph w η p x = incident w η p (phase x) :=
    mul_div_cancel₀ _ ha.ne'
  rw [eq] at h
  have speed : 0 < η * base w (phase x) (incident w η p (phase x)) :=
    mul_pos (slow_pos he) (base_pos w _ (hv.maps (Ico_subset_Icc_self (phase_in x))))
  refine ⟨?_,h.1.symm ▸ speed⟩
  have eq' := der x
  rw [turnRate,← h.1,← h.2, mul_div_assoc,mul_div_cancel_left₀ _ ha.ne'] at eq'
  exact eq'

theorem flow_inlet_unique (w : Wing) (he : η ∈ slowBox) (hp : p ∈ pBox) :
    ∃! v, flowInlet w η (chartAttack η p) v := by
  refine ⟨_,flow_graph w he hp,fun v hv => ?_⟩
  have eq := (incident_spec w he hp).1.unique (flow_inlet_arc he hp hv) he hp
  funext t
  have hh : chartAttack η p * v (phase t) = incident w η p (phase t) :=
    eq (Ico_subset_Icc_self (phase_in t))
  rw [periodic_phase hv.1.1] at hh
  rw [flowGraph,← hh,mul_div_cancel_left₀ _ (a_pos he hp).ne']

end
end RKPilot.Physical.Finite
