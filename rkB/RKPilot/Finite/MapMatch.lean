module
public import RKPilot.Finite.MapComparison
public import RKPilot.Finite.FlowRealization

/-! The original RK matching parameter, defined by equality of the two physical first-hit heights. -/
@[expose] public section
namespace RKPilot.Physical.Finite
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

structure Model (T : Method) (y k : ℝ) : Prop where
  tables : ∀ w, RK.Table w T
  arg : y ∈ yRange
  step : k ∈ stepRange

variable {T : Method} {q d t y k L p p' : ℝ}

namespace Model
variable (M : Model T y k)

theorem lifted (hq : q ∈ qRange) (hd : d ∈ dRange) (ht : t ∈ tRange) (hy : y ∈ yRange)
    (hk : k ∈ stepRange) : Model (lift q d t) y k :=
  ⟨fun w => .lifted w hq hd ht,hy,hk⟩

def setup (w : Wing) : Circle.Setup where
  w := w
  T := T
  η := eta y
  k := k
  tab := M.tables w
  slow := slow_mem M.arg
  slow_lt := (RK.slow_strict M.arg).2
  step := M.step

def split (p : ℝ) := (M.setup .repelling).terminal p - (M.setup .attracting).terminal p
def heights (w : Wing) (L : ℝ) := (M.setup w).mapHeight (cp*L)

theorem reading (w : Wing) (h : capture y L) (V : ℝ) :
    mapReading T w (eta y) (attack (eta y) L) k V ↔ V = M.heights w L := by
  rw [← (capture_in_attack_box M.arg h).2]
  exact (M.setup w).reading_iff (attack_mem M.arg h) V

theorem units (h : L ∈ window y) :
    heightSplit M.heights L = eta y*M.split (cp*L)/attack (eta y) L := by
  rw [← (capture_in_attack_box M.arg (capture_iff.mpr h)).2]
  unfold heightSplit heights Circle.Setup.mapHeight physicalV split
  change (prey u+eta y*(M.setup .repelling).terminal (cp*L))/chartAttack (eta y) (cp*L) -
    (prey u+eta y*(M.setup .attracting).terminal (cp*L))/chartAttack (eta y) (cp*L) = _
  ring

theorem match_iff : mapMatch T y k L ↔ L ∈ window y ∧ M.split (cp*L) = 0 := by
  have e (h : L ∈ window y) :
      M.split (cp*L) = 0 ↔ M.heights .repelling L = M.heights .attracting L := by
    rw [← sub_eq_zero (a := M.heights .repelling L) (b := M.heights .attracting L)]
    change M.split (cp*L) = 0 ↔ heightSplit M.heights L = 0
    rw [M.units h,div_eq_zero_iff,mul_eq_zero]
    simp [(slow_pos (slow_mem M.arg)).ne',(Section.positive_attack M.arg h).ne']
  constructor
  · rintro ⟨h,V,hr,ha⟩
    have a := capture_iff.mp h
    exact ⟨a,(e a).mpr (((M.reading _ h V).mp hr).symm.trans ((M.reading _ h V).mp ha))⟩
  · rintro ⟨h,hs⟩
    have a := capture_iff.mpr h
    exact ⟨a,_,(M.reading _ a _).mpr rfl,(M.reading _ a _).mpr ((e h).mp hs)⟩

theorem continuous : ContinuousOn M.split pBox :=
  (M.setup .repelling).terminal_cont.sub (M.setup .attracting).terminal_cont

theorem compare (h : p ∈ pBox) (h' : p' ∈ pBox) (lt : p < p') :
    M.split p' - M.split p ≤ -(1/10)*eta y*(p'-p) := by
  have a := (M.setup .repelling).terminal_increasing h h' lt
  have b := (M.setup .attracting).terminal_increasing h h' lt
  simp only [setup,Wing.sign] at a b
  unfold split setup
  linarith only [a,b]

theorem anti : StrictAntiOn M.split pBox := by
  intro p h p' h' lt
  have c := mul_pos (slow_pos (slow_mem M.arg)) (sub_pos.mpr lt)
  linarith only [M.compare h h' lt,c]

theorem lower (hp : p ∈ pBox) (h : p ≤ pCenter-1/2000) : 0 < M.split p := by
  have a := (M.setup .repelling).terminal_face hp 1 (by norm_num)
    (by simp only [setup,Wing.sign]; linarith)
  have b := (M.setup .attracting).terminal_face hp (-1) (by norm_num)
    (by simp only [setup,Wing.sign]; linarith)
  simp only [setup] at a b
  unfold split setup
  linarith only [a,b]

theorem upper (hp : p ∈ pBox) (h : pCenter+1/2000 ≤ p) : M.split p < 0 := by
  have a := (M.setup .repelling).terminal_face hp (-1) (by norm_num)
    (by simp only [setup,Wing.sign]; linarith)
  have b := (M.setup .attracting).terminal_face hp 1 (by norm_num)
    (by simp only [setup,Wing.sign]; linarith)
  simp only [setup] at a b
  unfold split setup
  linarith only [a,b]

theorem left : 0 < M.split (cp*(3/8-radius y)) :=
  M.lower (capture_map M.arg (left_mem_Icc.mpr (window_order M.arg))) (window_faces M.arg).1
theorem right : M.split (cp*(3/8+radius y)) < 0 :=
  M.upper (capture_map M.arg (right_mem_Icc.mpr (window_order M.arg))) (window_faces M.arg).2

include M in
theorem root : ∃! L, mapMatch T y k L := by
  have c : ContinuousOn (fun L => M.split (cp*L)) (window y) :=
    M.continuous.comp (by fun_prop) (capture_map M.arg)
  obtain ⟨l,h,e⟩ := intermediate_value_Ioo' (window_order M.arg) c
    (show 0 ∈ Ioo (M.split (cp*(3/8+radius y))) (M.split (cp*(3/8-radius y))) from
      ⟨M.right,M.left⟩)
  have g := Ioo_subset_Icc_self h
  refine ⟨l,M.match_iff.mpr ⟨g,e⟩,fun x hx => ?_⟩
  obtain ⟨f,eq⟩ := M.match_iff.mp hx
  exact mul_left_cancel₀ scale_pos.ne' (M.anti.injOn (capture_map M.arg f) (capture_map M.arg g)
    (eq.trans e.symm))

include M in
theorem selected : mapMatch T y k (Lh T y k) := Classical.epsilon_spec M.root.exists

theorem selected_zero : M.split (cp*Lh T y k) = 0 := (M.match_iff.mp M.selected).2

include M in
theorem interior : Lh T y k ∈ Ioo (3/8-radius y) (3/8+radius y) := by
  obtain ⟨h,e⟩ := M.match_iff.mp M.selected
  exact ⟨lt_of_le_of_ne h.1 (fun eq => M.left.ne
    (e.symm.trans (congrArg (fun x => M.split (cp*x)) eq.symm))),
    lt_of_le_of_ne h.2 (fun eq => M.right.ne
      ((congrArg (fun x => M.split (cp*x)) eq.symm).trans e))⟩

end Model

/-- Every unscaled physical reading in the frozen quantifiers is unique. -/
theorem map_reading_unique (w : Wing) (hq : q ∈ qRange) (hd : d ∈ dRange) (ht : t ∈ tRange)
    (hy : y ∈ yRange) (hk : k ∈ stepRange) (hl : capture y L) :
    ∃! V, mapReading (lift q d t) w (eta y) (attack (eta y) L) k V := by
  have e := (Model.lifted hq hd ht hy hk).reading w hl
  exact ⟨_,(e _).mpr rfl,fun v => (e v).mp⟩

/-- The match is unique for the original field, the two orientations, the
specified lift and every positive step through the closed upper face. -/
theorem map_match_unique (hq : q ∈ qRange) (hd : d ∈ dRange) (ht : t ∈ tRange)
    (hy : y ∈ yRange) (hk : k ∈ stepRange) : ∃! L, mapMatch (lift q d t) y k L :=
  (Model.lifted hq hd ht hy hk).root

theorem physical_difference (hq : q ∈ qRange) (hd : d ∈ dRange) (ht : t ∈ tRange)
    (hy : y ∈ yRange) (hk : k ∈ stepRange) :
    ∀ f m, flowMatch y f → mapMatch (lift q d t) y k m →
      displacement (lift q d t) y k = attack (eta y) m - attack (eta y) f :=
  (selected_attacks (flow_realization _ hy).1 (map_match_unique hq hd ht hy hk)).2.2

end
end RKPilot.Physical.Finite
