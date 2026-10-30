module

public import SFLean.Full.Torus.SamplingNodes
public import SFLean.Full.Defs.Paths.LiftNodes
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.LTX063
open SFLean.Full.Defs.Paths SFLean.Full.Torus

def projectPath (p : SlabParams) (z : C(Time, R3)) : RowPath p :=
  ⟨fun t => project (side p) (z t), by unfold project; fun_prop⟩

theorem projectPath_measurable (p : SlabParams) : Measurable (projectPath p) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun x : C(Time, R3) × Time => project (side p) (x.1 x.2))
  unfold project
  fun_prop

theorem projectPath_surjective (p : SlabParams) : Function.Surjective (projectPath p) := by
  intro ω
  obtain ⟨z, hz⟩ := lift_exists (side p) ω
  exact ⟨z, by ext t c; exact hz t c⟩

theorem lift_isLift (p : SlabParams) (ω : RowPath p) : isLift (side p) ω (lift p ω) :=
  Classical.epsilon_spec (lift_exists (side p) ω)

theorem lift_sub_eq (p : SlabParams) (ω : RowPath p) (z : C(Time, R3))
    (hz : isLift (side p) ω z) (s t : Time) :
    lift p ω s - lift p ω t = z s - z t := by
  let : Fact (0 < (side p).val) := ⟨(side p).property⟩
  ext c
  have hc (u : Time) :
      ((lift p ω u c - z u c : ℝ) : AddCircle (side p).val) = 0 := by
    rw [AddCircle.coe_sub, lift_isLift p ω u c, hz u c, sub_self]
  have hh := (AddCircle.isCoveringMap_coe (side p).val).const_of_comp
    (show Continuous (fun u : Time => lift p ω u c - z u c) by fun_prop)
    (fun u v => (hc u).trans (hc v).symm) s t
  change lift p ω s c - lift p ω t c = z s c - z t c
  linarith

def euclideanDiameter (A : Set Time) (z : C(Time, R3)) : ℝ :=
  sSup {d | ∃ s ∈ A, ∃ t ∈ A, d = ‖z s - z t‖}

theorem euclideanDiameter_bdd (A : Set Time) (z : C(Time, R3)) :
    BddAbove {d : ℝ | ∃ s ∈ A, ∃ t ∈ A, d = ‖z s - z t‖} := by
  refine ⟨2 * ‖z‖, ?_⟩
  rintro d ⟨s, _, t, _, rfl⟩
  have hs := ContinuousMap.norm_coe_le_norm z s
  have ht := ContinuousMap.norm_coe_le_norm z t
  exact (norm_sub_le _ _).trans (by linarith)

theorem euclideanDiameter_measurable (A : Set Time) : Measurable (euclideanDiameter A) := by
  by_cases hA : A.Nonempty
  · apply measurable_of_Iic
    intro c
    have he : euclideanDiameter A ⁻¹' Iic c =
        ⋂ s ∈ A, ⋂ t ∈ A, {z : C(Time, R3) | ‖z s - z t‖ ≤ c} := by
      ext z
      simp only [mem_preimage, mem_Iic, mem_iInter, mem_setOf_eq]
      constructor
      · intro hz s hs t ht
        exact (le_csSup (euclideanDiameter_bdd A z) ⟨s, hs, t, ht, rfl⟩).trans hz
      · intro hz
        apply csSup_le
        · obtain ⟨s, hs⟩ := hA
          exact ⟨0, s, hs, s, hs, by simp⟩
        · rintro d ⟨s, hs, t, ht, rfl⟩
          exact hz s hs t ht
    rw [he]
    apply IsClosed.measurableSet
    apply isClosed_iInter
    intro s
    apply isClosed_iInter
    intro _
    apply isClosed_iInter
    intro t
    apply isClosed_iInter
    intro _
    exact isClosed_le (by fun_prop) continuous_const
  · have he : A = ∅ := not_nonempty_iff_eq_empty.mp hA
    subst A
    change Measurable (fun z : C(Time, R3) =>
      sSup {d | ∃ s ∈ (∅ : Set Time), ∃ t ∈ (∅ : Set Time), d = ‖z s - z t‖})
    simp only [mem_empty_iff_false, false_and, exists_false]
    exact measurable_const

theorem diameterOn_project (p : SlabParams) (A : Set Time) (z : C(Time, R3)) :
    diameterOn p (projectPath p z) A = euclideanDiameter A z := by
  unfold diameterOn euclideanDiameter
  congr 1
  ext d
  simp only [mem_setOf_eq]
  constructor <;> rintro ⟨s, hs, t, ht, hd⟩
  · exact ⟨s, hs, t, ht, hd.trans (congrArg norm
      (lift_sub_eq p (projectPath p z) z (fun _ _ => rfl) s t))⟩
  · exact ⟨s, hs, t, ht, hd.trans (congrArg norm
      (lift_sub_eq p (projectPath p z) z (fun _ _ => rfl) s t)).symm⟩

theorem diameterOn_measurable (p : SlabParams) (A : Set Time) :
    Measurable (fun ω => diameterOn p ω A) := by
  apply ((projectPath_measurable p).measurable_comp_iff_of_surjective
    (projectPath_surjective p)).mp
  simpa only [Function.comp_def, diameterOn_project] using euclideanDiameter_measurable A

theorem lift_ball_measurable (p : SlabParams) (A : Set Time) (t : Time) (R : ℝ) :
    MeasurableSet {ω : RowPath p | ∀ s ∈ A, ‖lift p ω s - lift p ω t‖ ≤ R} := by
  apply ((projectPath_measurable p).measurableSet_preimage_iff_of_surjective
    (projectPath_surjective p)).mp
  have he : (projectPath p) ⁻¹'
      {ω | ∀ s ∈ A, ‖lift p ω s - lift p ω t‖ ≤ R} =
      ⋂ s ∈ A, {z : C(Time, R3) | ‖z s - z t‖ ≤ R} := by
    ext z
    simp only [mem_preimage, mem_setOf_eq, mem_iInter,
      lift_sub_eq p (projectPath p z) z (fun _ _ => rfl)]
  rw [he]
  apply IsClosed.measurableSet
  apply isClosed_iInter
  intro s
  apply isClosed_iInter
  intro _
  exact isClosed_le (by fun_prop) continuous_const

theorem oscillation_measurable (p : SlabParams) (k : ℕ) :
    Measurable (fun ω => oscillation p ω k) :=
  (diameterOn_measurable p (meshWindow p k)).div_const _

theorem mesh_bound_measurable (p : SlabParams) (K : Finset ℕ) :
    MeasurableSet {ω : RowPath p | ∀ k ∈ K, oscillation p ω k ≤ D p ^ (1/12 : ℝ)} := by
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter (fun k => MeasurableSet.iInter (fun _ =>
    measurableSet_le (oscillation_measurable p k) measurable_const))

theorem mesh_average_measurable (p : SlabParams) (K : Finset ℕ) (n C : ℝ) :
    MeasurableSet {ω : RowPath p | (∑ k ∈ K, (1 + oscillation p ω k)^3) / n ≤ C} := by
  apply measurableSet_le _ measurable_const
  apply Measurable.div_const
  exact Finset.measurable_sum K (fun k _ =>
    (measurable_const.add (oscillation_measurable p k)).pow_const 3)

theorem halfMinus_measurable (p : SlabParams) :
    MeasurableSet {z : Torus (side p) × RowPath p | halfMinus p z.1 z.2} := by
  change MeasurableSet (_ ∩ (_ ∩ (_ ∩ (_ ∩ _))))
  refine (measurableSet_eq_fun (by fun_prop) measurable_fst).inter ?_
  refine ((lift_ball_measurable p {s | s.val ≤ 1/2} zeroTime 20).preimage
    measurable_snd).inter ?_
  refine ((mesh_bound_measurable p (Finset.range (mt p))).preimage measurable_snd).inter ?_
  exact ((mesh_average_measurable p (Finset.range (mt p)) (mt p) (2*p.sc.Creg)).preimage
    measurable_snd).inter (measurableSet_le
      ((diameterOn_measurable p (firstWindow p)).comp measurable_snd) measurable_const)

theorem halfPlus_measurable (p : SlabParams) :
    MeasurableSet {z : Torus (side p) × RowPath p | halfPlus p z.1 z.2} := by
  change MeasurableSet (_ ∩ (_ ∩ (_ ∩ (_ ∩ _))))
  refine (measurableSet_eq_fun (by fun_prop) measurable_fst).inter ?_
  refine ((lift_ball_measurable p {s | 1/2 ≤ s.val} oneTime 20).preimage
    measurable_snd).inter ?_
  refine ((mesh_bound_measurable p (Finset.Ico (mt p) (2*mt p))).preimage
    measurable_snd).inter ?_
  exact ((mesh_average_measurable p (Finset.Ico (mt p) (2*mt p)) (mt p)
    (2*p.sc.Creg)).preimage measurable_snd).inter (measurableSet_le
      ((diameterOn_measurable p (lastWindow p)).comp measurable_snd) measurable_const)

theorem pathOf_measurable (p : SlabParams) (i : Row p) : Measurable (fun s => pathOf p s i) := by
  have hm : Measurable (fun x : ConfigurationPath p.N (side p) =>
      particlePath p.N (side p) x i) := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun x : ConfigurationPath p.N (side p) × Time => x.1 x.2 i)
    fun_prop
  exact hm.comp measurable_snd.snd

end SFLean.Full.W.LTX063
