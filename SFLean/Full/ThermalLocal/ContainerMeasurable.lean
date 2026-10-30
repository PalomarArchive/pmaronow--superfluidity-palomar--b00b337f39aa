module

public import SFLean.Full.ThermalLocal.ContainerNodes
public import SFLean.Full.ThermalLocal.Easy
public import SFLean.Full.ThermalLocal.TrialFacts

@[expose] public section

/-! Borel measurability of all Euclidean certificate tests. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SFLean.Full.ThermalLocal
open SFLean.Full.Defs.Paths

theorem containerParticlePath_continuous {N : ℕ} (i : Fin N) :
    Continuous (fun x : ContainerPath N => containerParticlePath N x i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time => p.1 p.2 i)
  fun_prop

theorem container_cell_measurable (c : R3) : MeasurableSet (containerCell c) := by
  simp only [containerCell, Set.ofPred_forall]
  exact MeasurableSet.iInter (fun j =>
    measurableSet_Ico.preimage ((by fun_prop : Continuous (fun u : R3 => u j-c j)).measurable))

theorem container_starts_count_measurable {N : ℕ} (c : R3) :
    Measurable (fun X : Start N => ((containerStarts c X).card : ℝ)) := by
  classical
  simp only [containerStarts, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.measurable_fun_sum _ (fun i _ => measurable_const.ite
    ((container_cell_measurable c).preimage (measurable_pi_apply i)) measurable_const)

theorem container_close_count_measurable {N : ℕ} (s : ℝ) (c : R3) :
    Measurable (fun X : Start N => ((containerCloseLabels s c X).card : ℝ)) := by
  classical
  simp only [containerCloseLabels, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.measurable_fun_sum
  intro i _
  apply measurable_const.ite _ measurable_const
  apply MeasurableSet.inter
  · exact (isClosed_le (by fun_prop : Continuous (fun X : Start N => ‖X i-c‖)) continuous_const).measurableSet
  · have hd (j : Fin N) : MeasurableSet {X : Start N | ‖X i-X j‖ ≤ s} :=
      (isClosed_le (by fun_prop) continuous_const).measurableSet
    have hm : MeasurableSet (⋃ j : Fin N, ⋃ _ : j ≠ i, {X : Start N | ‖X i-X j‖ ≤ s}) :=
      MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun _ => hd j))
    have he : (fun X : Start N => ∃ j, j ≠ i ∧ ‖X i-X j‖ ≤ s) =
        ⋃ j : Fin N, ⋃ _ : j ≠ i, {X : Start N | ‖X i-X j‖ ≤ s} := by
      funext X
      apply propext
      constructor
      · rintro ⟨j,hji,hj⟩
        exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hji,hj⟩⟩
      · intro h
        obtain ⟨j,hj⟩ := mem_iUnion.mp h
        obtain ⟨hji,hj⟩ := mem_iUnion.mp hj
        exact ⟨j,hji,hj⟩
    rw [he]
    exact hm

theorem container_visits_closed {N : ℕ} (c : R3) (i : Fin N) :
    IsClosed {x : ContainerPath N | containerVisits c i x} := by
  have hcont : Continuous (fun p : ContainerPath N × Time => ‖p.1 p.2 i-c‖) := by fun_prop
  have hc := isClosedMap_fst_of_compactSpace
    {p : ContainerPath N × Time | ‖p.1 p.2 i-c‖ ≤ 12} (isClosed_le hcont continuous_const)
  have he : {x : ContainerPath N | containerVisits c i x} =
      Prod.fst '' {p : ContainerPath N × Time | ‖p.1 p.2 i-c‖ ≤ 12} := by
    ext x
    constructor
    · rintro ⟨s,hs⟩
      exact ⟨(x,s),hs,rfl⟩
    · rintro ⟨⟨x',s⟩,hs,rfl⟩
      exact ⟨s,hs⟩
  rw [he]
  exact hc

theorem container_visitors_count_measurable {N : ℕ} (c : R3) :
    Measurable (fun x : ContainerPath N => ((containerVisitors c x).card : ℝ)) := by
  classical
  simp only [containerVisitors, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.measurable_fun_sum _ (fun i _ => measurable_const.ite
    (container_visits_closed c i).measurableSet measurable_const)

theorem container_long_count_measurable {N : ℕ} (c : R3) :
    Measurable (fun x : ContainerPath N => ((containerLongVisitors c x).card : ℝ)) := by
  classical
  simp only [containerLongVisitors, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.measurable_fun_sum
  intro i _
  exact measurable_const.ite ((container_visits_closed c i).measurableSet.inter
    (measurableSet_lt measurable_const ((euclideanDiameter_continuous zeroTime oneTime).comp
      (containerParticlePath_continuous i)).measurable)) measurable_const

theorem container_measurable : ContainerMeasurableStatement := by
  intro N p v
  have he0 : Measurable (fun x : ContainerPath N => x zeroTime) := ContinuousMap.measurable_eval zeroTime
  have he1 : Measurable (fun x : ContainerPath N => x oneTime) := ContinuousMap.measurable_eval oneTime
  have hr (i : Fin N) : MeasurableSet {x : ContainerPath N | regularLift p (containerParticlePath N x i)} :=
    (regularLift_closed p).measurableSet.preimage (containerParticlePath_continuous i).measurable
  constructor
  · have hl : MeasurableSet {x : ContainerPath N |
        p.ell*p.D ≤ ((containerStarts (integerCenter v) (x zeroTime)).card : ℝ)} :=
      measurableSet_le measurable_const ((container_starts_count_measurable _).comp he0)
    have hy : MeasurableSet {x : ContainerPath N |
        ((containerCloseLabels (closeScale p) (integerCenter v) (x zeroTime)).card : ℝ) < p.theta*p.D} :=
      measurableSet_lt ((container_close_count_measurable _ _).comp he0) measurable_const
    have hz : MeasurableSet {x : ContainerPath N |
        ((containerCloseLabels (closeScale p) (integerCenter v) (x oneTime)).card : ℝ) < p.theta*p.D} :=
      measurableSet_lt ((container_close_count_measurable _ _).comp he1) measurable_const
    have hv : MeasurableSet {x : ContainerPath N |
        ((containerVisitors (integerCenter v) x).card : ℝ) ≤ p.H*p.D} :=
      measurableSet_le (container_visitors_count_measurable _) measurable_const
    have ht : MeasurableSet {x : ContainerPath N |
        ((containerLongVisitors (integerCenter v) x).card : ℝ) < p.theta*p.D} :=
      measurableSet_lt (container_long_count_measurable _) measurable_const
    have hall : MeasurableSet {x : ContainerPath N | ∀ i,
        containerVisits (integerCenter v) i x → regularLift p (containerParticlePath N x i)} := by
      simp only [Set.ofPred_forall]
      apply MeasurableSet.iInter
      intro i
      have h := ((container_visits_closed (integerCenter v) i).measurableSet.compl.union (hr i))
      convert h using 1
      ext x
      simp only [mem_union, mem_compl_iff, mem_ofPred_eq, imp_iff_not_or]
    exact hl.inter (hy.inter (hz.inter (hv.inter (hall.inter ht))))
  · intro i
    have hy : MeasurableSet {x : ContainerPath N | x zeroTime i ∈ containerCell (integerCenter v)} :=
      (container_cell_measurable _).preimage ((measurable_pi_apply i).comp he0)
    have hz : MeasurableSet {x : ContainerPath N | ‖x oneTime i-integerCenter v‖ ≤ 3} :=
      (isClosed_le (by fun_prop) continuous_const).measurableSet
    have hs : MeasurableSet {x : ContainerPath N | ∀ j, j ≠ i →
        closeScale p < ‖x zeroTime i-x zeroTime j‖ ∧ closeScale p < ‖x oneTime i-x oneTime j‖} := by
      simp only [Set.ofPred_forall]
      apply MeasurableSet.iInter
      intro j
      apply MeasurableSet.iInter
      intro _
      have h0 : MeasurableSet {x : ContainerPath N | closeScale p < ‖x zeroTime i-x zeroTime j‖} :=
        (isOpen_lt continuous_const (by fun_prop)).measurableSet
      have h1 : MeasurableSet {x : ContainerPath N | closeScale p < ‖x oneTime i-x oneTime j‖} :=
        (isOpen_lt continuous_const (by fun_prop)).measurableSet
      exact h0.inter h1
    have hc : IsClosed {x : ContainerPath N | ∀ s : Time, ‖x s i-integerCenter v‖ ≤ 10} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter (fun s => isClosed_le (by fun_prop) continuous_const)
    exact hy.inter (hz.inter (hs.inter ((hr i).inter hc.measurableSet)))

end SFLean.Full.ThermalLocal
