module

public import SFLean.Full.ThermalLocal.Nodes
public import SFLean.Full.ThermalLocal.Correspondence

@[expose] public section

/-! Measurability, finite counting, monotonicity and nonempty constant ranges. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SFLean.Full.ThermalLocal
open SFLean.Full.Defs.Paths
attribute [local instance] Classical.propDecidable

theorem finiteCount_measurable {X : Type*} [MeasurableSpace X] {N : ℕ}
    (P : Fin N → X → Prop) (hP : ∀ i, MeasurableSet {x | P i x}) :
    Measurable (fun x => ((Finset.univ.filter (fun i => P i x)).card : ℝ)) := by
  classical
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.measurable_fun_sum _ (fun i _ => measurable_const.ite (hP i) measurable_const)

theorem visits_closed : VisitsClosedStatement := by
  intro N L c i
  exact OAI.HardSphere.pathVisitsBall_isClosed L 12 c i

theorem oneCurve_continuous (L : Length) : Continuous (oneCurve (L := L)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : C(Time, Torus L) × Time => fun _ : Fin 1 => p.1 p.2)
  fun_prop

theorem regular_measurable : RegularMeasurableStatement := by
  intro L p hp
  have he : {x : C(Time, Torus L) | regular L p x} =
      oneCurve ⁻¹' {x | OAI.HardSphere.PathCutoff.Regular (meshCount p) (radius p)
        (oscillationBound p) p.Creg (endpointTime p) (endpointScale p) x} := by
    ext x
    exact regular_correspondence L p hp x
  rw [he]
  exact (OAI.HardSphere.PathCutoff.regular_measurable (meshCount p) (radius p)
    (oscillationBound p) p.Creg (endpointTime p) (endpointScale p)).preimage
      (oneCurve_continuous L).measurable

theorem close_count_measurable : CloseCountMeasurableStatement := by
  intro N L s c
  simp only [closeLabels, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.measurable_fun_sum
  intro i _
  apply measurable_const.ite _ measurable_const
  apply MeasurableSet.inter
  · exact (isClosed_le (OAI.HardSphere.continuous_torusDistance L |>.comp
      (show Continuous (fun X : Configuration N L => (X i,c)) by fun_prop))
        continuous_const).measurableSet
  · have hd (j : Fin N) : MeasurableSet
        {X : Configuration N L | torusDistance L (X i) (X j) ≤ s} :=
      (isClosed_le (OAI.HardSphere.continuous_torusDistance L |>.comp
        (show Continuous (fun X : Configuration N L => (X i,X j)) by fun_prop))
          continuous_const).measurableSet
    have hm : MeasurableSet (⋃ j : Fin N, ⋃ _ : j ≠ i,
        {X : Configuration N L | torusDistance L (X i) (X j) ≤ s}) :=
      MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun _ => hd j))
    have he : (fun X : Configuration N L => ∃ j, j ≠ i ∧ torusDistance L (X i) (X j) ≤ s) =
        ⋃ j : Fin N, ⋃ _ : j ≠ i, {X : Configuration N L | torusDistance L (X i) (X j) ≤ s} := by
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

theorem starts_count_measurable {N : ℕ} (L : Length) (c : Torus L) :
    Measurable (fun X : Configuration N L => ((starts L c X).card : ℝ)) := by
  exact (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    (OAI.HardSphere.CellOrbital.centeredCount_measurable L c)

theorem visitors_count_measurable {N : ℕ} (L : Length) (c : Torus L) :
    Measurable (fun x : ConfigurationPath N L => ((visitors L c x).card : ℝ)) :=
  finiteCount_measurable _ (fun i => (visits_closed N L c i).measurableSet)

theorem long_visitors_count_measurable {N : ℕ} (L : Length) (c : Torus L)
    (hL : 2 < L.val) :
    Measurable (fun x : ConfigurationPath N L => ((longVisitors L c x).card : ℝ)) := by
  classical
  have he : (fun x : ConfigurationPath N L => ((longVisitors L c x).card : ℝ)) =
      fun x => ((OAI.HardSphere.Groups.longVisitors c x).card : ℝ) := by
    funext x
    rw [longVisitors_eq L c x hL]
  rw [he]
  simp only [OAI.HardSphere.Groups.longVisitors, Finset.card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.measurable_fun_sum
  intro i _
  apply measurable_const.ite _ measurable_const
  exact (visits_closed N L c i).measurableSet.inter
    (measurableSet_lt measurable_const
      ((OAI.HardSphere.PathCutoff.intervalDiameter_continuous L 0 1).comp
        (OAI.HardSphere.onePathAt_continuous i)).measurable)

theorem particlePath_continuous {N : ℕ} (L : Length) (i : Fin N) :
    Continuous (fun x : ConfigurationPath N L => particlePath N L x i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ConfigurationPath N L × Time => p.1 p.2 i)
  fun_prop

theorem certificate_measurable : CertificateMeasurableStatement := by
  intro N K L p hp v
  have he0 : Measurable (fun x : ConfigurationPath N L => x zeroTime) :=
    ContinuousMap.measurable_eval zeroTime
  have he1 : Measurable (fun x : ConfigurationPath N L => x oneTime) :=
    ContinuousMap.measurable_eval oneTime
  have hl : MeasurableSet {x : ConfigurationPath N L |
      p.ell*p.D ≤ ((starts L (cellCenter L v) (x zeroTime)).card : ℝ)} :=
    measurableSet_le measurable_const ((starts_count_measurable L (cellCenter L v)).comp he0)
  have hy : MeasurableSet {x : ConfigurationPath N L |
      ((closeLabels L (closeScale p) (cellCenter L v) (x zeroTime)).card : ℝ) < p.theta*p.D} := measurableSet_lt
    ((close_count_measurable N L (closeScale p) (cellCenter L v)).comp
      he0) measurable_const
  have hz : MeasurableSet {x : ConfigurationPath N L |
      ((closeLabels L (closeScale p) (cellCenter L v) (x oneTime)).card : ℝ) < p.theta*p.D} := measurableSet_lt
    ((close_count_measurable N L (closeScale p) (cellCenter L v)).comp
      he1) measurable_const
  have hv : MeasurableSet {x : ConfigurationPath N L |
      ((visitors L (cellCenter L v) x).card : ℝ) ≤ p.H*p.D} :=
    measurableSet_le (visitors_count_measurable (N := N) L (cellCenter L v)) measurable_const
  have ht : MeasurableSet {x : ConfigurationPath N L |
      ((longVisitors L (cellCenter L v) x).card : ℝ) < p.theta*p.D} := measurableSet_lt
    (long_visitors_count_measurable (N := N) L (cellCenter L v) hp.2.2.2.2.2.2.2) measurable_const
  have hr : MeasurableSet {x : ConfigurationPath N L |
      ∀ i, visits L (cellCenter L v) i x → regular L p (particlePath N L x i)} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    have he : {x : ConfigurationPath N L | visits L (cellCenter L v) i x →
        regular L p (particlePath N L x i)} =
        {x | visits L (cellCenter L v) i x}ᶜ ∪
        {x | regular L p (particlePath N L x i)} := by ext x; simp [imp_iff_not_or]
    rw [he]
    exact (visits_closed N L (cellCenter L v) i).measurableSet.compl.union
      ((regular_measurable L p hp).preimage (particlePath_continuous L i).measurable)
  exact hl.inter (hy.inter (hz.inter (hv.inter (hr.inter ht))))

theorem eligibility_measurable : EligibilityMeasurableStatement := by
  intro N K L p hp v i
  have he : {x : ConfigurationPath N L | eligible L p v i x} =
      {x | OAI.HardSphere.Groups.Eligible (meshCount p) (radius p) (oscillationBound p)
        p.Creg (endpointScale p) (closeScale p) (endpointTime p) v i x} := by
    ext x
    exact eligibility_correspondence N K L p hp v x i
  rw [he]
  exact OAI.HardSphere.Groups.eligible_measurable (meshCount p) (radius p)
    (oscillationBound p) p.Creg (endpointScale p) (closeScale p) (endpointTime p) v i

theorem certificate_eligible_count : CertificateEligibleCountStatement := by
  intro N K _ L p hp htheta v x hc
  have h := OAI.HardSphere.Groups.certificate_eligible_count (meshCount p) (radius p)
    (oscillationBound p) p.Creg (endpointScale p) (closeScale p) p.ell p.theta p.H p.D
    (endpointTime p) v x ((certificate_correspondence N K L p hp v x).mp hc)
  rw [← eligibleLabels_eq L p hp v x] at h
  have hh := mul_le_mul_of_nonneg_right htheta hp.1.le
  nlinarith

theorem certificate_start_bound : CertificateStartBoundStatement := by
  classical
  intro N K L p v x hc
  have hs : starts L (cellCenter L v) (x zeroTime) ⊆ visitors L (cellCenter L v) x := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, zeroTime, ?_⟩
    have h := OAI.HardSphere.Groups.centeredCell_distance (Finset.mem_filter.mp hi).2
    exact h.trans (by norm_num)
  exact (Nat.cast_le.mpr (Finset.card_le_card hs)).trans hc.2.2.2.1

theorem certificate_monotone : CertificateMonotoneStatement := by
  intro N K L p C hC v x hc
  refine ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,?_,hc.2.2.2.2.2⟩
  intro i hi
  obtain ⟨hm,ha,he⟩ := hc.2.2.2.2.1 i hi
  exact ⟨hm,ha.trans hC,he⟩

theorem joint_bound_monotone : JointBoundMonotoneStatement := by
  intro N K L p C base hC μ hμ A
  apply (measure_mono (show {x | ∀ v ∈ A, ¬certificate L {p with Creg := C} v x} ⊆
      {x | ∀ v ∈ A, ¬certificate L p v x} from ?_)).trans (hμ A)
  intro x hx v hv hc
  exact hx v hv (certificate_monotone N K L p C hC v x hc)

theorem meanCost_nonneg : 0 ≤ meanCost := by
  have hw (ω : Direction 1 → Noise) : 0 ≤ wienerSize ω :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hc : 0 ≤ cubicWienerMean := integral_nonneg (fun ω => by have := hw ω; positivity)
  have he : 0 ≤ Real.exp 1 - 1 := by have := Real.add_one_le_exp 1; linarith
  exact mul_nonneg he hc

theorem threshold_positive : ThresholdPositiveStatement := by
  have := meanCost_nonneg
  change 1 < 64*(meanCost+1)
  linarith

theorem spatial_constants_inhabited : SpatialConstantsInhabitedStatement := by
  refine ⟨2,1,1/12,1/2,regularityThreshold,?_⟩
  norm_num [SpatialConstants]

end SFLean.Full.ThermalLocal
