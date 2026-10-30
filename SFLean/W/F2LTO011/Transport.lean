module

public import SFLean.W.F2LTO011.TrialLaw
public import SFLean.W.F2LTO011.CollisionIntegral

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO011

open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

def rowCollision (p : SlabParams) (s : SlabSample p) (k : Row p) (ω : RowPath p) : Prop :=
  ∃ q : Time, torusDistance (side p) (ω q) (pathOf p s k q) ≤ r p

def rowCutoff (p : SlabParams) (v : Cell p) (ω : RowPath p) : Prop :=
  OAI.HardSphere.PathCutoff.Regular (2*mt p) (r p) (D p^(1/12 : ℝ)) p.sc.Creg
    (endpoint p) (s0 p/8) (SFLean.Full.ThermalLocal.oneCurve ω) ∧
    ∀ q : Time, torusDistance (side p) (ω q) (project (side p) (cellCenter p v)) ≤ 10

theorem rowCollision_closed (p : SlabParams) (s : SlabSample p) (k : Row p) :
    IsClosed {ω | rowCollision p s k ω} := by
  let E : Set (RowPath p × Time) :=
    {z | torusDistance (side p) (z.1 z.2) (pathOf p s k z.2) ≤ r p}
  have hE : IsClosed E := by
    apply isClosed_le _ continuous_const
    apply (OAI.HardSphere.torusDistance_continuous_pair (side p)).comp
      (f := fun z : RowPath p × Time => (z.1 z.2,pathOf p s k z.2))
    fun_prop
  convert isClosedMap_fst_of_compactSpace E hE using 1
  ext ω
  simp only [rowCollision,mem_ofPred_eq,mem_image,E]
  exact ⟨fun ⟨q,hq⟩ => ⟨(ω,q),hq,rfl⟩,
    fun ⟨⟨η,q⟩,hq,he⟩ => by
      change η = ω at he
      subst η
      exact ⟨q,hq⟩⟩

theorem rowCutoff_measurable (p : SlabParams) (v : Cell p) :
    MeasurableSet {ω | rowCutoff p v ω} := by
  have hcurve : Continuous (@SFLean.Full.ThermalLocal.oneCurve (side p)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : RowPath p × Time => fun _ : Fin 1 => z.1 z.2)
    fun_prop
  apply (OAI.HardSphere.PathCutoff.regular_measurable (2*mt p) (r p) (D p^(1/12 : ℝ))
    p.sc.Creg (endpoint p) (s0 p/8)).preimage hcurve.measurable |>.inter
  have hc : IsClosed {ω : RowPath p | ∀ q : Time,
      torusDistance (side p) (ω q) (project (side p) (cellCenter p v)) ≤ 10} := by
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro q
    apply isClosed_le _ continuous_const
    exact (OAI.HardSphere.torusDistance_continuous_pair (side p)).comp
      (f := fun ω : RowPath p => (ω q,project (side p) (cellCenter p v))) (by fun_prop)
  exact hc.measurableSet

theorem rowFailure_measurable (p : SlabParams) (s : SlabSample p) (v : Cell p) (i : Row p) :
    MeasurableSet {ω | rowCutoff p v ω ∧ ∃ k, k ≠ i ∧ rowCollision p s k ω} := by
  apply (rowCutoff_measurable p v).inter
  change MeasurableSet {ω : RowPath p | ∃ k, k ≠ i ∧ rowCollision p s k ω}
  simp only [ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  by_cases hki : k = i
  · simp only [hki,ne_eq,not_true_eq_false,false_and,ofPred_false]
    exact MeasurableSet.empty
  · simpa only [hki,ne_eq,not_false_eq_true,true_and] using (rowCollision_closed p s k).measurableSet

theorem trial_obstacle_measure_le (p : SlabParams) (hp : standing p) (s : SlabSample p)
    (v : Cell p) (i : Row p) (hi : sourceEligible p s v i) (u : R3) :
    (trialLawV2 p s v i u) {ω | ¬(cutoffSuccess p v ω → obstacleSuccess p s i ω)} ≤
    OAI.HardSphere.Bridge.trialKernel p.t.val
      (fun c => nearestLift p (cellCenter p v) (s.1.1 i) c)
      (fun c => nearestLift p (cellCenter p v) (s.1.2 (s.2.1.val i)) c)
      (fun c => u c)
      {f | OAI.HardSphere.Bridge.TrialCutoff (side p) (mt p) (r p) (D p^(1/12 : ℝ))
        p.sc.Creg (legEndpoint p) (s0 p/8) (fun c => (v c).val) f ∧
        ∃ k, k ≠ i ∧ OAI.HardSphere.Bridge.TrialCollision (r p)
          (SFLean.Full.ThermalLocal.oneCurve (pathOf p s k)) f} := by
  let y : Fin 3 → ℝ := fun c => nearestLift p (cellCenter p v) (s.1.1 i) c
  let z : Fin 3 → ℝ := fun c => nearestLift p (cellCenter p v) (s.1.2 (s.2.1.val i)) c
  let μ := OAI.HardSphere.Bridge.trialKernel p.t.val y z (fun c => u c)
  have hP : Measurable (SFLean.Full.ThermalLocal.projectCurve (side p)) := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : C(Time,Fin 3 → ℝ) × Time =>
      SFLean.Full.ThermalLocal.projectPoint (side p) (q.1 q.2))
    unfold SFLean.Full.ThermalLocal.projectPoint
    fun_prop
  have hsub : {ω | ¬(cutoffSuccess p v ω → obstacleSuccess p s i ω)} ⊆
      {ω | rowCutoff p v ω ∧ ∃ k, k ≠ i ∧ rowCollision p s k ω} := by
    intro ω hω
    change ¬(cutoffSuccess p v ω → obstacleSuccess p s i ω) at hω
    have hcut : cutoffSuccess p v ω := by tauto
    have hbad : ¬obstacleSuccess p s i ω := by tauto
    refine ⟨⟨regular_to_donor p hp ω hcut.1,confined_to_torus p v ω hcut.2⟩,?_⟩
    by_contra hgood
    apply hbad
    intro k hki q
    apply lt_of_not_ge
    intro hq
    exact hgood ⟨k,hki,q,hq⟩
  apply (measure_mono hsub).trans
  rw [trialLaw_eq_donor,Measure.map_apply hP (rowFailure_measurable p s v i)]
  have hy : ‖y-(fun c => ((v c).val : ℝ))‖ ≤ 3 := by
    dsimp [y]
    rw [nearestLift_coordinates]
    apply (OAI.HardSphere.Bridge.nearestLift_bound (side p) _ _
      (OAI.HardSphere.Groups.centeredCell_distance ((inCell_iff_centered p v _).mp hi.1))).trans
    norm_num
  have hL : 50 < (side p).val := by
    change (50 : ℝ) < p.K.val
    exact_mod_cast (show 50 < p.K.val by have := hp.2.2.1; omega)
  have hzero : ∀ᵐ f ∂μ, f 0 = y := by
    have hset : MeasurableSet {f : C(Time,Fin 3 → ℝ) | f 0 = y} :=
      measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const
    dsimp [μ]
    rw [OAI.HardSphere.Bridge.trialKernel_apply]
    apply (ae_map_iff _ hset).2
    · exact ae_of_all _ (fun β => OAI.HardSphere.Bridge.trial_zero p.t.val y z (fun c => u c) β)
    · exact ((OAI.HardSphere.Bridge.trialPath_continuous p.t.val y z).comp
        (show Continuous (fun β : OAI.HardSphere.Bridge.Noise × OAI.HardSphere.Bridge.Noise =>
          ((fun c => u c),β)) by fun_prop)).measurable.aemeasurable
  apply measure_mono_ae
  filter_upwards [hzero] with f hf
  rintro ⟨⟨hr,hconf⟩,hcoll⟩
  refine ⟨⟨?_,?_⟩,hcoll⟩
  · have he : SFLean.Full.ThermalLocal.oneCurve
        (SFLean.Full.ThermalLocal.projectCurve (side p) f) =
          OAI.HardSphere.Bridge.projectCurve (side p) f := by ext q j c; rfl
    rw [he] at hr
    simpa only [two_mul,endpoint_eq_prefix p hp] using hr
  · apply OAI.HardSphere.Bridge.confined_lift hL _ f
    · rw [hf]
      exact hy
    · exact hconf

end SFLean.Full.W.F2LTO011
