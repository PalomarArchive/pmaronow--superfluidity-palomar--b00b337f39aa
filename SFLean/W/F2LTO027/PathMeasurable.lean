module

public import SFLean.Full.Torus.Events
public import SFLean.Full.Defs.Paths.LiftNodes
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Topology ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO027
open SFLean.Full.Defs.Paths SFLean.Full.Torus

def projectCurve (L : Length) (z : C(Time,R3)) : C(Time,Torus L) :=
  ⟨fun t => project L (z t),by unfold project; fun_prop⟩

def centeredLift (L : Length) (ω : C(Time,Torus L)) : C(Time,R3) :=
  liftedPath L ω - ContinuousMap.const Time (liftedPath L ω zeroTime)

theorem centeredLift_project (L : Length) (z : C(Time,R3)) :
    centeredLift L (projectCurve L z) = z - ContinuousMap.const Time (z zeroTime) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  have hz := Classical.epsilon_spec (lift_exists L (projectCurve L z))
  change isLift L (projectCurve L z) (liftedPath L (projectCurve L z)) at hz
  ext t c
  have hc (s : Time) :
      ((liftedPath L (projectCurve L z) s c-z s c : ℝ) : AddCircle L.val) = 0 := by
    rw [AddCircle.coe_sub,hz s c]
    exact sub_self _
  have hh := (AddCircle.isCoveringMap_coe L.val).const_of_comp
    (show Continuous (fun s : Time => liftedPath L (projectCurve L z) s c-z s c) by fun_prop)
    (fun s u => (hc s).trans (hc u).symm) zeroTime t
  change liftedPath L (projectCurve L z) t c-liftedPath L (projectCurve L z) zeroTime c =
    z t c-z zeroTime c
  linarith

theorem measurable_centeredLift (L : Length) : Measurable (centeredLift L) := by
  have hq : Continuous (projectCurve L) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : C(Time,R3) × Time => project L (p.1 p.2))
    unfold project
    fun_prop
  have hsurj : Function.Surjective (projectCurve L) := by
    intro ω
    obtain ⟨z,hz⟩ := lift_exists L ω
    exact ⟨z,by ext t c; exact hz t c⟩
  apply (hq.measurable.measurable_comp_iff_of_surjective hsurj).mp
  have heq : centeredLift L ∘ projectCurve L =
      fun z : C(Time,R3) => z - ContinuousMap.const Time (z zeroTime) := by
    funext z
    exact centeredLift_project L z
  rw [heq]
  exact (by fun_prop : Continuous
    (fun z : C(Time,R3) => z-ContinuousMap.const Time (z zeroTime))).measurable

def euclideanDiameterOn (A : Set Time) (z : C(Time,R3)) : ℝ :=
  sSup {d | ∃ u ∈ A, ∃ v ∈ A, d = ‖z u-z v‖}

theorem measurable_euclideanDiameterOn (A : Set Time) : Measurable (euclideanDiameterOn A) := by
  have heq (z : C(Time,R3)) : {d | ∃ u ∈ A, ∃ v ∈ A, d = ‖z u-z v‖} =
      Set.range (fun q : A × A => ‖z q.1-z q.2‖) := by
    ext d
    constructor
    · rintro ⟨u,hu,v,hv,rfl⟩
      exact ⟨(⟨u,hu⟩,⟨v,hv⟩),rfl⟩
    · rintro ⟨q,rfl⟩
      exact ⟨q.1,q.1.property,q.2,q.2.property,rfl⟩
  unfold euclideanDiameterOn
  simp_rw [heq]
  change Measurable (fun z : C(Time,R3) => ⨆ q : A × A, ‖z q.1-z q.2‖)
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_ciSup
  · intro z
    refine ⟨‖z‖+‖z‖,?_⟩
    rintro _ ⟨q,rfl⟩
    exact (norm_sub_le _ _).trans
      (add_le_add (ContinuousMap.norm_coe_le_norm z _) (ContinuousMap.norm_coe_le_norm z _))
  · intro q
    exact (by fun_prop : Continuous (fun z : C(Time,R3) => ‖z q.1-z q.2‖)).lowerSemicontinuous

theorem diameterOn_centered (p : SlabParams) (ω : RowPath p) (A : Set Time) :
    euclideanDiameterOn A (centeredLift (side p) ω) = diameterOn p ω A := by
  simp only [euclideanDiameterOn,centeredLift,diameterOn,lift,
    ContinuousMap.sub_apply,ContinuousMap.const_apply,sub_sub_sub_cancel_right]

theorem measurable_diameterOn (p : SlabParams) (A : Set Time) :
    Measurable (fun ω => diameterOn p ω A) := by
  simpa only [Function.comp_def,diameterOn_centered] using
    (measurable_euclideanDiameterOn A).comp (measurable_centeredLift (side p))

theorem measurable_oscillation (p : SlabParams) (k : ℕ) : Measurable (fun ω => oscillation p ω k) :=
  (measurable_diameterOn p (meshWindow p k)).div_const (r p)

theorem minus_bound_measurable (p : SlabParams) :
    MeasurableSet {ω : RowPath p | ∀ s : Time, s.val ≤ 1/2 →
      ‖lift p ω s-lift p ω zeroTime‖ ≤ 20} := by
  have hc : IsClosed {z : C(Time,R3) | ∀ s : Time, s.val ≤ 1/2 → ‖z s‖ ≤ 20} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const
  simpa only [Set.preimage_setOf_eq,centeredLift,ContinuousMap.sub_apply,
    ContinuousMap.const_apply,lift] using
    hc.measurableSet.preimage (measurable_centeredLift (side p))

theorem plus_bound_measurable (p : SlabParams) :
    MeasurableSet {ω : RowPath p | ∀ s : Time, 1/2 ≤ s.val →
      ‖lift p ω s-lift p ω oneTime‖ ≤ 20} := by
  have hc : IsClosed {z : C(Time,R3) | ∀ s : Time, 1/2 ≤ s.val →
      ‖z s-z oneTime‖ ≤ 20} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const
  simpa only [Set.preimage_setOf_eq,centeredLift,ContinuousMap.sub_apply,ContinuousMap.const_apply,
    sub_sub_sub_cancel_right,lift] using
    hc.measurableSet.preimage (measurable_centeredLift (side p))

theorem halfMinus_measurable (p : SlabParams) :
    MeasurableSet {z : Torus (side p) × RowPath p | halfMinus p z.1 z.2} := by
  apply (measurableSet_eq_fun ((ContinuousMap.measurable_eval zeroTime).comp measurable_snd)
    measurable_fst).inter
  apply ((minus_bound_measurable p).preimage measurable_snd).inter
  have hosc : MeasurableSet {z : Torus (side p) × RowPath p |
      ∀ k ∈ Finset.range (mt p), oscillation p z.2 k ≤ D p ^ (1/12 : ℝ)} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le ((measurable_oscillation p k).comp measurable_snd) measurable_const
  apply hosc.inter
  apply (measurableSet_le ((Finset.measurable_sum _ fun k _ =>
      (measurable_const.add ((measurable_oscillation p k).comp measurable_snd)).pow_const 3).div_const
      (mt p : ℝ)) measurable_const).inter
  exact measurableSet_le ((measurable_diameterOn p (firstWindow p)).comp measurable_snd)
    measurable_const

theorem halfPlus_measurable (p : SlabParams) :
    MeasurableSet {z : Torus (side p) × RowPath p | halfPlus p z.1 z.2} := by
  apply (measurableSet_eq_fun ((ContinuousMap.measurable_eval oneTime).comp measurable_snd)
    measurable_fst).inter
  apply ((plus_bound_measurable p).preimage measurable_snd).inter
  have hosc : MeasurableSet {z : Torus (side p) × RowPath p |
      ∀ k ∈ Finset.Ico (mt p) (2*mt p), oscillation p z.2 k ≤ D p ^ (1/12 : ℝ)} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le ((measurable_oscillation p k).comp measurable_snd) measurable_const
  apply hosc.inter
  apply (measurableSet_le ((Finset.measurable_sum _ fun k _ =>
      (measurable_const.add ((measurable_oscillation p k).comp measurable_snd)).pow_const 3).div_const
      (mt p : ℝ)) measurable_const).inter
  exact measurableSet_le ((measurable_diameterOn p (lastWindow p)).comp measurable_snd)
    measurable_const

end SFLean.Full.W.F2LTO027
