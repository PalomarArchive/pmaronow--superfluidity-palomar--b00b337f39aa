module

public import SFLean.Full.Torus.Exposure
public import SFLean.Full.Defs.Paths.LiftNodes
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Topology ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX013
open SFLean.Full.Defs.Paths SFLean.Full.Torus

def projectRow (L : Length) (x : C(Time, R3)) : C(Time, Torus L) :=
  ⟨fun u => project L (x u), by unfold project; fun_prop⟩

theorem continuous_projectRow (L : Length) : Continuous (projectRow L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(Time, R3) × Time => project L (z.1 z.2))
  unfold project
  fun_prop

theorem projectRow_surjective (L : Length) : Function.Surjective (projectRow L) := by
  intro ω
  obtain ⟨x, hx⟩ := lift_exists L ω
  exact ⟨x, by ext u c; exact hx u c⟩

theorem lift_sub_projectRow (L : Length) (x : C(Time, R3)) (u v : Time) :
    liftedPath L (projectRow L x) u - liftedPath L (projectRow L x) v = x u - x v := by
  letI : Fact (0 < L.val) := ⟨L.property⟩
  have hx : isLift L (projectRow L x) x := fun _ _ => rfl
  have hl : isLift L (projectRow L x) (liftedPath L (projectRow L x)) :=
    Classical.epsilon_spec (lift_exists L (projectRow L x))
  ext c
  have hc (t : Time) :
      ((liftedPath L (projectRow L x) t c - x t c : ℝ) : AddCircle L.val) = 0 := by
    rw [AddCircle.coe_sub, hl t c, hx t c, sub_self]
  have hh := (AddCircle.isCoveringMap_coe L.val).const_of_comp
    (show Continuous (fun t : Time => liftedPath L (projectRow L x) t c - x t c) by
      fun_prop) (fun s t => (hc s).trans (hc t).symm) u v
  change liftedPath L (projectRow L x) u c - liftedPath L (projectRow L x) v c =
    x u c - x v c
  linarith

def realDiameter (A : Set Time) (x : C(Time, R3)) : ℝ :=
  sSup {d | ∃ u ∈ A, ∃ v ∈ A, d = ‖x u - x v‖}

theorem continuous_realDiameter (A : Set Time) (hA : IsCompact A) :
    Continuous (realDiameter A) := by
  have he (x : C(Time, R3)) :
      {d | ∃ u ∈ A, ∃ v ∈ A, d = ‖x u - x v‖} =
        (fun z : Time × Time => ‖x z.1 - x z.2‖) '' (A ×ˢ A) := by
    ext d
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨(u,v), ⟨hu,hv⟩, rfl⟩
    · rintro ⟨⟨u,v⟩, ⟨hu,hv⟩, rfl⟩
      exact ⟨u,hu,v,hv,rfl⟩
  change Continuous (fun x : C(Time, R3) => sSup _)
  simp_rw [he]
  exact (hA.prod hA).continuous_sSup (by fun_prop)

theorem diameterOn_projectRow (p : SlabParams) (A : Set Time) (x : C(Time, R3)) :
    diameterOn p (projectRow (side p) x) A = realDiameter A x := by
  unfold diameterOn realDiameter lift
  simp_rw [lift_sub_projectRow]

theorem measurable_diameterOn (p : SlabParams) (A : Set Time) (hA : IsCompact A) :
    Measurable (fun ω : RowPath p => diameterOn p ω A) := by
  apply ((continuous_projectRow (side p)).measurable.measurable_comp_iff_of_surjective
    (projectRow_surjective (side p))).mp
  simpa only [Function.comp_def, diameterOn_projectRow] using
    (continuous_realDiameter A hA).measurable

theorem measurableSet_halfRange (p : SlabParams) (A : Set Time) (v : Time) (C : ℝ) :
    MeasurableSet {ω : RowPath p | ∀ u ∈ A, ‖lift p ω u - lift p ω v‖ ≤ C} := by
  apply ((continuous_projectRow (side p)).measurable.measurableSet_preimage_iff_of_surjective
    (projectRow_surjective (side p))).mp
  have he : (projectRow (side p)) ⁻¹'
      {ω : RowPath p | ∀ u ∈ A, ‖lift p ω u - lift p ω v‖ ≤ C} =
      {x : C(Time, R3) | ∀ u ∈ A, ‖x u - x v‖ ≤ C} := by
    ext x
    simp only [mem_preimage, mem_setOf_eq, lift, lift_sub_projectRow]
  rw [he]
  apply IsClosed.measurableSet
  simp only [setOf_forall]
  exact isClosed_iInter fun u => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

theorem measurable_oscillation (p : SlabParams) (k : ℕ) :
    Measurable (fun ω : RowPath p => oscillation p ω k) := by
  apply Measurable.div_const
  apply measurable_diameterOn
  apply IsClosed.isCompact
  unfold meshWindow
  exact (isClosed_le continuous_const continuous_subtype_val).inter
    (isClosed_le continuous_subtype_val continuous_const)

theorem measurableSet_halfMinus (p : SlabParams) :
    MeasurableSet {z : Torus (side p) × RowPath p | halfMinus p z.1 z.2} := by
  unfold halfMinus
  simp only [setOf_and]
  refine (measurableSet_eq_fun ((ContinuousMap.measurable_eval zeroTime).comp measurable_snd)
    measurable_fst).inter ?_
  refine ((measurableSet_halfRange p {u | u.val ≤ 1/2} zeroTime 20).preimage
    measurable_snd).inter ?_
  refine MeasurableSet.inter ?_ ?_
  · simp only [setOf_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      (measurableSet_le (measurable_oscillation p k) measurable_const).preimage measurable_snd
  refine (measurableSet_le ((Finset.measurable_sum _ fun k _ =>
    ((measurable_oscillation p k).const_add 1).pow_const 3).div_const _) measurable_const
      |>.preimage measurable_snd).inter ?_
  exact (measurableSet_le (measurable_diameterOn p (firstWindow p)
    (IsClosed.isCompact (isClosed_le continuous_subtype_val continuous_const))) measurable_const).preimage
      measurable_snd

theorem measurableSet_halfPlus (p : SlabParams) :
    MeasurableSet {z : Torus (side p) × RowPath p | halfPlus p z.1 z.2} := by
  unfold halfPlus
  simp only [setOf_and]
  refine (measurableSet_eq_fun ((ContinuousMap.measurable_eval oneTime).comp measurable_snd)
    measurable_fst).inter ?_
  refine ((measurableSet_halfRange p {u | 1/2 ≤ u.val} oneTime 20).preimage
    measurable_snd).inter ?_
  refine MeasurableSet.inter ?_ ?_
  · simp only [setOf_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      (measurableSet_le (measurable_oscillation p k) measurable_const).preimage measurable_snd
  refine (measurableSet_le ((Finset.measurable_sum _ fun k _ =>
    ((measurable_oscillation p k).const_add 1).pow_const 3).div_const _) measurable_const
      |>.preimage measurable_snd).inter ?_
  exact (measurableSet_le (measurable_diameterOn p (lastWindow p)
    (IsClosed.isCompact (isClosed_le continuous_const continuous_subtype_val))) measurable_const).preimage
      measurable_snd

end SFLean.Full.W.LTX013
