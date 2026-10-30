module

public import SFLean.Full.Torus.Exposure
public import SFLean.Full.Defs.Paths.LiftNodes
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Topology BigOperators

namespace SFLean.Full.W.LTX010
open SFLean.Full.Defs.Paths SFLean.Full.Torus

def projectCurve (L : Length) (z : C(Time, R3)) : C(Time, Torus L) :=
  ⟨fun t => project L (z t), by unfold project; fun_prop⟩

theorem continuous_projectCurve (L : Length) : Continuous (projectCurve L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(Time, R3) × Time => project L (z.1 z.2))
  unfold project
  fun_prop

theorem projectCurve_surjective (L : Length) : Function.Surjective (projectCurve L) := by
  intro x
  obtain ⟨z, hz⟩ := lift_exists L x
  exact ⟨z, by ext t c; exact hz t c⟩

theorem lift_increment_eq (L : Length) (x : C(Time, Torus L))
    (z : C(Time, R3)) (hz : isLift L x z) (u v : Time) :
    liftedPath L x u - liftedPath L x v = z u - z v := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  have hx : isLift L x (liftedPath L x) := Classical.epsilon_spec (lift_exists L x)
  ext c
  have hc (t : Time) :
      (((liftedPath L x t c - z t c) : ℝ) : AddCircle L.val) = 0 := by
    rw [AddCircle.coe_sub, hx t c, hz t c, sub_self]
  have hh := (AddCircle.isCoveringMap_coe L.val).const_of_comp
    (show Continuous (fun t : Time => liftedPath L x t c - z t c) by fun_prop)
    (fun s t => (hc s).trans (hc t).symm) u v
  change liftedPath L x u c - liftedPath L x v c = z u c - z v c
  linarith

def euclideanDiameter (A : Set Time) (z : C(Time, R3)) : ℝ :=
  sSup {d | ∃ u ∈ A, ∃ v ∈ A, d = ‖z u - z v‖}

theorem continuous_euclideanDiameter (A : Set Time) (hA : IsCompact A) :
    Continuous (euclideanDiameter A) := by
  have he (z : C(Time, R3)) :
      {d | ∃ u ∈ A, ∃ v ∈ A, d = ‖z u - z v‖} =
        (fun t : Time × Time => ‖z t.1 - z t.2‖) '' (A ×ˢ A) := by
    ext d
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      exact ⟨u, hu, v, hv, rfl⟩
  change Continuous (fun z : C(Time, R3) =>
    sSup {d | ∃ u ∈ A, ∃ v ∈ A, d = ‖z u - z v‖})
  simp_rw [he]
  apply (hA.prod hA).continuous_sSup
  change Continuous (fun z : C(Time, R3) × (Time × Time) =>
    ‖z.1 z.2.1 - z.1 z.2.2‖)
  fun_prop

theorem diameterOn_projectCurve (p : SlabParams) (A : Set Time) (z : C(Time, R3)) :
    diameterOn p (projectCurve (side p) z) A = euclideanDiameter A z := by
  unfold diameterOn euclideanDiameter lift
  congr 1
  ext d
  simp only [lift_increment_eq (side p) (projectCurve (side p) z) z
    (fun _ _ => rfl)]

theorem measurable_diameterOn (p : SlabParams) (A : Set Time) (hA : IsCompact A) :
    Measurable (fun x : RowPath p => diameterOn p x A) := by
  apply ((continuous_projectCurve (side p)).measurable.measurable_comp_iff_of_surjective
    (projectCurve_surjective (side p))).mp
  simpa only [Function.comp_def, diameterOn_projectCurve] using
    (continuous_euclideanDiameter A hA).measurable

theorem measurableSet_liftBound (p : SlabParams) (A : Set Time) (v : Time) (R : ℝ) :
    MeasurableSet {x : RowPath p | ∀ u ∈ A, ‖lift p x u - lift p x v‖ ≤ R} := by
  apply ((continuous_projectCurve (side p)).measurable.measurableSet_preimage_iff_of_surjective
    (projectCurve_surjective (side p))).mp
  have he : projectCurve (side p) ⁻¹'
      {x : RowPath p | ∀ u ∈ A, ‖lift p x u - lift p x v‖ ≤ R} =
      {z : C(Time, R3) | ∀ u ∈ A, ‖z u - z v‖ ≤ R} := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, lift,
      lift_increment_eq (side p) (projectCurve (side p) z) z (fun _ _ => rfl)]
  rw [he]
  apply IsClosed.measurableSet
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro u
  apply isClosed_iInter
  intro _
  exact isClosed_le (by fun_prop) continuous_const

end SFLean.Full.W.LTX010
