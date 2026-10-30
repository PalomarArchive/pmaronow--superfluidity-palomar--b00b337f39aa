module

public import SFLean.Full.Torus.Vocabulary
public import SFLean.Full.Defs.Paths.LiftNodes
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Topology BigOperators

namespace SFLean.Full.W.LTX009
open SFLean.Full.Defs.Paths SFLean.Full.Torus

def projectPath (L : Length) (b : C(Time, R3)) : C(Time, Torus L) :=
  ⟨fun t => project L (b t), by unfold project; fun_prop⟩

theorem continuous_projectPath (L : Length) : Continuous (projectPath L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(Time, R3) × Time => project L (z.1 z.2))
  unfold project
  fun_prop

theorem projectPath_surjective (L : Length) : Function.Surjective (projectPath L) := by
  intro x
  obtain ⟨b, hb⟩ := lift_exists L x
  exact ⟨b, by ext t c; exact hb t c⟩

theorem lift_sub_eq (L : Length) (x : C(Time, Torus L)) (b : C(Time, R3))
    (hb : isLift L x b) (u v : Time) :
    liftedPath L x u - liftedPath L x v = b u - b v := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  have hx : isLift L x (liftedPath L x) := Classical.epsilon_spec (lift_exists L x)
  ext c
  have hc (t : Time) :
      ((liftedPath L x t c - b t c : ℝ) : AddCircle L.val) = 0 := by
    rw [AddCircle.coe_sub, hx t c, hb t c, sub_self]
  have h := (AddCircle.isCoveringMap_coe L.val).const_of_comp
    (show Continuous (fun t : Time => liftedPath L x t c - b t c) by fun_prop)
    (fun s t => (hc s).trans (hc t).symm) u v
  change liftedPath L x u c - liftedPath L x v c = b u c - b v c
  linarith

def centeredLift (L : Length) (x : C(Time, Torus L)) : C(Time, R3) :=
  liftedPath L x - ContinuousMap.const Time (liftedPath L x zeroTime)

theorem centeredLift_sub (L : Length) (x : C(Time, Torus L)) (u v : Time) :
    centeredLift L x u - centeredLift L x v = liftedPath L x u - liftedPath L x v := by
  change (liftedPath L x u - liftedPath L x zeroTime) -
    (liftedPath L x v - liftedPath L x zeroTime) = _
  abel

theorem measurable_centeredLift (L : Length) : Measurable (centeredLift L) := by
  apply ((continuous_projectPath L).measurable.measurable_comp_iff_of_surjective
    (projectPath_surjective L)).mp
  have he : centeredLift L ∘ projectPath L =
      fun b : C(Time, R3) => b - ContinuousMap.const Time (b zeroTime) := by
    funext b
    apply ContinuousMap.ext
    intro t
    exact lift_sub_eq L (projectPath L b) b (fun _ _ => rfl) t zeroTime
  rw [he]
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(Time, R3) × Time => z.1 z.2 - z.1 zeroTime)
  fun_prop

def euclideanDiameter (A : Set Time) (b : C(Time, R3)) : ℝ :=
  sSup {d | ∃ u ∈ A, ∃ v ∈ A, d = ‖b u - b v‖}

theorem continuous_euclideanDiameter (A : Set Time) (hA : IsCompact A) :
    Continuous (euclideanDiameter A) := by
  have hc : Continuous (fun z : C(Time, R3) × (Time × Time) =>
      ‖z.1 z.2.1 - z.1 z.2.2‖) := by fun_prop
  have h := (hA.prod hA).continuous_sSup
    (f := fun (b : C(Time, R3)) (uv : Time × Time) => ‖b uv.1 - b uv.2‖) hc
  have he : euclideanDiameter A = fun b : C(Time, R3) =>
      sSup ((fun uv : Time × Time => ‖b uv.1 - b uv.2‖) '' (A ×ˢ A)) := by
    funext b
    unfold euclideanDiameter
    congr 1
    ext d
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      exact ⟨u, hu, v, hv, rfl⟩
  rw [he]
  exact h

theorem diameterOn_eq (p : SlabParams) (x : RowPath p) (A : Set Time) :
    diameterOn p x A = euclideanDiameter A (centeredLift (side p) x) := by
  unfold diameterOn euclideanDiameter lift
  simp only [centeredLift_sub]

theorem measurable_diameterOn (p : SlabParams) (A : Set Time) (hA : IsCompact A) :
    Measurable (fun x : RowPath p => diameterOn p x A) := by
  simp_rw [diameterOn_eq]
  exact (continuous_euclideanDiameter A hA).measurable.comp (measurable_centeredLift (side p))

theorem isCompact_meshWindow (p : SlabParams) (k : ℕ) : IsCompact (meshWindow p k) := by
  apply IsClosed.isCompact
  have h1 : IsClosed {s : Time | (k : ℝ)/(2*mt p) ≤ s.val} :=
    isClosed_le continuous_const continuous_subtype_val
  have h2 : IsClosed {s : Time | s.val ≤ (k+1 : ℕ)/(2*(mt p : ℝ))} :=
    isClosed_le continuous_subtype_val continuous_const
  exact h1.inter h2

theorem isCompact_firstWindow (p : SlabParams) : IsCompact (firstWindow p) := by
  apply IsClosed.isCompact
  exact isClosed_le (by fun_prop) continuous_const

theorem isCompact_lastWindow (p : SlabParams) : IsCompact (lastWindow p) := by
  apply IsClosed.isCompact
  exact isClosed_le continuous_const (by fun_prop)

theorem measurable_oscillation (p : SlabParams) (k : ℕ) :
    Measurable (fun x : RowPath p => oscillation p x k) :=
  (measurable_diameterOn p (meshWindow p k) (isCompact_meshWindow p k)).div_const _

theorem measurableSet_liftBound (L : Length) (A : Set Time) (a : Time) (c : ℝ) :
    MeasurableSet {x : C(Time, Torus L) |
      ∀ s ∈ A, ‖liftedPath L x s - liftedPath L x a‖ ≤ c} := by
  have hc : IsClosed {b : C(Time, R3) | ∀ s ∈ A, ‖b s - b a‖ ≤ c} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const
  have h := (measurable_centeredLift L) hc.measurableSet
  simpa only [preimage_ofPred_eq, centeredLift_sub] using h

end SFLean.Full.W.LTX009
