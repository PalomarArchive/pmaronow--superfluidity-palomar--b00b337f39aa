module

public import SFLean.W.CMM25.Geometry

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CMM25
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab

theorem canonical_eq_self (L : Length) (x : R3)
    (hx : ∀ c : Fin 3, 0 ≤ x c ∧ x c < L.val) : canonical (.torus L) x = x := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  ext c
  change (AddCircle.equivIco L.val 0 (x c : AddCircle L.val) : ℝ) = x c
  have hc : (x c : ℝ) ∈ Ico (0 : ℝ) (0 + L.val) := by simpa using hx c
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := L.val) hc)

theorem canonical_positionLaw (g : Geometry) (J : ℕ) :
    ∀ᵐ X ∂positionLaw g J, (fun i => canonical g (X i)) = X := by
  cases g with
  | container U => exact Filter.Eventually.of_forall fun _ => rfl
  | torus L =>
    change ∀ᵐ X ∂(configurationLebesgue J).restrict (fundamentalCube J L), _
    filter_upwards [ae_restrict_mem (PATH012.measurableSet_fundamentalCube J L)] with X hX
    funext i
    exact canonical_eq_self L (X i) (hX i)

theorem measurable_configuration_canonical (g : Geometry) (J : ℕ) :
    Measurable (fun X : Start J => fun i => canonical g (X i)) :=
  Measurable.of_eval fun i => (measurable_canonical g).comp (measurable_pi_apply i)

theorem fieldEquilibrium_canonical (q : Parameters) (J : ℕ) (V : R3 → ℝ) :
    (fieldEquilibrium q J V).map (fun X => fun i => canonical q.geometry (X i)) =
      fieldEquilibrium q J V := by
  have hac : fieldEquilibrium q J V ≪ positionLaw q.geometry J :=
    withDensity_absolutelyContinuous _ _
  rw [Measure.map_congr (hac.ae_le (canonical_positionLaw q.geometry J))]
  exact Measure.map_id

theorem normalized_loop_initial_canonical (q : Parameters) (hq : basicRanges q)
    (J : ℕ) {V : R3 → ℝ} (hV : boundedField q.geometry V) :
    (AMM25.normalizedLoopMeasure q J V).map
      (fun x => configurationAt q.geometry x zeroTime) = fieldEquilibrium q J V := by
  calc
    _ = ((AMM25.normalizedLoopMeasure q J V).map (fun x => x zeroTime)).map
        (fun X => fun i => canonical q.geometry (X i)) :=
      (Measure.map_map (measurable_configuration_canonical q.geometry J)
        (ContinuousMap.measurable_eval zeroTime)).symm
    _ = _ := by
      rw [AMM25.normalized_loop_initial q J (physicalRegion_isOpen q hq) hV,
        fieldEquilibrium_canonical]

theorem normalized_loop_vacuum_cut (q : Parameters) (hq : basicRanges q)
    (hZ : CanonicalPositivityStatement q) {V : R3 → ℝ}
    (hV : boundedField q.geometry V) (t : Time) :
    (AMM25.normalizedLoopMeasure q 0 V).map
      (fun x => configurationAt q.geometry x t) = fieldEquilibrium q 0 V := by
  let : IsProbabilityMeasure (AMM25.normalizedLoopMeasure q 0 V) :=
    AMM25.normalized_loop_probability q 0 (Nat.zero_le _) (physicalRegion_isOpen q hq) hZ hV
  let : IsProbabilityMeasure (fieldEquilibrium q 0 V) := by
    simpa only [one_mul] using AMM25.field_equilibrium_probability q 0 (Nat.zero_le _)
      hZ hV (u := 1) (by simp)
  let : IsProbabilityMeasure ((AMM25.normalizedLoopMeasure q 0 V).map
      (fun x => configurationAt q.geometry x t)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_configurationAt q.geometry 0 t).aemeasurable).mpr inferInstance
  apply Measure.ext_of_lintegral
  intro f _hf
  have he : f = fun _ => f (fun i : Fin 0 => Fin.elim0 i) := by
    funext X
    exact congrArg f (Subsingleton.elim _ _)
  rw [he, lintegral_const, lintegral_const]
  simp

end SFLean.Full.W.CMM25
