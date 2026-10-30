module

public import SFLean.Full.Normal.WeakFoundationNodes
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace SFLean.Full.W.NIX030
open SFLean.Full.Operators SFLean.Full.Normal

theorem circleLaw_finite_invariant (L : Length) :
    IsFiniteMeasure (circleLaw L) ∧ (circleLaw L).IsAddLeftInvariant := by
  haveI : Fact (0 < L.val) := ⟨L.property⟩
  have hr : realLebesgue = (MeasureTheory.volume : Measure ℝ) :=
    (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume
  have heq : circleLaw L = (MeasureTheory.volume : Measure (AddCircle L.val)) := by
    unfold circleLaw
    rw [hr, restrict_Ico_eq_restrict_Ioc]
    simpa using (AddCircle.measurePreserving_mk L.val 0).map_eq
  rw [heq]
  exact ⟨inferInstance, inferInstance⟩

theorem torusLaw_finite (n : ℕ) (L : Length) : IsFiniteMeasure (torusLaw n L) := by
  haveI := (circleLaw_finite_invariant L).1
  unfold torusLaw
  infer_instance

theorem torusLaw_invariant (n : ℕ) (L : Length) :
    (torusLaw n L).IsAddLeftInvariant := by
  haveI : Fact (0 < L.val) := ⟨L.property⟩
  haveI := (circleLaw_finite_invariant L).1
  haveI := (circleLaw_finite_invariant L).2
  haveI : IsFiniteMeasure (Measure.pi (fun _ : Fin 3 => circleLaw L)) := inferInstance
  haveI : (Measure.pi (fun _ : Fin 3 => circleLaw L)).IsAddLeftInvariant :=
    Measure.pi.isAddLeftInvariant _
  unfold torusLaw
  exact Measure.pi.isAddLeftInvariant _

theorem coordinateShift_eq_add (n : ℕ) (L : Length) (Z : Configuration n L)
    (p : Direction n) (t : ℝ) :
    coordinateShift n L Z p t = Z + Pi.single p.1 (Pi.single p.2 (t : AddCircle L.val)) := by
  classical
  ext i c
  by_cases hi : i = p.1 <;> by_cases hc : c = p.2 <;>
    simp [coordinateShift, hi, hc, Pi.single_apply]

theorem coordinateShift_zero (n : ℕ) (L : Length) (Z : Configuration n L)
    (p : Direction n) : coordinateShift n L Z p 0 = Z := by
  simp [coordinateShift_eq_add]

theorem coordinateShift_add (n : ℕ) (L : Length) (Z : Configuration n L)
    (p : Direction n) (s t : ℝ) :
    coordinateShift n L (coordinateShift n L Z p s) p t =
      coordinateShift n L Z p (s + t) := by
  classical
  ext i c
  by_cases hi : i = p.1 <;> by_cases hc : c = p.2 <;>
    simp [coordinateShift, hi, hc, QuotientAddGroup.mk_add, add_assoc]

theorem coordinateShift_lipschitz (n : ℕ) (L : Length) (Z : Configuration n L)
    (p : Direction n) : LipschitzWith 1 (coordinateShift n L Z p) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simp only [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  refine (dist_pi_le_iff dist_nonneg).2 fun c => ?_
  by_cases hi : i = p.1
  · subst i
    by_cases hc : c = p.2
    · subst c
      simpa [coordinateShift, dist_eq_norm, ← QuotientAddGroup.mk_sub] using
        (QuotientAddGroup.norm_mk_le_norm
          (S := AddSubgroup.zmultiples L.val) (m := s - t))
    · simp [coordinateShift, hc, dist_nonneg]
  · simp [coordinateShift, hi, dist_nonneg]

theorem coordinateShift_continuous (n : ℕ) (L : Length) (p : Direction n) :
    Continuous (fun q : Configuration n L × ℝ => coordinateShift n L q.1 p q.2) := by
  classical
  unfold coordinateShift
  fun_prop

theorem coordinateShift_preserving (n : ℕ) (L : Length) (p : Direction n) (t : ℝ) :
    MeasurePreserving (fun Z => coordinateShift n L Z p t) (torusLaw n L) (torusLaw n L) := by
  haveI := torusLaw_finite n L
  haveI := torusLaw_invariant n L
  simpa only [coordinateShift_eq_add] using
    measurePreserving_add_right (torusLaw n L)
      (Pi.single p.1 (Pi.single p.2 (t : AddCircle L.val)))

theorem project_representative (n : ℕ) (L : Length) (Z : Configuration n L) :
    project n L (representative n L Z) = Z := by
  haveI : Fact (0 < L.val) := ⟨L.property⟩
  ext i c
  exact AddCircle.coe_equivIco

theorem representative_measurable (n : ℕ) (L : Length) : Measurable (representative n L) := by
  haveI : Fact (0 < L.val) := ⟨L.property⟩
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro c
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco L.val 0).measurable.comp
      ((measurable_pi_apply c).comp (measurable_pi_apply i)))

end SFLean.Full.W.NIX030
