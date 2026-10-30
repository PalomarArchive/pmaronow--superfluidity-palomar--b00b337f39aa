module

public import SFLean.Full.Defs.Paths.SplitNodes
public import Mathlib.MeasureTheory.Constructions.Projective

@[expose] public section

noncomputable section

open MeasureTheory
open SFLean.Full.Defs.Paths

namespace SFLean.Full.W.PATH017

/-- Record the cut position and the values of both paths at each time. -/
def splitEvaluation (N : ℕ) (x : SplitSpace N) (t : Time) :
    Start N × (Start N × Start N) :=
  (x.1, x.2.1 t, x.2.2 t)

theorem measurable_splitEvaluation (N : ℕ) : Measurable (splitEvaluation N) := by
  apply Measurable.of_eval
  intro t
  exact measurable_fst.prodMk
    (((ContinuousMap.measurable_eval t).comp (measurable_fst.comp measurable_snd)).prodMk
      ((ContinuousMap.measurable_eval t).comp (measurable_snd.comp measurable_snd)))

theorem splitEvaluation_comap (N : ℕ) :
    (inferInstance : MeasurableSpace (SplitSpace N)) =
      (inferInstance : MeasurableSpace (Time → Start N × (Start N × Start N))).comap
        (splitEvaluation N) := by
  simp only [inferInstance, Prod.instMeasurableSpace, MeasurableSpace.prod,
    MeasurableSpace.pi, ContinuousMap.measurableSpace_eq_iSup_comap_eval,
    MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp, Function.comp_def, splitEvaluation, iSup_sup_eq, iSup_const]

theorem measurable_splitObservation (N n m : ℕ) (u : Fin n → Time) (v : Fin m → Time) :
    Measurable (splitObservation N n m u v) := by
  unfold splitObservation
  fun_prop

theorem splitEvaluation_map_injective (N : ℕ) :
    Function.Injective (Measure.map (splitEvaluation N)) := by
  intro μ ν h
  apply Measure.ext
  intro A hA
  have hA' := (splitEvaluation_comap N).le A hA
  obtain ⟨B, hB, rfl⟩ := hA'
  simpa only [Measure.map_apply (measurable_splitEvaluation N) hB] using
    congrArg (fun ρ => ρ B) h

theorem splitEvaluation_restrict_map_eq (N : ℕ) (μ ν : Measure (SplitSpace N))
    (hobs : ∀ (n m : ℕ) (u : Fin n → Time) (v : Fin m → Time),
      μ.map (splitObservation N n m u v) = ν.map (splitObservation N n m u v))
    (I : Finset Time) :
    (μ.map (splitEvaluation N)).map I.restrict =
      (ν.map (splitEvaluation N)).map I.restrict := by
  classical
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let u : Fin (Fintype.card I) → Time := fun i => (e.symm i).val
  let r : Start N × ((Fin (Fintype.card I) → Start N) ×
      (Fin (Fintype.card I) → Start N)) → I → Start N × (Start N × Start N) :=
    fun z i => (z.1, z.2.1 (e i), z.2.2 (e i))
  have hr : Measurable r := by
    apply Measurable.of_eval
    intro i
    exact measurable_fst.prodMk
      (((measurable_pi_apply (e i)).comp (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_pi_apply (e i)).comp (measurable_snd.comp measurable_snd)))
  have h := congrArg (fun ρ => ρ.map r) (hobs _ _ u u)
  have hcomp : r ∘ splitObservation N _ _ u u = I.restrict ∘ splitEvaluation N := by
    funext x i
    simp only [Function.comp_apply, r, splitObservation, u, Equiv.symm_apply_apply,
      splitEvaluation, Finset.restrict_def]
  rw [Measure.map_map hr (measurable_splitObservation N _ _ u u),
    Measure.map_map hr (measurable_splitObservation N _ _ u u), hcomp] at h
  simpa only [Measure.map_map (Finset.measurable_restrict I) (measurable_splitEvaluation N)]
    using h

/-- Finite joint observations determine the two-path measure and its cut position. -/
theorem SplitMeasureExtStatement_holds :
    SFLean.Full.Defs.Paths.SplitMeasureExtStatement := by
  intro N μ ν hμ hν hobs
  let : IsFiniteMeasure μ := hμ
  let : IsFiniteMeasure ν := hν
  apply splitEvaluation_map_injective N
  let P : (I : Finset Time) → Measure (I → Start N × (Start N × Start N)) :=
    fun I => (μ.map (splitEvaluation N)).map I.restrict
  have hμP : IsProjectiveLimit (μ.map (splitEvaluation N)) P := fun _ => rfl
  have hνP : IsProjectiveLimit (ν.map (splitEvaluation N)) P :=
    fun I => (splitEvaluation_restrict_map_eq N μ ν hobs I).symm
  exact hμP.unique hνP

end SFLean.Full.W.PATH017
