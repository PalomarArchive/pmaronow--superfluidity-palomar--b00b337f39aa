module

public import SFLean.Full.Thermal.Sandwich.Evolution
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section

/-! Endpoint, continuity, injectivity, and form-domain regularity of the sandwich evolution. -/

noncomputable section

open Set
open scoped Topology

namespace SFLean.Full.W.SDX014

open SFLean.Full.Thermal.Sandwich

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem multiplier_zero (A : H →L[ℂ] H) : multiplier A 0 = 1 := by
  simp [multiplier, NormedSpace.exp_zero]

theorem multiplier_continuous (A : H →L[ℂ] H) :
    Continuous (multiplier A) := by
  exact (continuous_iff_continuousAt.mpr fun x =>
    (NormedSpace.exp_analytic (𝕂 := ℂ) x).continuousAt).comp
      (Complex.continuous_ofReal.smul continuous_const)

theorem multiplier_injective (A : H →L[ℂ] H)
    (hgroup : ∀ r s : ℝ, multiplier A r * multiplier A s = multiplier A (r + s))
    (r : ℝ) : Function.Injective (multiplier A r) := by
  have hinv : multiplier A (-r) * multiplier A r = 1 := by
    simpa only [neg_add_cancel, multiplier_zero] using hgroup (-r) r
  intro x y hxy
  have h := congrArg (multiplier A (-r)) hxy
  simpa only [← mul_apply_eq_comp, hinv, one_apply_eq_self] using h

theorem EvolutionRegularityStatement_holds (S : SandwichData H I) :
    EvolutionRegularityStatement S := by
  intro haction hcontinuous hpositive hsmoothing hmult hS
  obtain ⟨htime, hbase, _, hA, _, hproduct, _⟩ := hS
  obtain ⟨hgroup, hsymm, _⟩ := hmult hA
  have hzero : evolution S 0 = 1 := by
    simp [evolution, heat, hgroup, multiplier_zero]
  have hend : evolution S S.time = sandwich S := by
    have hu : -1 + 2 * S.time / S.time = 1 := by
      field_simp [htime.ne']
      ring
    rw [evolution, hu, sandwich]
  have hheat := hpositive hbase S.time htime
  refine ⟨hzero, hend, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    have hm : Continuous (fun s : ℝ => multiplier S.A (-1 + 2 * s / S.time)) :=
      (multiplier_continuous S.A).comp (continuous_const.add
        ((continuous_const.mul continuous_id).div_const S.time))
    have hh := (hcontinuous hbase (multiplier S.A 1 f)).mono
      (show Icc 0 S.time ⊆ Ici 0 from fun s hs => hs.1)
    simpa only [evolution, mul_apply_eq_comp] using hm.continuousOn.clm_apply hh
  · intro s hs
    have hi : Function.Injective (heat S.base s) := by
      by_cases hs0 : s = 0
      · subst s
        simpa [heat] using
          (Function.injective_id : Function.Injective (fun f : H => f))
      · exact (hpositive hbase s (lt_of_le_of_ne hs.1 (Ne.symm hs0))).2.2
    exact (multiplier_injective S.A hgroup _).comp
      (hi.comp (multiplier_injective S.A hgroup 1))
  · intro s hs f
    exact hproduct.1 _ _ (hsmoothing haction hbase s hs.1 (multiplier S.A 1 f)).2.1
  · have hp := hheat.1.conj_adjoint (multiplier S.A 1)
    simpa only [(hsymm 1).clm_adjoint_eq, sandwich, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc] using hp
  · exact (hheat.2.1.clm_comp (multiplier S.A 1)).comp_clm (multiplier S.A 1)

end SFLean.Full.W.SDX014
