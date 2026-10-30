module

public import SFLean.Full.Contrib.RESID313.Native
public import SFLean.W.CMM24.Bounds

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.RESID313
open SFLean.Full.Contrib.CMM SFLean.Full.Contrib.RESID313
open SFLean.Full.Thermal.Sandwich

theorem weighted_energy_integrable (a : Application) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField a.q.geometry W)
    (σ : Assignment a.q.N (a.nstar + 1)) (f : SectorSpace a.geometry σ) :
    Integrable (fun X => (∑ i, W (X i)) * ‖f X‖^2) (Contrib.CMM24.sectorLaw a σ) := by
  have hm : Measurable (fun X : Defs.Paths.Start a.q.N => ∑ i, W (X i)) :=
    Finset.measurable_sum _ (fun i _ => hW.1.comp (measurable_pi_apply i))
  have hf : Integrable (fun X => ‖f X‖^2) (Contrib.CMM24.sectorLaw a σ) :=
    (Lp.memLp f).norm.integrable_sq
  apply (hf.const_mul (a.q.N : ℝ)).mono'
    (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro X
  have hnon : 0 ≤ ∑ i, W (X i) := Finset.sum_nonneg fun i _ => (hW.2.1 (X i)).1
  have hle : (∑ i, W (X i)) ≤ (a.q.N : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin a.q.N, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hW.2.1 (X i)).2
      _ = _ := by simp
  change ‖(∑ i, W (X i)) * ‖f X‖^2‖ ≤ (a.q.N : ℝ) * ‖f X‖^2
  rw [Real.norm_of_nonneg (mul_nonneg hnon (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

theorem mixed_action_integrable (a : Application) (ha : a.Valid)
    (W : Defs.Paths.R3 → ℝ) (hW : Thermal.Slab.boundedField a.q.geometry W)
    (t : ℝ) (ht : 0 ≤ t) (σ : Assignment a.q.N (a.nstar + 1))
    (X : Defs.Paths.Start a.q.N) (f : SectorSpace a.geometry σ) :
    Integrable (fun Y => ((mixedFieldKernel a W t σ X Y).toReal : ℂ) * f Y)
      (Contrib.CMM24.sectorLaw a σ) :=
  (CMM24.mixed_row_memLp a ha W hW t ht σ σ X id measurable_id).integrable_mul (Lp.memLp f)

end SFLean.Full.W.RESID313
