module

public import SFLean.Full.Routes.GeneralDyadic
public import OAI.Analysis.HardSphere.Paths.Index
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.RTW015

lemma affine_unit_law_le (a b : ℝ) (ha : 0 < a) :
    (volume : Measure unitInterval).map (fun t : unitInterval => a * (t : ℝ) + b) ≤
      ENNReal.ofReal a⁻¹ • (volume : Measure ℝ) := by
  have hcoe : (volume : Measure unitInterval).map ((↑) : unitInterval → ℝ) ≤
      (volume : Measure ℝ) := by
    rw [unitInterval.measurePreserving_coe.map_eq]
    exact Measure.restrict_le_self
  have hm : Measurable (fun x : ℝ => a*x+b) := by fun_prop
  calc
    _ = ((volume : Measure unitInterval).map ((↑) : unitInterval → ℝ)).map
        (fun x : ℝ => a*x+b) := by rw [Measure.map_map hm measurable_subtype_coe]; rfl
    _ ≤ (volume : Measure ℝ).map (fun x => a*x+b) := Measure.map_mono hcoe hm
    _ = _ := by
      rw [show (fun x : ℝ => a*x+b) = (fun x : ℝ => x+b) ∘ (fun x : ℝ => a*x) from rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop), Real.map_volume_mul_left ha.ne',
        Measure.map_smul _ (by fun_prop), (measurePreserving_add_right volume b).map_eq,
        abs_of_pos (inv_pos.mpr ha)]

lemma affine_pair_lintegral (a : ℝ) (ha : 0 < a) (y : Fin 2 → ℝ)
    (f : (Fin 2 → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : unitInterval, ∫⁻ t : unitInterval,
      f ![a * (x : ℝ) + y 0, a * (t : ℝ) + y 1]
        ∂(volume : Measure unitInterval) ∂(volume : Measure unitInterval)) ≤
    ENNReal.ofReal a⁻¹ ^ 2 * ∫⁻ z, f z ∂SFLean.Full.Routes.planeLaw := by
  let v : Measure ℝ := volume
  let w : Measure unitInterval := volume
  let h : ℝ × ℝ → Fin 2 → ℝ := fun z => ![z.1,z.2]
  have hh : Measurable h := by fun_prop
  have hpi : (v.prod v).map h = SFLean.Full.Routes.planeLaw := by
    exact (measurePreserving_piFinTwo (fun _ : Fin 2 => v)).symm.map_eq
  have hab : Measurable (fun x : unitInterval => a * (x : ℝ) + y 0) := by fun_prop
  have hac : Measurable (fun x : unitInterval => a * (x : ℝ) + y 1) := by fun_prop
  have hprod := Measure.prod_mono (affine_unit_law_le a (y 0) ha)
    (affine_unit_law_le a (y 1) ha)
  rw [Measure.map_prod_map w w hab hac, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul] at hprod
  calc
    _ = ∫⁻ z, (f ∘ h) z ∂((w.prod w).map (Prod.map
        (fun x : unitInterval => a * (x : ℝ) + y 0)
        (fun x : unitInterval => a * (x : ℝ) + y 1))) := by
      rw [lintegral_map (hf.comp hh) (hab.prodMap hac), lintegral_prod]
      · rfl
      · fun_prop
    _ ≤ ∫⁻ z, (f ∘ h) z ∂((ENNReal.ofReal a⁻¹ * ENNReal.ofReal a⁻¹) • v.prod v) :=
      lintegral_mono' hprod le_rfl
    _ = _ := by
      simp only [lintegral_smul_measure, Function.comp_def, smul_eq_mul]
      rw [← lintegral_map hf hh, hpi, pow_two]

end SFLean.Full.W.RTW015
