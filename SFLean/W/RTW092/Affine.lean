module

public import SFLean.Full.Routes.Splits
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTW092

lemma affine_uniform_le (a y : ℝ) (ha : 0 < a) :
    Measure.map (fun t : unitInterval => a * (2 * (t : ℝ) - 1) + y)
      (volume : Measure unitInterval) ≤
        ENNReal.ofReal ((2*a)⁻¹) • (volume : Measure ℝ) := by
  let f : ℝ → ℝ := fun x => 2*a*x + (y-a)
  have hf : Measurable f := by fun_prop
  have hmap : Measure.map f (volume : Measure ℝ) =
      ENNReal.ofReal ((2*a)⁻¹) • (volume : Measure ℝ) := by
    have he : f = (fun x : ℝ => x + (y-a)) ∘ (fun x : ℝ => (2*a)*x) := rfl
    rw [he, ← Measure.map_map (by fun_prop) (by fun_prop),
      Real.map_volume_mul_left (by positivity : 2*a ≠ 0),
      Measure.map_smul _ (by fun_prop), map_add_right_eq_self,
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 2*a))]
  calc
    _ = Measure.map f (Measure.map (Subtype.val : unitInterval → ℝ)
        (volume : Measure unitInterval)) := by
      rw [Measure.map_map hf measurable_subtype_coe]
      congr 1
      funext t
      dsimp [f, Function.comp_def]
      ring
    _ ≤ Measure.map f (volume : Measure ℝ) := by
      apply Measure.map_mono _ hf
      rw [unitInterval.measurePreserving_coe.map_eq]
      exact Measure.restrict_le_self
    _ = _ := hmap

lemma affine_pair_law_le (a : ℝ) (ha : 0 < a) (y : Fin 2 → ℝ) :
    Measure.map (fun t : Fin 2 → unitInterval =>
      fun j => a*(2*(t j : ℝ)-1)+y j)
      (Measure.pi fun _ : Fin 2 => (volume : Measure unitInterval)) ≤
    ENNReal.ofReal ((2*a)⁻¹)^2 •
      (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) := by
  let c := ENNReal.ofReal ((2*a)⁻¹)
  let f : Fin 2 → unitInterval → ℝ := fun j t => a*(2*(t:ℝ)-1)+y j
  have hf (j : Fin 2) : Measurable (f j) := by fun_prop
  let eU := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => unitInterval)
  let eR := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have hp := Measure.prod_mono (affine_uniform_le a (y 0) ha)
    (affine_uniform_le a (y 1) ha)
  have h := Measure.map_mono hp eR.symm.measurable
  change Measure.map eR.symm ((Measure.map (f 0) (volume : Measure unitInterval)).prod
      (Measure.map (f 1) (volume : Measure unitInterval))) ≤
    Measure.map eR.symm ((c • (volume : Measure ℝ)).prod (c • (volume : Measure ℝ))) at h
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    Measure.map_smul _ eR.symm.measurable.aemeasurable,
    (MeasurePreserving.symm eR (measurePreserving_piFinTwo
      (fun _ : Fin 2 => (volume : Measure ℝ)))).map_eq] at h
  have he : Measure.map eR.symm
      ((Measure.map (f 0) (volume : Measure unitInterval)).prod
        (Measure.map (f 1) (volume : Measure unitInterval))) =
      Measure.map (fun t : Fin 2 → unitInterval => fun j => f j (t j))
        (Measure.pi fun _ : Fin 2 => (volume : Measure unitInterval)) := by
    rw [Measure.map_prod_map _ _ (hf 0) (hf 1)]
    rw [← (measurePreserving_piFinTwo
      (fun _ : Fin 2 => (volume : Measure unitInterval))).map_eq]
    rw [Measure.map_map ((hf 0).prodMap (hf 1)) eU.measurable,
      Measure.map_map eR.symm.measurable (by fun_prop)]
    congr 1
    funext t
    ext j
    fin_cases j <;> rfl
  rw [he] at h
  simpa only [pow_two] using h

theorem AffineRectangleStatement_holds : SFLean.Full.Routes.AffineRectangleStatement := by
  intro a ha y E hE
  have h := Measure.le_iff.mp (affine_pair_law_le a ha y) E hE
  rwa [Measure.map_apply (by fun_prop) hE, Measure.smul_apply, smul_eq_mul] at h

end SFLean.Full.W.RTW092
