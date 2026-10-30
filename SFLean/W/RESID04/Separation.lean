module

public import SFLean.W.RESID04.Rows
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.RESID04

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure A} {ν : Measure B}

theorem integrable_kernel_eq_of_rectangles {f h : A × B → ℂ}
    (hf : Integrable f (μ.prod ν)) (hh : Integrable h (μ.prod ν))
    (he : ∀ s t, MeasurableSet s → MeasurableSet t →
      (∫ P in s ×ˢ t, f P ∂μ.prod ν) = ∫ P in s ×ˢ t, h P ∂μ.prod ν) :
    f =ᵐ[μ.prod ν] h := by
  apply hf.ae_eq_of_withDensityᵥ_eq hh
  apply VectorMeasure.ext_of_generateFrom _ _ generateFrom_prod.symm isPiSystem_prod
  · rw [withDensityᵥ_apply hf MeasurableSet.univ,
      withDensityᵥ_apply hh MeasurableSet.univ, ← univ_prod_univ]
    exact he _ _ MeasurableSet.univ MeasurableSet.univ
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    rw [withDensityᵥ_apply hf (hs.prod ht), withDensityᵥ_apply hh (hs.prod ht), he s t hs ht]

theorem local_kernel_eq_of_rectangles [SigmaFinite μ] [SigmaFinite ν]
    {f h : A × B → ℂ}
    (hf : ∀ s t, MeasurableSet s → μ s ≠ ⊤ → MeasurableSet t → ν t ≠ ⊤ →
      IntegrableOn f (s ×ˢ t) (μ.prod ν))
    (hh : ∀ s t, MeasurableSet s → μ s ≠ ⊤ → MeasurableSet t → ν t ≠ ⊤ →
      IntegrableOn h (s ×ˢ t) (μ.prod ν))
    (he : ∀ s t, MeasurableSet s → μ s ≠ ⊤ → MeasurableSet t → ν t ≠ ⊤ →
      (∫ P in s ×ˢ t, f P ∂μ.prod ν) = ∫ P in s ×ˢ t, h P ∂μ.prod ν) :
    ∀ᵐ X ∂μ, ∀ᵐ Y ∂ν, f (X,Y) = h (X,Y) := by
  have hlocal (s t) (hs : MeasurableSet s) (hμs : μ s ≠ ⊤)
      (ht : MeasurableSet t) (hνt : ν t ≠ ⊤) :
      f =ᵐ[(μ.restrict s).prod (ν.restrict t)] h := by
    apply integrable_kernel_eq_of_rectangles
      (by simpa only [IntegrableOn, Measure.prod_restrict] using hf s t hs hμs ht hνt)
      (by simpa only [IntegrableOn, Measure.prod_restrict] using hh s t hs hμs ht hνt)
    intro a b ha hb
    simp only [Measure.prod_restrict, Measure.restrict_restrict (ha.prod hb),
      prod_inter_prod]
    exact he (a ∩ s) (b ∩ t) (ha.inter hs)
      (ne_top_of_le_ne_top hμs (measure_mono inter_subset_right)) (hb.inter ht)
      (ne_top_of_le_ne_top hνt (measure_mono inter_subset_right))
  have hnm (n m : ℕ) := Measure.ae_ae_of_ae_prod
    (hlocal (spanningSets μ n) (spanningSets ν m) (measurableSet_spanningSets μ n)
      (measure_spanningSets_lt_top μ n).ne (measurableSet_spanningSets ν m)
      (measure_spanningSets_lt_top ν m).ne)
  suffices ∀ n, ∀ᵐ X ∂μ.restrict (spanningSets μ n),
      ∀ᵐ Y ∂ν, f (X,Y) = h (X,Y) by
    simpa only [← ae_restrict_iUnion_iff, iUnion_spanningSets, Measure.restrict_univ] using this
  intro n
  filter_upwards [ae_all_iff.mpr (hnm n)] with X hX
  simpa only [← ae_restrict_iUnion_iff, iUnion_spanningSets, Measure.restrict_univ] using hX

end SFLean.Full.W.RESID04
