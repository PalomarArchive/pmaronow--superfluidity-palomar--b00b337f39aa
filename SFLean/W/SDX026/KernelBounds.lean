module

public import SFLean.W.SDX026.Transfer

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SFLean.Full.W.SDX026

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {s t : Set Y}

theorem supported_kernel_memLp [SFinite μ] (hs : MeasurableSet s) (ht : MeasurableSet t)
    (a : Y → ℝ) (ha : Measurable a) (hb : ∃ R : ℝ, ∀ x, ‖(a x : ℂ)‖ ≤ R)
    (k : Y → Y → ℝ)
    (hk : MemLp (fun xy : Y × Y => (k xy.1 xy.2 : ℂ)) 2
      ((μ.restrict t).prod (μ.restrict t))) :
    MemLp (fun xy : Y × Y =>
      (((t ×ˢ t).indicator (fun z => a z.1 * a z.2 * k z.1 z.2)) xy : ℂ))
      2 ((μ.restrict s).prod (μ.restrict s)) := by
  classical
  have ha' : Measurable (fun xy : Y × Y => (a xy.1 : ℂ) * (a xy.2 : ℂ)) :=
    (Complex.measurable_ofReal.comp (ha.comp measurable_fst)).mul
      (Complex.measurable_ofReal.comp (ha.comp measurable_snd))
  have hb' : ∃ R : ℝ, ∀ xy : Y × Y, ‖(a xy.1 : ℂ) * (a xy.2 : ℂ)‖ ≤ R := by
    obtain ⟨R, hR⟩ := hb
    refine ⟨|R| * |R|, fun xy => ?_⟩
    rw [norm_mul]
    exact mul_le_mul ((hR xy.1).trans (le_abs_self R))
      ((hR xy.2).trans (le_abs_self R)) (norm_nonneg _) (abs_nonneg R)
  have hm := bounded_mul_memLp ha' hb' hk
  rw [Measure.prod_restrict] at hm
  have hm' := (memLp_indicator_iff_restrict (ht.prod ht)).2 hm
  have hm'' := hm'.restrict (s ×ˢ s)
  rw [← Measure.prod_restrict] at hm''
  convert hm'' using 1
  ext xy
  by_cases hxy : xy.1 ∈ t ∧ xy.2 ∈ t <;>
    simp [Set.indicator, mem_prod, hxy, Complex.ofReal_mul]

open SFLean.Full.Thermal.Sandwich

variable {X : Type*} [MeasurableSpace X] {N C : ℕ}

theorem expanded_kernel_memLp (B : ColorGeometry X N C) [SFinite B.law] (hB : ColorBounds B)
    (k : Assignment N C → Configuration X N → Configuration X N → ℝ)
    (hk : ∀ σ, MemLp (fun xy : Configuration X N × Configuration X N =>
      (k σ xy.1 xy.2 : ℂ)) 2
        ((B.law.restrict (colorAllowed B σ)).prod (B.law.restrict (colorAllowed B σ)))) :
    MemLp (fun xy : Configuration X N × Configuration X N =>
      (expandedColorKernel B k xy.1 xy.2 : ℂ)) 2
        ((B.law.restrict (originalAllowed B)).prod (B.law.restrict (originalAllowed B))) := by
  classical
  have hm (σ : Assignment N C) := supported_kernel_memLp hB.2.2.2.2.1
    (hB.2.2.2.2.2 σ) (colorAmplitude B σ) (amplitude_measurable B hB σ)
      (complex_amplitude_bounded B hB σ) (k σ) (hk σ)
  convert memLp_finsetSum Finset.univ (fun σ _ => hm σ) using 1
  ext xy
  simp [expandedColorKernel, Set.indicator, mem_prod]

end SFLean.Full.W.SDX026
