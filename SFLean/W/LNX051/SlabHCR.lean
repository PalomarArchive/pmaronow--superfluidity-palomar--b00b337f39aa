module

public import SFLean.W.LNX051.HCR
public import SFLean.W.PATH007.AreaBorel

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SFLean.Full.W.LNX051

open SFLean.Full.NCRI

theorem measurable_slabArea (N : ℕ) : Measurable (slabArea (N := N)) := by
  unfold slabArea bridgeArea
  apply Finset.measurable_sum
  intro i _
  apply (by fun_prop : Continuous (fun v : R3 => v 2)).measurable.comp
  apply (SFLean.Full.W.PATH007.AreaBorelStatement_holds 0).1.comp
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ConfigurationPath N × Time => p.1 p.2 i)
  fun_prop

theorem slab_probability_of_marked {N : ℕ} (W : MarkedSlab N) (Ω : Set R3) (L : Length)
    (r : ℝ) (T : Temperature) (δ : Duration) (hW : markedPhysical W Ω L r T δ) :
    IsProbabilityMeasure (slabLaw Ω N L r T δ) := by
  rw [← hW.2.2.2.1]
  exact (Measure.isProbabilityMeasure_map_iff hW.2.2.1.aemeasurable).mpr hW.1

/-- Square integrability of the physical slab follows from its marked realization. -/
theorem slab_memLp_of_marked {N : ℕ} (W : MarkedSlab N) (Ω : Set R3) (L : Length)
    (r : ℝ) (T : Temperature) (δ : Duration) (hW : markedPhysical W Ω L r T δ) :
    MemLp slabArea 2 (slabLaw Ω N L r T δ) := by
  rw [← hW.2.2.2.1]
  exact (memLp_map_measure_iff (measurable_slabArea N).aestronglyMeasurable
    hW.2.2.1.aemeasurable).mpr hW.2.2.2.2.1

/-- The projection identifies the variances of all physical slab scalars. -/
theorem variance_project {N : ℕ} (W : MarkedSlab N) (Ω : Set R3) (L : Length)
    (r : ℝ) (T : Temperature) (δ : Duration) (hW : markedPhysical W Ω L r T δ)
    (f : ConfigurationPath N → ℝ) (hf : AEMeasurable f (slabLaw Ω N L r T δ)) :
    variance f (slabLaw Ω N L r T δ) =
      variance (fun x => f (W.project x)) W.model.μ := by
  rw [← hW.2.2.2.1] at hf ⊢
  exact variance_map hf hW.2.2.1.aemeasurable

/-- HCR on the actual first-slab marginal, with no extra analytic input. -/
theorem slab_hcr {N : ℕ} (W : MarkedSlab N) (Ω : Set R3) (L : Length)
    (r : ℝ) (T : Temperature) (δ : Duration)
    (hW : markedPhysical W Ω L r T δ)
    (hAC : W.model.μ.bind W.model.Q ≪ W.model.μ)
    (hD : MemLp (fun x => ((W.model.μ.bind W.model.Q).rnDeriv W.model.μ x).toReal)
      2 W.model.μ)
    (g h : ℝ) (hg : 0 < g) (hh : 0 < h) (hgain : g ≤ markedGain W)
    (hchi : SFLean.Variance.chiSq (W.model.μ.bind W.model.Q) W.model.μ ≤
      ENNReal.ofReal h) :
    g^2/h ≤ variance slabArea (slabLaw Ω N L r T δ) := by
  rw [variance_project W Ω L r T δ hW slabArea (measurable_slabArea N).aemeasurable]
  exact marked_hcr W Ω L r T δ hW hAC hD g h hg hh hgain hchi

/-- Any square-integrable function of the preserved unordered cuts can be subtracted. -/
theorem cut_residual_slab_hcr {N : ℕ} (W : MarkedSlab N) (Ω : Set R3) (L : Length)
    (r : ℝ) (T : Temperature) (δ : Duration)
    (hW : markedPhysical W Ω L r T δ)
    (hAC : W.model.μ.bind W.model.Q ≪ W.model.μ)
    (hD : MemLp (fun x => ((W.model.μ.bind W.model.Q).rnDeriv W.model.μ x).toReal)
      2 W.model.μ)
    (f : ConfigurationPath N → ℝ) (hf : MemLp f 2 (slabLaw Ω N L r T δ))
    (hcut : ∀ x y, sameCuts x y → f x = f y)
    (g h : ℝ) (hg : 0 < g) (hh : 0 < h) (hgain : g ≤ markedGain W)
    (hchi : SFLean.Variance.chiSq (W.model.μ.bind W.model.Q) W.model.μ ≤
      ENNReal.ofReal h) :
    g^2/h ≤ variance (fun x => slabArea x - f x) (slabLaw Ω N L r T δ) := by
  let := hW.1
  let := hW.2.1
  have hfp : MemLp (fun x => f (W.project x)) 2 W.model.μ :=
    (hW.2.2.2.1.symm ▸ hf).comp_of_map hW.2.2.1.aemeasurable
  have hpres : ∀ᵐ p ∂W.model.μ.compProd W.model.Q,
      f (W.project p.1) = f (W.project p.2) := by
    filter_upwards [hW.2.2.2.2.2.1] with p hp
    exact hcut _ _ hp
  rw [variance_project W Ω L r T δ hW (fun x => slabArea x - f x)
    ((measurable_slabArea N).aemeasurable.sub hf.aemeasurable)]
  exact invariant_residual_hcr W.model.μ W.model.Q (markedObservable W)
    (fun x => f (W.project x)) hAC hW.2.2.2.2.1 hfp hD hpres g h hg hh hgain hchi

/-- The same bound holds for the integrable squared residual of the physical slab. -/
theorem cut_residual_slab_second_moment {N : ℕ} (W : MarkedSlab N) (Ω : Set R3)
    (L : Length) (r : ℝ) (T : Temperature) (δ : Duration)
    (hW : markedPhysical W Ω L r T δ)
    (hAC : W.model.μ.bind W.model.Q ≪ W.model.μ)
    (hD : MemLp (fun x => ((W.model.μ.bind W.model.Q).rnDeriv W.model.μ x).toReal)
      2 W.model.μ)
    (f : ConfigurationPath N → ℝ) (hf : MemLp f 2 (slabLaw Ω N L r T δ))
    (hcut : ∀ x y, sameCuts x y → f x = f y)
    (g h : ℝ) (hg : 0 < g) (hh : 0 < h) (hgain : g ≤ markedGain W)
    (hchi : SFLean.Variance.chiSq (W.model.μ.bind W.model.Q) W.model.μ ≤
      ENNReal.ofReal h) :
    Integrable (fun x => (slabArea x - f x)^2) (slabLaw Ω N L r T δ) ∧
      g^2/h ≤ ∫ x, (slabArea x - f x)^2 ∂slabLaw Ω N L r T δ := by
  let := slab_probability_of_marked W Ω L r T δ hW
  have hR := (slab_memLp_of_marked W Ω L r T δ hW).sub hf
  refine ⟨hR.integrable_sq, ?_⟩
  exact (cut_residual_slab_hcr W Ω L r T δ hW hAC hD f hf hcut g h hg hh hgain hchi).trans
    (variance_le_expectation_sq hR.aestronglyMeasurable)

end SFLean.Full.W.LNX051
