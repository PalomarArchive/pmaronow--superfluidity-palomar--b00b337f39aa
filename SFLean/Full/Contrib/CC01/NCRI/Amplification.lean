module

public import SFLean.W.LNX051.SlabHCR

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.Contrib.CC01.NCRI
open SFLean.Full.NCRI

/-- Transfer a lower conditional slab variance to the full worldline area.
The cut functions may depend on unordered endpoint configurations. -/
def SlabAmplificationStatement : Prop :=
  ∀ (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) (δ : Duration),
    geometric Ω → 1 ≤ N → 0 < a → (configuration Ω N L a).Nonempty →
    δ.val < T.val⁻¹ → ∀ v : ℝ, 0 ≤ v →
    (∀ f : ConfigurationPath N → ℝ, MemLp f 2 (slabLaw Ω N L a T δ) →
      (∀ x y, sameCuts x y → f x = f y) →
      v ≤ ∫ x, (slabArea x - f x)^2 ∂slabLaw Ω N L a T δ) →
    (⌊T.val⁻¹/δ.val⌋₊ : ℝ) * v ≤ directionalVariance Ω N L a T e3

theorem slab_hcr_from_amplification (hAmplify : SlabAmplificationStatement) :
    ContainerSlabHCRStatement := by
  intro N W Ω L a T δ hΩ hN ha hcfg hδ hW hAC hD g h hg hh hgain hchi
  have hv : 0 ≤ g^2/h := div_nonneg (sq_nonneg g) hh.le
  have hbound := hAmplify Ω N L a T δ hΩ hN ha hcfg hδ (g^2/h) hv
    (fun f hf hcut => (SFLean.Full.W.LNX051.cut_residual_slab_second_moment
      W Ω L a T δ hW hAC hD f hf hcut g h hg hh hgain hchi).2)
  simpa only [mul_div_assoc] using hbound

end SFLean.Full.Contrib.CC01.NCRI
