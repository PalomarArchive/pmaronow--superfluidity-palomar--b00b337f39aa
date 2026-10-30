module

public import SFLean.W.ENW002.SpectralHelpers

@[expose] public section

namespace SFLean.Full.W.ENW002

theorem SpectralNormPerturbationStatement_holds (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] :
    SFLean.Full.Entropy.SpectralNormPerturbationStatement E := by
  intro T S v w p q hp hq i
  have hqp := spectral_le_add_norm hp hq i
  have hpq := spectral_le_add_norm hq hp i
  rw [norm_sub_rev T S] at hpq
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end SFLean.Full.W.ENW002
