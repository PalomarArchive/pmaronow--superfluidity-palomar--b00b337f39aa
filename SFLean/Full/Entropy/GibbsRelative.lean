module

public import SFLean.Full.Entropy.Gibbs
public import SFLean.Full.Entropy.Relative

@[expose] public section

namespace SFLean.Full.Entropy
noncomputable section
open scoped BigOperators ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- [BEC] spatial:133–135: the free-energy gap equals temperature times relative entropy. -/
def GibbsRelativeIdentityStatement (a : HilbertBasis ℕ ℂ E) : Prop :=
  ∀ (r : RelativePair E) (e : ℕ → ℝ) (β : ℝ), r.Valid a → 0 < β →
    Summable (fun j => Real.exp (-β * e j)) → GibbsSpectrum r.secondBasis e β r.second →
    FiniteEntropy a r.first → FiniteEnergy r.secondBasis e r.first →
    r.value = ENNReal.ofReal (β * energy r.secondBasis e r.first - entropy a r.first +
      Real.log (partition e β))

/-- Converts the common-mixture bound into the precise Gibbs free-energy cost. -/
def GibbsRelativeComparisonStatement (a : HilbertBasis ℕ ℂ E) : Prop :=
  ∀ (r : RelativePair E) (e : ℕ → ℝ) (β c : ℝ), r.Valid a → 0 < β → 0 ≤ c →
    Summable (fun j => Real.exp (-β * e j)) → GibbsSpectrum r.secondBasis e β r.second →
    FiniteEntropy a r.first → FiniteEnergy r.secondBasis e r.first →
    r.value ≤ ENNReal.ofReal c →
    energy r.secondBasis e r.first - entropy a r.first / β + Real.log (partition e β) / β ≤ c / β

theorem gibbs_relative_comparison (a : HilbertBasis ℕ ℂ E)
    (hidentity : GibbsRelativeIdentityStatement a) : GibbsRelativeComparisonStatement a := by
  intro r e β c hr hβ hc hh hg hS hE hbound
  rw [hidentity r e β hr hβ hh hg hS hE] at hbound
  have hcost : β * energy r.secondBasis e r.first - entropy a r.first +
      Real.log (partition e β) ≤ c := (ENNReal.ofReal_le_ofReal_iff hc).mp hbound
  apply (le_div_iff₀ hβ).mpr
  calc
    _ = β * energy r.secondBasis e r.first - entropy a r.first + Real.log (partition e β) := by
      field_simp
    _ ≤ c := hcost

end
end SFLean.Full.Entropy
