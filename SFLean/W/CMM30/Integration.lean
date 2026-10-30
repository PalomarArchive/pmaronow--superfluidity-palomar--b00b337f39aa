module

public import SFLean.W.CMM30.Permutations
public import SFLean.W.AMM30.Integration

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CMM30
open SFLean.Full.Contrib.CMM
open SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (R3 Start)

def splitStart (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (ho : occupationTotal a o ≤ a.q.N) (X : Start a.q.N)
    (c : Option (Fin (a.nstar+1))) : Start (blockSize a o c) :=
  fun j => X (blockEquiv a o ho ⟨c,j⟩)

theorem lintegral_species_product (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (ho : occupationTotal a o ≤ a.q.N) (g : Geometry)
    (F : ∀ c, Start (blockSize a o c) → ℝ≥0∞) (hF : ∀ c, Measurable (F c)) :
    (∫⁻ X, ∏ c, F c (splitStart a o ho X c) ∂positionLaw g a.q.N) =
      ∏ c, ∫⁻ X, F c X ∂positionLaw g (blockSize a o c) := by
  have : SigmaFinite (SFLean.Full.W.AMM30.pointLaw g) :=
    SFLean.Full.W.AMM30.pointLaw_sigmaFinite g
  simp only [SFLean.Full.W.AMM30.positionLaw_pi]
  exact SFLean.Full.W.AMM30.lintegral_block_product
    (blockSize a o) (blockEquiv a o ho)
    (fun _ => SFLean.Full.W.AMM30.pointLaw g) F hF

end SFLean.Full.W.CMM30
