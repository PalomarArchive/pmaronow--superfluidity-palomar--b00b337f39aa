module

public import SFLean.Full.Contrib.ACAL.Profiles
public import SFLean.W.THW079.Configuration

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.ACAL28
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

/-- Separated old and new scalar supports allow the unsymmetrized tensor jet
to belong to the closed labelled hard-core domain at the original radius. -/
def SeparatedTensorDomainStatement : Prop :=
  ∀ (g : Geometry) (r : ℝ) (A : Finset Site) (n k : ℕ)
    (u : Jet g n) (v : Jet g k),
    u ∈ formDomain g r n univ true → v ∈ formDomain g r k univ true →
    (∀ᵐ X ∂configLaw g n, u.1 X ≠ 0 → ∀ i, X i ∉ centralRegion g A (1/4)) →
    (∀ᵐ X ∂configLaw g k, v.1 X ≠ 0 → ∀ i, X i ∈ centralRegion g A (1/8)) →
    r < 1/8 →
      SFLean.Full.W.THW079.tensorJet g n k u v ∈ formDomain g r (n+k) univ false

end SFLean.Full.Contrib.ACAL28
