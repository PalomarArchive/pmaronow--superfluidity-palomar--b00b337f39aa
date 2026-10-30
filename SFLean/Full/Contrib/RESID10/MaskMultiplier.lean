module

public import SFLean.Full.Contrib.AFD26.Ensembles

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.RESID10

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

/-- Bounded multiplication of a form vector by the all-inside mask. -/
def InsideMaskMultiplierStatement : Prop :=
  ∀ q : SUPT.Job, parametersValid (AFD.energy q) →
    ∀ O m, IsOpen O → masksValid (AFD.energy q).geometry O m → ∀ i, 0 < i →
      ∃ M : Jet (AFD.energy q).geometry i →L[ℂ] Jet (AFD.energy q).geometry i,
        (∀ u ∈ formDomain (AFD.energy q).geometry (radius (AFD.energy q)) i univ true,
          M u ∈ formDomain (AFD.energy q).geometry (radius (AFD.energy q)) i O true) ∧
        (∀ u ∈ formDomain (AFD.energy q).geometry (radius (AFD.energy q)) i univ true,
          ∀ᵐ X ∂configLaw (AFD.energy q).geometry i,
            (M u).1 X = ((∏ k, m.inside (X k) : ℝ) : ℂ) * u.1 X)

end SFLean.Full.Contrib.RESID10
