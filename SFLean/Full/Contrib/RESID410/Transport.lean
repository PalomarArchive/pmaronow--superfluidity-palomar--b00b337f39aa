module

public import SFLean.Full.Contrib.RESID4.Native

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.RESID410
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Contrib.RESID319
open SFLean.Full.Thermal.Energy

/-- The labelled quotient core and the native labelled jet closure have the same scalar domain. -/
def LabelledDomainTransportStatement : Prop :=
  ∀ (q : SUPT.Job), parametersValid (energy q) → ∀ (J : ℕ)
    (D : Fix2.SAND.SectorData (d := 3) (labelledGeometry q J)),
    Fix2.SAND.DirichletLinked (labelledGeometry q J) (SUPT.torusCharts (SUPT.length q)) 3 D →
    (∀ v : Jet (energy q).geometry J,
      v ∈ formDomain (energy q).geometry (radius (energy q)) J univ false →
      labelledRestriction q J v.1 ∈ Thermal.Sandwich.formDomain (D.K (uncoloured J))) ∧
    (∀ z ∈ Thermal.Sandwich.formDomain (D.K (uncoloured J)),
      ∃ v : Jet (energy q).geometry J,
        v ∈ formDomain (energy q).geometry (radius (energy q)) J univ false ∧
        labelledRestriction q J v.1 = z)

/-- The zero-field quotient form is the native labelled gradient pairing. -/
def LabelledKineticTransportStatement : Prop :=
  ∀ (q : SUPT.Job), parametersValid (energy q) → ∀ (J : ℕ)
    (D : Fix2.SAND.SectorData (d := 3) (labelledGeometry q J)),
    Fix2.SAND.DirichletLinked (labelledGeometry q J) (SUPT.torusCharts (SUPT.length q)) 3 D →
    ∀ v u : Jet (energy q).geometry J,
      v ∈ formDomain (energy q).geometry (radius (energy q)) J univ false →
      u ∈ formDomain (energy q).geometry (radius (energy q)) J univ false →
      Thermal.Sandwich.formPair (D.K (uncoloured J))
        (labelledRestriction q J v.1) (labelledRestriction q J u.1) =
        ∑ p : Direction J, inner ℂ (v.2 p) (u.2 p)

/-- The negative quotient potential has the same integral as the native particle sum. -/
def LabelledPotentialTransportStatement : Prop :=
  ∀ (q : SUPT.Job), parametersValid (energy q) → ∀ (J : ℕ) (W : Defs.Paths.R3 → ℝ),
    Thermal.Slab.boundedField (SUPT.native q).geometry W →
    ∀ v u : Jet (energy q).geometry J,
      v ∈ formDomain (energy q).geometry (radius (energy q)) J univ false →
      u ∈ formDomain (energy q).geometry (radius (energy q)) J univ false →
      (∫ X, star (labelledRestriction q J v.1 X) *
          (labelledPotential q J W X : ℂ) * labelledRestriction q J u.1 X
          ∂(labelledGeometry q J).law.restrict
            (Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J))) =
        -(∫ X, (particleSum (fieldOnCell W) X : ℂ) * star (v.1 X) * u.1 X
          ∂configLaw (energy q).geometry J)

end SFLean.Full.Contrib.RESID410
