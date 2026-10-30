module

public import SFLean.Full.Contrib.RESID319.Model

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.RESID319
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD
open SFLean.Full.Thermal.Energy
open SFLean.Full.Thermal.Sandwich

/-- A linked labelled form and its bounded attractive-field realization.
This predicate contains no kernel assertion or heat restriction assertion. -/
def LinkedFieldModel (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (D : Fix2.SAND.SectorData (d := 3) (labelledGeometry q J))
    (L : Hamiltonian (LabelledSpace q J) (D.index (uncoloured J))) : Prop :=
  Fix2.SAND.GeometricRealization (labelledGeometry q J) (SUPT.torusCharts (SUPT.length q)) ∧
    Fix2.SAND.DirichletLinked (labelledGeometry q J) (SUPT.torusCharts (SUPT.length q)) 3 D ∧
    HeatRegular L ∧
    SUPT.fieldLinked (labelledGeometry q J) D (uncoloured J) (labelledPotential q J W) L

/-- Construct the labelled zero-field form and its bounded-field spectral realization. -/
def NativeLabelledFieldRealizationStatement : Prop :=
  ∀ q : SUPT.Job, parametersValid (energy q) → ∀ J, 0 < J → J ≤ q.N →
    nonzeroSector (energy q).geometry (radius (energy q)) J →
    ∀ W, Thermal.Slab.boundedField (SUPT.native q).geometry W →
    ∃ (D : Fix2.SAND.SectorData (d := 3) (labelledGeometry q J))
      (L : Hamiltonian (LabelledSpace q J) (D.index (uncoloured J))), LinkedFieldModel q J W D L

/-- Extend the symmetric weak form equation to all labelled form tests.
No semigroup, path kernel, or prescribed spectral basis occurs in this node. -/
def NativeWeakFieldExtensionStatement : Prop :=
  ∀ q : SUPT.Job, parametersValid (energy q) → ∀ J, 0 < J → J ≤ q.N →
    nonzeroSector (energy q).geometry (radius (energy q)) J →
    ∀ W, Thermal.Slab.boundedField (SUPT.native q).geometry W →
    ∀ (D : Fix2.SAND.SectorData (d := 3) (labelledGeometry q J))
      (L : Hamiltonian (LabelledSpace q J) (D.index (uncoloured J))),
    LinkedFieldModel q J W D L →
    ∀ (e : ℝ) (u : Jet (energy q).geometry J),
      weakEigenvector (energy q).geometry (radius (energy q)) J (fieldOnCell W) e u →
      ∀ f : RESID06.nativeCarrier q J, u.1 = f.val →
        carrierRestriction q J f ∈ Thermal.Sandwich.formDomain L ∧
        ∀ z ∈ Thermal.Sandwich.formDomain L,
          Thermal.Sandwich.formPair L z (carrierRestriction q J f) =
            (e : ℂ) * inner ℂ z (carrierRestriction q J f)

/-- The unaveraged path-kernel dictionary, including the named configuration laws,
zero extension, bridge representatives and the attractive-field sign. -/
def NativeFieldPathTransportStatement : Prop :=
  ∀ (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ),
    Thermal.Slab.boundedField (SUPT.native q).geometry W →
    ∀ f g : Scalar (energy q).geometry J,
      Integrable (fun XY : Defs.Paths.Configuration J (SUPT.length q) ×
          Defs.Paths.Configuration J (SUPT.length q) =>
        star (labelledRestriction q J g XY.1) *
          ((SUPT.colorPathKernel (SUPT.length q) (labelledGeometry q J) (uncoloured J)
            (labelledPotential q J W) (halfTime q) XY.1 XY.2).toReal : ℂ) *
          labelledRestriction q J f XY.2)
        (((labelledGeometry q J).law.restrict
          (colorAllowed (labelledGeometry q J) (uncoloured J))).prod
          ((labelledGeometry q J).law.restrict
            (colorAllowed (labelledGeometry q J) (uncoloured J)))) →
      (∫ XY : Config J × Config J,
        star (g XY.1) * labelledKernel q J W XY.1 XY.2 * f XY.2
        ∂(configLaw (energy q).geometry J).prod (configLaw (energy q).geometry J)) =
      ∫ XY : Defs.Paths.Configuration J (SUPT.length q) ×
          Defs.Paths.Configuration J (SUPT.length q),
        star (labelledRestriction q J g XY.1) *
          ((SUPT.colorPathKernel (SUPT.length q) (labelledGeometry q J) (uncoloured J)
            (labelledPotential q J W) (halfTime q) XY.1 XY.2).toReal : ℂ) *
          labelledRestriction q J f XY.2
        ∂((labelledGeometry q J).law.restrict
          (colorAllowed (labelledGeometry q J) (uncoloured J))).prod
          ((labelledGeometry q J).law.restrict
            (colorAllowed (labelledGeometry q J) (uncoloured J)))

end SFLean.Full.Contrib.RESID319
