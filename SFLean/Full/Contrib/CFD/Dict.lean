module

public import SFLean.Full.Contrib.CFD.Model

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CFD
open SFLean.Full.Thermal.Energy

def ParameterDictionaryStatement : Prop :=
  ∀ s, SUPT.BaseSpatial s → ∀ q, SUPC.InRange s 3 q →
    parametersValid (energy q) ∧ alphaWindow (energy q) s.alpha0 ∧
      temperatureWindow .logarithmic (energy q) s.alpha0

/-- This law dictionary is shared by both geometries, including the vacuum. -/
def ConfigurationLawStatement : Prop :=
  ∀ p : Parameters, ∀ J : ℕ,
    MeasurePreserving (configEquiv J) (configLaw p.geometry J)
      (Thermal.Slab.positionLaw (physical p).geometry J)

def CellDictionaryStatement : Prop :=
  ∀ q : SUPC.Job, ∀ J (A : Finset Site),
    Thermal.Spatial.sitesValid (energy q).geometry A ∧
    ∀ X : Config J,
      (∑ v ∈ A, (Thermal.Slab.count (SUPC.native q).geometry v
        (configEquiv J X) : ℝ)) = Thermal.Spatial.cellTotal (energy q).geometry A X

/-- Coordinate transport of compact smooth closures on arbitrary open sets. -/
def ContainerCoreStatement : Prop :=
  ∀ U : Set Defs.Paths.R3, IsOpen U → ∀ r j,
    ∃ S : Scalar (.container (pointEquiv ⁻¹' U)) j ≃ₗᵢ[ℂ] Operators.ContainerL2 j,
    ∃ J : Jet (.container (pointEquiv ⁻¹' U)) j ≃L[ℂ] Operators.ContainerJet j,
      (∀ u, Operators.scalar (J u) = S u.1 ∧ Operators.kinetic (J u) = kinetic u) ∧
      (∀ u, ∀ᵐ X ∂Operators.ambientLaw j,
        S u X = u (fun i c => X (i,c))) ∧
      (∀ u, u ∈ smoothCore (.container (pointEquiv ⁻¹' U)) r j univ true ↔
        J u ∈ Operators.containerSmoothJets j U r) ∧
      ∀ u, u ∈ formDomain (.container (pointEquiv ⁻¹' U)) r j univ true ↔
        J u ∈ Operators.containerFormDomain j U r

def WeakBasisStatement : Prop :=
  ∀ p : Parameters, parametersValid p → Fix2.THM1.WeakEigenbasisStatementV2 p

def MinmaxIdentificationStatement : Prop :=
  ∀ (p : Parameters) (e : SpectralWitness p.geometry),
    Thermal.Energy.MinmaxIdentificationStatement p e

def VacuumStatement : Prop :=
  ∀ p : Parameters, ∃ u : Jet p.geometry 0,
    u ∈ formDomain p.geometry (radius p) 0 univ true ∧ ‖u.1‖ = 1 ∧ kinetic u = 0

def FieldRowsStatement : Prop :=
  BHYP.FeynmanKacStatement → ContainerCoreStatement →
    ∀ q : SUPC.Job, parametersValid (energy q) →
    ∀ d : ThermalData (energy q).geometry, MinmaxBasisStatement (energy q) d →
    HeatSummabilityStatement (energy q) → rowsAt (energy q) d

def FieldConvolutionStatement : Prop :=
  BHYP.FeynmanKacStatement → ∀ q : SUPC.Job, parametersValid (energy q) →
    convolutionAt (energy q)

/-- Spectral diagonal normalization is independent of the physical geometry. -/
def FieldGibbsLawStatement : Prop :=
  ∀ p : Parameters, parametersValid p →
    ∀ d : ThermalData p.geometry, MinmaxBasisStatement p d →
    Fix2.THM1.VacuumNormalizationStatementV2 p d → HeatSummabilityStatement p →
    Thermal.Energy.GibbsStateStatement p d → rowsAt p d → convolutionAt p →
    (∀ J, MeasurePreserving (configEquiv J) (configLaw p.geometry J)
      (Thermal.Slab.positionLaw (physical p).geometry J)) →
    ∀ J, J ≤ p.N → nonzeroSector p.geometry (radius p) J →
    ∀ W, Thermal.Slab.boundedField (physical p).geometry W →
      (positionLaw (gibbs p d J (fieldOnCell W))).map (configEquiv J) =
        Thermal.Slab.fieldEquilibrium (physical p) J W

def HeatComparisonStatement : Prop := AFD.HeatComparisonStatement
def KineticEntropyStatement : Prop := AFD.KineticEntropyStatement

def GibbsStateStatement : Prop :=
  KineticEntropyStatement → ∀ (p : Parameters) (d : ThermalData p.geometry),
    Fix2.THM1.GibbsStateStatementV2 p d

def GibbsEqualityStatement : Prop :=
  ∀ (p : Parameters) (d : ThermalData p.geometry), Fix2.THM1.GibbsEqualityStatementV2 p d

def GibbsVariationStatement : Prop :=
  ∀ p : Parameters, parametersValid p → Thermal.Energy.GibbsVariationStatement p

end SFLean.Full.Contrib.CFD
