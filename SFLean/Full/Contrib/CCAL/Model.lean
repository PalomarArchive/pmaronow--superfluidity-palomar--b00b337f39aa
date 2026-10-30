module

public import SFLean.Full.Contrib.CCAL.Shared
public import SFLean.Full.Contrib.SUPC.BulkScaling
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.Contrib.CCAL
open SFLean.Full.Challenge.V2.Stiffness
open Paths
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def pointEquiv : Point ≃L[ℝ] R3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm

def region (q : SUPC.Job) : Set Point := pointEquiv ⁻¹' SUPC.region q

def energyParameters (q : SUPC.Job) : Parameters :=
  ⟨.container (region q), q.N, q.alpha, q.T.val⟩

def configurationEquiv (j : ℕ) : Config j ≃ᵐ Paths.Start j :=
  MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.toLp 2 Point

/-- Physical Lebesgue transport, independent of shape and particle count. -/
def ConfigurationLawStatement : Prop :=
  ∀ (U : Set R3) (j : ℕ),
    MeasurePreserving (configurationEquiv j)
      (configLaw (.container (pointEquiv ⁻¹' U)) j) (Paths.configurationLebesgue j)

/-- The open-shape and named-volume binding needed by the physical parameters. -/
def OpenGeometryStatement : Prop :=
  ∀ q : SUPC.Job, SUPC.ShapeRange q →
    geometryValid (energyParameters q).geometry ∧
      size (energyParameters q).geometry = SFLean.Full.Thermal.Slab.physicalVolume (SUPC.native q).geometry

/-- Depth 64 supplies complete native cells and a count bounded by physical volume. -/
def InteriorGeometryStatement : Prop :=
  ∀ q : SUPC.Job, SUPC.ShapeRange q → ∀ A : Finset Site, SUPC.sites q A →
    interiorSites (energyParameters q).geometry A ∧ (A.card : ℝ) ≤ size (energyParameters q).geometry

/-- Native compact smooth jets and the fixed Euclidean Dirichlet graph closure. -/
def ContainerJetDictionaryStatement : Prop :=
  ∀ (U : Set R3) (r : ℝ) (j : ℕ), IsOpen U → Bornology.IsBounded U →
    ∃ S : Scalar (.container (pointEquiv ⁻¹' U)) j ≃ₗᵢ[ℂ] Operators.ContainerL2 j,
    ∃ J : Jet (.container (pointEquiv ⁻¹' U)) j ≃L[ℂ] Operators.ContainerJet j,
      (∀ u, Operators.scalar (J u) = S u.1 ∧ Operators.kinetic (J u) = kinetic u) ∧
      ∀ u, u ∈ formDomain (.container (pointEquiv ⁻¹' U)) r j univ false ↔
        J u ∈ Operators.containerFormDomain j U r

/-- The zero-field physical law binding, after the form and named-law dictionaries. -/
def EquilibriumDictionaryStatement : Prop :=
  ConfigurationLawStatement → ContainerJetDictionaryStatement →
  BHYP.FeynmanKacStatement → ∀ q : SUPC.Job, SUPC.ShapeRange q →
    parametersValid (energyParameters q) →
    ∀ d : ThermalData (energyParameters q).geometry,
      SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 (energyParameters q) d →
      (equilibriumLaw (energyParameters q) d).map (configurationEquiv q.N) = SUPC.equilibrium q

def CellDictionaryStatement : Prop :=
  ∀ (q : SUPC.Job) (v : Site) (X : Config q.N),
    cellCount (energyParameters q).geometry Finset.univ v X =
      (containerStarts v (configurationEquiv q.N X)).card

def CloseDictionaryStatement : Prop :=
  ∀ (s : SpatialData) (q : SUPC.Job), SUPC.ShapeRange q → ∀ (v : Site) (X : Config q.N),
    closeCount (energyParameters q).geometry v (scale (energyParameters q) s.b) X =
      (containerClose (Thermal.closeScale (SUPC.params s q 0)) v (configurationEquiv q.N X)).card

def SpatialEventMeasurabilityStatement : Prop :=
  ∀ (s : SpatialData) (q : SUPC.Job) (A : Finset Site),
    MeasurableSet {X | ∀ v ∈ A, SUPC.low s q v X} ∧
    MeasurableSet {X | ∀ v ∈ A, SUPC.close s q v X}

/-- Normalize a genuine bulk cutoff in the Euclidean coordinate chart. -/
def BulkOrbitalNormalizationStatement : Prop :=
  ∀ (U : Set R3) (g : R3 → ℝ), IsOpen U → Bornology.IsBounded U → U.Nonempty →
    BulkCutoff U g → cutoffEnergy g ≤ 1 →
    ∃ w : Orbital, w.value = (fun x => g (pointEquiv x) /
        Real.sqrt (∫ y, g y ^ 2 ∂Paths.euclideanLebesgue)) ∧
      orbitalValid (.container (pointEquiv ⁻¹' U)) w ∧
      w.bound ≤ 2 / size (.container (pointEquiv ⁻¹' U)) ∧ w.cost ≤ 1

def ShapeOrbitalStatement : Prop :=
  BulkOrbitalNormalizationStatement → ∀ q : SUPC.Job, SUPC.ShapeRange q →
    VolumeOrbitalStatement (energyParameters q)

end SFLean.Full.Contrib.CCAL
