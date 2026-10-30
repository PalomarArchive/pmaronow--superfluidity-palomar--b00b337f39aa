module

public import SFLean.Full.Contrib.CCAL.Kernels
public import SFLean.Full.Contrib.CCAL54.Dictionary

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.Contrib.CFIX
open SFLean.Full.Thermal.Energy

/-- The native and Euclidean domains both impose particle symmetry. -/
def ContainerJetDictionaryStatementV3 : Prop := CCAL54.ContainerJetDictionaryStatementV3

/-- The native and Euclidean domains both retain every particle label. -/
def LabelledContainerJetDictionaryStatementV3 : Prop :=
  CCAL54.LabelledContainerJetDictionaryStatementV3

/-- The coordinate action and each gradient are fixed for either symmetry choice. -/
def ContainerCoordinateDictionaryStatementV3 : Prop :=
  ∀ (U : Set Operators.R3) (r : ℝ) (j : ℕ) (boson : Bool),
    ∃ S : Scalar (.container (CCAL.pointEquiv ⁻¹' U)) j ≃ₗᵢ[ℂ] Operators.ContainerL2 j,
    ∃ J : Jet (.container (CCAL.pointEquiv ⁻¹' U)) j ≃L[ℂ] Operators.ContainerJet j,
      (∀ f, ∀ᵐ Z ∂Operators.ambientLaw j, S f Z = f (fun i c => Z (i,c))) ∧
      (∀ u, Operators.scalar (J u) = S u.1 ∧
        (∀ p, Operators.gradient (J u) p = S (u.2 p)) ∧
        Operators.kinetic (J u) = kinetic u) ∧
      (∀ u, u ∈ smoothCore (.container (CCAL.pointEquiv ⁻¹' U)) r j univ boson ↔
        J u ∈ CCAL54.euclideanSmoothCore j U r boson) ∧
      ∀ u, u ∈ formDomain (.container (CCAL.pointEquiv ⁻¹' U)) r j univ boson ↔
        J u ∈ CCAL54.euclideanFormDomain j U r boson

/-- The labelled coordinate dictionary in the literal Euclidean H-FK vocabulary. -/
def LabelledFoundationDictionaryStatementV3 : Prop :=
  ∀ (U : Set Operators.R3) (r : ℝ) (j : ℕ),
    ∃ S : Scalar (.container (CCAL.pointEquiv ⁻¹' U)) j ≃ₗᵢ[ℂ] BHYP.EuclideanL2 (Direction j),
    ∃ J : Jet (.container (CCAL.pointEquiv ⁻¹' U)) j ≃L[ℂ]
        Operators.FormJet (BHYP.EuclideanL2 (Direction j)) (Direction j),
      (∀ f, ∀ᵐ Z ∂BHYP.euclideanLaw (Direction j), S f Z = f (fun i c => Z (i,c))) ∧
      (∀ u, Operators.scalar (J u) = S u.1 ∧
        (∀ p, Operators.gradient (J u) p = S (u.2 p)) ∧
        Operators.kinetic (J u) = kinetic u) ∧
      ∀ u, u ∈ formDomain (.container (CCAL.pointEquiv ⁻¹' U)) r j univ false ↔
        J u ∈ BHYP.euclideanFormDomain (Direction j) (Operators.containerAllowed j U r)

/-- The physical Gibbs law uses the symmetric compact smooth closure. -/
def EquilibriumDictionaryStatementV3 : Prop :=
  CCAL.ConfigurationLawStatement → ContainerJetDictionaryStatementV3 →
  BHYP.FeynmanKacStatement → ∀ q : SUPC.Job, SUPC.ShapeRange q →
    parametersValid (CCAL.energyParameters q) →
    ∀ d : ThermalData (CCAL.energyParameters q).geometry,
      SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 (CCAL.energyParameters q) d →
      (equilibriumLaw (CCAL.energyParameters q) d).map (CCAL.configurationEquiv q.N) =
        SUPC.equilibrium q

/-- Scalar bounded-field heat is constructed on the labelled compact smooth closure. -/
def ContainerKernelStatementV3 : Prop :=
  LabelledContainerJetDictionaryStatementV3 → BHYP.FeynmanKacStatement →
    ∀ U : Set Operators.R3, geometryValid (.container (CCAL.pointEquiv ⁻¹' U)) →
      ∃ h : HeatKernelData (.container (CCAL.pointEquiv ⁻¹' U)),
        SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2
          (.container (CCAL.pointEquiv ⁻¹' U)) h ∧
        KernelPositivityStatement (.container (CCAL.pointEquiv ⁻¹' U)) h

/-- Projection traces are applied after the labelled heat construction. -/
def PositivePermutationStatementV3 : Prop :=
  ContainerKernelStatementV3 → CCAL.SymmetricTraceStatement → CCAL.DistinguishedTraceStatement →
    LabelledContainerJetDictionaryStatementV3 → BHYP.FeynmanKacStatement →
      ∀ q : SUPC.Job, SUPC.ShapeRange q →
        SFLean.Full.Fix2.THM1.PositivePermutationStatementV2 (CCAL.energyParameters q)

end SFLean.Full.Contrib.CFIX
