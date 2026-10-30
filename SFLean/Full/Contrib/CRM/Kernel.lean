module

public import SFLean.Full.Contrib.CRM.Spectral

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.CRM
open SFLean.Full.Thermal.Energy

def labelledJets (U : Set Point) (r : ℝ) (j : ℕ) :
    Set (SFLean.Full.Operators.FormJet (Scalar (.container U) j) (Direction j)) :=
  (fun u : Jet (.container U) j => SFLean.Full.Operators.makeJet u.1 u.2) ''
    formDomain (.container U) r j univ false

/-- The approved scalar theorem transported to the labelled compact smooth closure. -/
def LabelledFKStatement : Prop :=
  BHYP.FeynmanKacStatement → ∀ U : Set Point, geometryValid (.container U) →
    ∀ r j, 0 < r → BHYP.KernelEnergyStatement (configLaw (.container U) j)
      (labelledJets U r j) SFLean.Full.Operators.kinetic
      (fun t X Y => ((zeroKernel (.container U)).labelled r j (fun _ => 0) t.val X Y : ℂ)) 0

def NativeKernelBoundsStatement : Prop :=
  ∀ U : Set Point, geometryValid (.container U) → ∀ (r : ℝ) (j : ℕ) (u : ℝ),
    0 < r → 0 < u →
    (∀ X Y, SFLean.Full.Thermal.Slab.labelledKernel (pathGeometry (.container U)) j r u
      (ARM.toStart X) (ARM.toStart Y) ≠ ⊤) ∧
    Measurable (Function.uncurry ((zeroKernel (.container U)).labelled r j (fun _ => 0) u)) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X Y,
      (zeroKernel (.container U)).labelled r j (fun _ => 0) u X Y ≤ B

def NativePartitionSplitStatement : Prop :=
  NativeKernelBoundsStatement → ConfigurationLawStatement →
  ∀ q : SUPC.Job, parametersValid (energyParameters q) → ∀ j,
    SFLean.Full.Thermal.Slab.partitionAt (SUPC.native q).geometry j
      (radius (energyParameters q)) q.T.val⁻¹ = fullTrace (energyParameters q) j

def SymmetricTraceStatement : Prop :=
  LabelledFKStatement → NativeKernelBoundsStatement → ConfigurationLawStatement →
  BHYP.FeynmanKacStatement →
  ∀ q : SUPC.Job, parametersValid (energyParameters q) →
    (∃ d : ThermalData (energyParameters q).geometry,
      MinmaxBasisStatement (energyParameters q) d) →
    HeatSummabilityStatement (energyParameters q) →
    ∀ j, nonzeroSector (energyParameters q).geometry (radius (energyParameters q)) j →
      partition (energyParameters q) j (fun _ => 0) = fullTrace (energyParameters q) j

def DistinguishedTraceStatement : Prop :=
  LabelledFKStatement → NativeKernelBoundsStatement → ConfigurationLawStatement →
  BHYP.FeynmanKacStatement → DistinguishedMinmaxStatement →
  ∀ q : SUPC.Job, parametersValid (energyParameters q) → ∀ n E v,
    DistinguishedBasis (energyParameters q) n E v →
      distinguishedPartition (energyParameters q) (n+1) (fun _ => 0) =
        fixedTrace (energyParameters q) (n+1) (by omega)

end SFLean.Full.Contrib.CRM
