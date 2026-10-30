module

public import SFLean.Full.Contrib.SUPC.Residuals
public import SFLean.Full.Contrib.SUPC.BulkScaling
public import SFLean.Full.Contrib.ARM.Ratio

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.Contrib.CRM
open SFLean.Full.Thermal.Energy

def coordinates (U : Set SFLean.Full.Defs.Paths.R3) : Set Point :=
  WithLp.toLp 2 ⁻¹' U

def energyParameters (q : SUPC.Job) : Parameters :=
  ⟨.container (coordinates (SUPC.region q)), q.N, q.alpha, q.T.val⟩

def pathGeometry : Geometry → SFLean.Full.Thermal.Slab.Geometry
  | .torus L => .torus L
  | .container U => .container (WithLp.ofLp ⁻¹' U)

def zeroKernel (g : Geometry) : HeatKernelData g where
  labelled := fun r j _ u X Y =>
    (SFLean.Full.Thermal.Slab.labelledKernel (pathGeometry g) j r u
      (ARM.toStart X) (ARM.toStart Y)).toReal

def fullTrace (p : Parameters) (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Nat.factorial j : ℝ)⁻¹) *
    ∑ π : Equiv.Perm (Fin j), ∫⁻ X : Config j,
      ENNReal.ofReal (splitKernel p.geometry (zeroKernel p.geometry) (radius p)
        j (fun _ => 0) p.T⁻¹ X (fun i => X (π i))) ∂configLaw p.geometry j

def fixedTrace (p : Parameters) (j : ℕ) (hj : 1 ≤ j) : ℝ≥0∞ :=
  ENNReal.ofReal ((Nat.factorial (j-1) : ℝ)⁻¹) *
    ∑ π : Equiv.Perm (Fin (j-1)), ∫⁻ X : Config j,
      ENNReal.ofReal (splitKernel p.geometry (zeroKernel p.geometry) (radius p)
        j (fun _ => 0) p.T⁻¹ X (fixNewPermutation j hj π X)) ∂configLaw p.geometry j

def ConfigurationLawStatement : Prop :=
  ∀ (U : Set Point) (j : ℕ),
    (configLaw (.container U) j).map ARM.toStart =
      SFLean.Full.Thermal.Slab.positionLaw (pathGeometry (.container U)) j

def PermutationSubsumStatement : Prop :=
  ∀ (p : Parameters) (n : ℕ), fixedTrace p (n+1) (by omega) ≤
    ((n+1 : ℕ) : ℝ≥0∞) * fullTrace p (n+1)

def FieldWeightComparisonStatement : Prop :=
  ∀ (p : SFLean.Full.Thermal.Slab.Parameters), 0 < p.T → ∀ j W,
    SFLean.Full.Thermal.Slab.boundedField p.geometry W →
      SFLean.Full.Thermal.Slab.partitionAt p.geometry j
          (SFLean.Full.Thermal.Slab.radius p) (SFLean.Full.Thermal.Slab.beta p) ≤
        SFLean.Full.Thermal.Slab.fieldPartition p j W ∧
      SFLean.Full.Thermal.Slab.fieldPartition p j W ≤
        ENNReal.ofReal (Real.exp (p.T⁻¹*(j : ℝ))) *
          SFLean.Full.Thermal.Slab.partitionAt p.geometry j
            (SFLean.Full.Thermal.Slab.radius p) (SFLean.Full.Thermal.Slab.beta p)

end SFLean.Full.Contrib.CRM
