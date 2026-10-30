module

public import SFLean.Full.Contrib.ASLB.Dict

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.ASLB
open SFLean.Full.Challenge.V2.Stiffness
open SFLean.Full.Defs.Paths

def BridgeMeasurableStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (u : Duration),
    Measurable (fun p : Configuration N L × Configuration N L =>
      survivingBridge N L a u p.1 p.2)

def BridgeEndpointStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (u : Duration) (X Y : Configuration N L),
    ∀ᵐ x ∂survivingBridge N L a u X Y, x zeroTime = X ∧ x oneTime = Y

def KernelMeasurableStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (u : Duration),
    Measurable (fun p : Configuration N L × Configuration N L =>
      killedKernel N L a u p.1 p.2) ∧
    Measurable (fun p : Configuration N L × Configuration N L =>
      symmetrizedKernel N L a u p.1 p.2)

def KernelSymmetryStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (u : Duration) (X Y : Configuration N L),
    killedKernel N L a u X Y = killedKernel N L a u Y X ∧
    symmetrizedKernel N L a u X Y = symmetrizedKernel N L a u Y X

def KernelFiniteStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (u : Duration) (X Y : Configuration N L),
    symmetrizedKernel N L a u X Y ≠ ⊤

def KernelCovarianceStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (u : Duration) (X Y : Configuration N L)
    (π : Equiv.Perm (Fin N)),
    killedKernel N L a u (fun i => X (π i)) (fun i => Y (π i)) =
      killedKernel N L a u X Y

def LabelledConvolutionStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (u v : Duration) (X Z : Configuration N L),
    (∫⁻ Y, killedKernel N L a u X Y * killedKernel N L a v Y Z
      ∂torusLebesgue N L) = killedKernel N L a (sumTime u v) X Z

/-- One symmetric factor retains exactly one permutation average. -/
def MixedConvolutionStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (u v : Duration) (X Z : Configuration N L),
    (∫⁻ Y, killedKernel N L a u X Y * symmetrizedKernel N L a v Y Z
      ∂torusLebesgue N L) = symmetrizedKernel N L a (sumTime u v) X Z

def PartitionBoundsStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (u : Duration), 0 < a →
    (allowed N L a).Nonempty →
    0 < Paths.partition N L a u ∧ Paths.partition N L a u ≠ ⊤

/-- A geometric packing threshold, independent of the thermal window and time. -/
def PackingStatement : Prop :=
  ∀ s, SUPT.GoodSpatial s → ∃ D0 : ℝ, 2 < D0 ∧
    ∀ q, SUPT.InRange s D0 q →
      (allowed q.N (SUPT.length q) (q.alpha/SUPT.density q)).Nonempty

end SFLean.Full.Contrib.ASLB
