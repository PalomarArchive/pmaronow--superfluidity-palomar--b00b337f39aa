module

public import SFLean.Full.Contrib.CSLB.Dict

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.CSLB
open SFLean.Full.Challenge.V2.Stiffness
open SFLean.Full.Defs.Paths

def BridgeMeasurableStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3), IsOpen Ω → ∀ u : Duration,
    Measurable (fun p : Start N × Start N => survivingBridge N L a Ω u p.1 p.2)

def BridgeEndpointStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (u : Duration) (X Y : Start N),
    ∀ᵐ x ∂survivingBridge N L a Ω u X Y, x zeroTime = X ∧ x oneTime = Y

def KernelMeasurableStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3), IsOpen Ω → ∀ u : Duration,
    Measurable (fun p : Start N × Start N => containerKernel N L a Ω u p.1 p.2) ∧
    Measurable (fun p : Start N × Start N => containerSymmetricKernel N L a Ω u p.1 p.2)

def KernelSymmetryStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3), IsOpen Ω →
    ∀ (u : Duration) (X Y : Start N),
      containerKernel N L a Ω u X Y = containerKernel N L a Ω u Y X ∧
      containerSymmetricKernel N L a Ω u X Y = containerSymmetricKernel N L a Ω u Y X

def KernelFiniteStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (u : Duration) (X Y : Start N),
    containerSymmetricKernel N L a Ω u X Y ≠ ⊤

def KernelCovarianceStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3), IsOpen Ω →
    ∀ (u : Duration) (X Y : Start N) (π : Equiv.Perm (Fin N)),
      containerKernel N L a Ω u (fun i => X (π i)) (fun i => Y (π i)) =
        containerKernel N L a Ω u X Y

def LabelledConvolutionStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3), IsOpen Ω →
    ∀ (u v : Duration) (X Z : Start N),
      (∫⁻ Y, containerKernel N L a Ω u X Y * containerKernel N L a Ω v Y Z
        ∂configurationLebesgue N) = containerKernel N L a Ω (ASLB.sumTime u v) X Z

def MixedConvolutionStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3), IsOpen Ω →
    ∀ (u v : Duration) (X Z : Start N),
      (∫⁻ Y, containerKernel N L a Ω u X Y * containerSymmetricKernel N L a Ω v Y Z
        ∂configurationLebesgue N) = containerSymmetricKernel N L a Ω (ASLB.sumTime u v) X Z

def PartitionBoundsStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (u : Duration),
    0 < N → 0 < a → IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty →
    (containerAllowed N L a Ω).Nonempty →
      0 < Paths.containerPartition N L a Ω u ∧ Paths.containerPartition N L a Ω u ≠ ⊤

def PackingStatement : Prop :=
  ∀ s, SUPC.GoodSpatialC s → ∃ D0 : ℝ, 2 < D0 ∧
    ∀ q, SUPC.InRange s D0 q →
      (containerAllowed q.N (SUPC.length q) (q.alpha/SUPC.density q) q.shape).Nonempty

end SFLean.Full.Contrib.CSLB
