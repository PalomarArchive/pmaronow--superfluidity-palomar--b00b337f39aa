module

public import SFLean.Full.Contrib.CRM.Kernel

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.Contrib.CRM
open SFLean.Full.Thermal.Energy

def flatten (j : ℕ) (X : Config j) : BHYP.Euclidean (Direction j) :=
  WithLp.toLp 2 (fun p => X p.1 p.2)

def flatDomain (U : Set Point) (r : ℝ) (j : ℕ) : Set (BHYP.Euclidean (Direction j)) :=
  flatten j '' allowed (.container U) r j univ

def FlatLawStatement : Prop :=
  ∀ (U : Set Point) (j : ℕ), MeasurePreserving (flatten j)
    (configLaw (.container U) j) (BHYP.euclideanLaw (Direction j))

/-- Coordinate changes preserve the compact smooth graph closure, including empty domains. -/
def EuclideanJetTransportStatement : Prop :=
  FlatLawStatement → ∀ U : Set Point, geometryValid (.container U) → ∀ r j, 0 < r →
    IsOpen (flatDomain U r j) ∧
    ∃ S : Scalar (.container U) j ≃ₗᵢ[ℂ] BHYP.EuclideanL2 (Direction j),
    ∃ J : Jet (.container U) j ≃L[ℂ]
        SFLean.Full.Operators.FormJet (BHYP.EuclideanL2 (Direction j)) (Direction j),
      (∀ f : Scalar (.container U) j,
        ∀ᵐ X ∂configLaw (.container U) j, S f (flatten j X) = f X) ∧
      (∀ u, SFLean.Full.Operators.scalar (J u) = S u.1 ∧
        SFLean.Full.Operators.kinetic (J u) = kinetic u) ∧
      J '' formDomain (.container U) r j univ false =
        BHYP.euclideanFormDomain (Direction j) (flatDomain U r j)

/-- Literal noise and Gaussian endpoint factors under the same coordinate change. -/
def BridgeKernelTransportStatement : Prop :=
  NativeKernelBoundsStatement → ∀ U : Set Point, geometryValid (.container U) →
    ∀ r j, 0 < r → ∀ t : SFLean.Full.Defs.Paths.Duration, ∀ X Y : Config j,
      ((zeroKernel (.container U)).labelled r j (fun _ => 0) t.val X Y : ℂ) =
        BHYP.euclideanKernel (Direction j) (fun _ => 1) (flatDomain U r j) (fun _ => 0)
          t (flatten j X) (flatten j Y)

/-- Transport the supplied scalar semigroup along the two concrete dictionaries. -/
def LabelledFKTransportStatement : Prop :=
  FlatLawStatement → EuclideanJetTransportStatement → BridgeKernelTransportStatement →
    NativeKernelBoundsStatement → LabelledFKStatement

theorem labelledFK_of_leaves (hflat : FlatLawStatement) (hjet : EuclideanJetTransportStatement)
    (hbridge : BridgeKernelTransportStatement) (hbounds : NativeKernelBoundsStatement)
    (htransport : LabelledFKTransportStatement) : LabelledFKStatement :=
  htransport hflat hjet hbridge hbounds

end SFLean.Full.Contrib.CRM
