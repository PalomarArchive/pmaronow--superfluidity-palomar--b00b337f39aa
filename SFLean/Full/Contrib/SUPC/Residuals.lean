module

public import SFLean.Full.Contrib.SUPC.Foundations
public import SFLean.Full.Contrib.SUPC.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SFLean.Full.Contrib.SUPC
open SFLean.Full.Challenge.V2.Stiffness
open Paths SUPT

/-- Fixed-reference-radius positivity and particle removal on the physical domain. -/
def RemovalStatement : Prop :=
  BHYP.FeynmanKacStatement → ∀ s, BaseSpatial s → ∃ Ci D0 : ℝ,
    0 ≤ Ci ∧ 2 < D0 ∧ ∀ q, InRange s D0 q →
      SFLean.Full.Thermal.Slab.CanonicalPositivityStatement (native q) ∧
      SFLean.Full.Thermal.Slab.RemovalStatement (native q) Ci

/-- The upper bound includes cells that meet the wall, for every smaller sector. -/
def FieldDensityStatement : Prop :=
  BHYP.FeynmanKacStatement → RemovalStatement →
  ∀ s, BaseSpatial s → ∃ Cd D0 : ℝ, 0 < Cd ∧ 2 < D0 ∧
    ∀ q, InRange s D0 q → SFLean.Full.Thermal.Slab.CanonicalPositivityStatement (native q) ∧
      SFLean.Full.Thermal.Slab.FieldDensityStatement (native q) Cd

/-- Compatible numerical thresholds for the two equilibrium spatial tails. -/
def SpatialCalibrationStatement : Prop :=
  BHYP.FeynmanKacStatement → RemovalStatement → FieldDensityStatement →
    ∃ z, RateBudget z

/-- Normalization and the two endpoint laws, without occupation purification. -/
def SlabLawStatement : Prop :=
  BHYP.FeynmanKacStatement → ∀ s, GoodSpatialC s →
    ∃ D0 : ℝ, 2 < D0 ∧ ∀ q, InRange s D0 q →
      0 < Paths.containerPartition q.N (length q) (q.alpha/density q) q.shape (betaOf q.T) ∧
      Paths.containerPartition q.N (length q) (q.alpha/density q) q.shape (betaOf q.T) ≠ ⊤ ∧
      IsProbabilityMeasure (slab q) ∧
      (slab q).map (fun x => x zeroTime) = equilibrium q ∧
      (slab q).map (fun x => x oneTime) = equilibrium q

/-- Euclidean endpoint events and the frozen marked statistics are measurable. -/
def ObservableMeasurabilityStatement : Prop :=
  ∀ s, GoodSpatialC s → ∀ q, InRange s 3 q →
    (∀ A : Finset (Fin 3 → ℤ),
      MeasurableSet {X | ∀ v ∈ A, low s q v X} ∧
      MeasurableSet {X | ∀ v ∈ A, close s q v X}) ∧
    ∀ E A, Measurable (statistic s q E A)

/-- The wall marked moment, for all lattice cells, before the six tests. -/
def MarkedMomentStatement : Prop :=
  BHYP.FeynmanKacStatement → RemovalStatement → FieldDensityStatement →
  SUPT.FreeCutoffStatement → SlabLawStatement → ∀ s, GoodSpatialC s →
    ∃ k : SFLean.Full.Thermal.Slab.KernelConstants, ∃ C C0 : ℝ,
      SFLean.Full.Thermal.Slab.kernelConstantsValid k ∧ 0 < C ∧ 0 < C0 ∧
      ∀ q, InRange s 3 q →
        SFLean.Full.Thermal.Slab.scaleRanges (spatial s) (native q) →
        k.floor q.t.val ≤ density q → ∀ E lam A, 0 < lam →
          SFLean.Full.Thermal.Slab.smallness k (native q) E lam C0 →
          (∫⁻ x, ENNReal.ofReal (Real.exp (lam*statistic s q E A x)) ∂slab q) ≤
            ENNReal.ofReal (Real.exp ((C*density q*
              SFLean.Full.Thermal.Slab.weightedEta k (native q) E lam +
              SFLean.Full.Thermal.Slab.remainder k (native q) C)*A.card))

end SFLean.Full.Contrib.SUPC
