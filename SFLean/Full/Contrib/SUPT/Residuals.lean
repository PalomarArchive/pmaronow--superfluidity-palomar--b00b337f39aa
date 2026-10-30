module

public import SFLean.Full.Contrib.SUPT.Spatial

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.Contrib.SUPT
open SFLean.Full.Challenge.V2.Stiffness
open Paths

/-- Fixed-radius removal, including all smaller particle sectors and the vacuum. -/
def RemovalStatement : Prop :=
  ScalarFKStatement → ProductTraceStatement → EntropySSAStatement →
  ∀ s, BaseSpatial s → ∃ Ci D0 : ℝ, 0 ≤ Ci ∧ 2 < D0 ∧
    ∀ q, InRange s D0 q → SFLean.Full.Thermal.Slab.CanonicalPositivityStatement (native q) ∧
      SFLean.Full.Thermal.Slab.RemovalStatement (native q) Ci

/-- Cell density in all bounded attractive fields at the original reference radius. -/
def FieldDensityStatement : Prop :=
  ScalarFKStatement → ProductTraceStatement → EntropySSAStatement → RemovalStatement →
  ∀ s, BaseSpatial s → ∃ Cd D0 : ℝ, 0 < Cd ∧ 2 < D0 ∧
    ∀ q, InRange s D0 q → SFLean.Full.Thermal.Slab.CanonicalPositivityStatement (native q) ∧
      SFLean.Full.Thermal.Slab.FieldDensityStatement (native q) Cd

/-- Spatial threshold selection is separated from the existence of a numerical tuple. -/
def SpatialCalibrationStatement : Prop :=
  ScalarFKStatement → ProductTraceStatement → EntropySSAStatement → MixtureDPIStatement →
  RemovalStatement → FieldDensityStatement → ∃ z, RateBudget z

/-- Minimal slab purification: normalization and its two equilibrium endpoints. -/
def SlabLawStatement : Prop :=
  ScalarFKStatement → ProductTraceStatement → ∀ s, GoodSpatial s →
    ∃ D0 : ℝ, 2 < D0 ∧ ∀ q, InRange s D0 q →
      0 < Paths.partition q.N (length q) (q.alpha/density q) (betaOf q.T) ∧
      Paths.partition q.N (length q) (q.alpha/density q) (betaOf q.T) ≠ ⊤ ∧
      IsProbabilityMeasure (slab q) ∧
      (slab q).map (fun x => x zeroTime) = equilibrium q ∧
      (slab q).map (fun x => x oneTime) = equilibrium q

/-- Polynomial regularity tails and Gaussian confinement for the free paths. -/
def FreeCutoffStatement : Prop :=
  ∀ s, BaseSpatial s → SFLean.Full.Thermal.Slab.FreeCutoffsStatement (spatial s)

/-- The observable dictionary includes the selected torus lift. -/
def ObservableMeasurabilityStatement : Prop :=
  ∀ s, GoodSpatial s → ∀ q, InRange s 3 q →
    (∀ A : Finset (Fin 3 → Fin q.K.val),
      MeasurableSet {X | ∀ v ∈ A, low s q v X} ∧
      MeasurableSet {X | ∀ v ∈ A, close s q v X}) ∧
    ∀ E A, Measurable (statistic s q E A)

/-- The scalar Gaussian series at the actual positive decay constants. -/
def GaussianEtaStatement : Prop :=
  ∀ k : SFLean.Full.Thermal.Slab.KernelConstants,
    SFLean.Full.Thermal.Slab.kernelConstantsValid k →
      SFLean.Full.Thermal.Slab.GaussianEtaSumStatement k

def GaussianGapStatement : Prop := SFLean.Full.Thermal.Slab.GaussianGapSeriesStatement

/-- Proposition B.3 on the physical slab, before any certificate test is used. -/
def MarkedMomentStatement : Prop :=
  ScalarFKStatement → ProductTraceStatement → EntropySSAStatement →
  RemovalStatement → FieldDensityStatement →
  FreeCutoffStatement → SlabLawStatement → ∀ s, GoodSpatial s →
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

end SFLean.Full.Contrib.SUPT
