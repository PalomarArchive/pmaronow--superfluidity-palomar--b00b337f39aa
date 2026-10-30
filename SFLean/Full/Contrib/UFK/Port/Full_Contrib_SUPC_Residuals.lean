module

public import SFLean.Full.Contrib.SUPC.Residuals
public import SFLean.W.UFK.Base

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.SUPC


open MeasureTheory Set
open scoped ENNReal
open SFLean.Full.Challenge.V2.Stiffness
open Paths SUPT

/-- Fixed-reference-radius positivity and particle removal on the physical domain. -/
def P_Contrib_SUPC_RemovalStatement : Prop :=
  SFLean.Full.Contrib.UFK.BasisStatement → ∀ s, _root_.SFLean.Full.Contrib.SUPT.BaseSpatial s → ∃ Ci D0 : ℝ,
    0 ≤ Ci ∧ 2 < D0 ∧ ∀ q, _root_.SFLean.Full.Contrib.SUPC.InRange s D0 q →
      _root_.SFLean.Full.Thermal.Slab.CanonicalPositivityStatement (_root_.SFLean.Full.Contrib.SUPC.native q) ∧
      _root_.SFLean.Full.Thermal.Slab.RemovalStatement (_root_.SFLean.Full.Contrib.SUPC.native q) Ci

/-- The upper bound includes cells that meet the wall, for every smaller sector. -/
def P_Contrib_SUPC_FieldDensityStatement : Prop :=
  SFLean.Full.Contrib.UFK.BasisStatement → SFLean.Full.Contrib.UFK.P_Contrib_SUPC_RemovalStatement →
  ∀ s, _root_.SFLean.Full.Contrib.SUPT.BaseSpatial s → ∃ Cd D0 : ℝ, 0 < Cd ∧ 2 < D0 ∧
    ∀ q, _root_.SFLean.Full.Contrib.SUPC.InRange s D0 q → _root_.SFLean.Full.Thermal.Slab.CanonicalPositivityStatement (_root_.SFLean.Full.Contrib.SUPC.native q) ∧
      _root_.SFLean.Full.Thermal.Slab.FieldDensityStatement (_root_.SFLean.Full.Contrib.SUPC.native q) Cd

/-- Compatible numerical thresholds for the two equilibrium spatial tails. -/
def P_Contrib_SUPC_SpatialCalibrationStatement : Prop :=
  SFLean.Full.Contrib.UFK.BasisStatement → SFLean.Full.Contrib.UFK.P_Contrib_SUPC_RemovalStatement → SFLean.Full.Contrib.UFK.P_Contrib_SUPC_FieldDensityStatement →
    ∃ z, _root_.SFLean.Full.Contrib.SUPC.RateBudget z

/-- Normalization and the two endpoint laws, without occupation purification. -/
def P_Contrib_SUPC_SlabLawStatement : Prop :=
  SFLean.Full.Contrib.UFK.BasisStatement → ∀ s, _root_.SFLean.Full.Contrib.SUPC.GoodSpatialC s →
    ∃ D0 : ℝ, 2 < D0 ∧ ∀ q, _root_.SFLean.Full.Contrib.SUPC.InRange s D0 q →
      0 < _root_.SFLean.Full.Challenge.V2.Stiffness.Paths.containerPartition q.N (_root_.SFLean.Full.Contrib.SUPC.length q) (q.alpha/_root_.SFLean.Full.Contrib.SUPC.density q) q.shape (_root_.SFLean.Full.Challenge.V2.Stiffness.betaOf q.T) ∧
      _root_.SFLean.Full.Challenge.V2.Stiffness.Paths.containerPartition q.N (_root_.SFLean.Full.Contrib.SUPC.length q) (q.alpha/_root_.SFLean.Full.Contrib.SUPC.density q) q.shape (_root_.SFLean.Full.Challenge.V2.Stiffness.betaOf q.T) ≠ ⊤ ∧
      _root_.MeasureTheory.IsProbabilityMeasure (_root_.SFLean.Full.Contrib.SUPC.slab q) ∧
      (_root_.SFLean.Full.Contrib.SUPC.slab q).map (fun x => x _root_.SFLean.Full.Challenge.V2.Stiffness.Paths.zeroTime) = _root_.SFLean.Full.Contrib.SUPC.equilibrium q ∧
      (_root_.SFLean.Full.Contrib.SUPC.slab q).map (fun x => x _root_.SFLean.Full.Challenge.V2.Stiffness.Paths.oneTime) = _root_.SFLean.Full.Contrib.SUPC.equilibrium q

/-- The wall marked moment, for all lattice cells, before the six tests. -/
def P_Contrib_SUPC_MarkedMomentStatement : Prop :=
  SFLean.Full.Contrib.UFK.BasisStatement → SFLean.Full.Contrib.UFK.P_Contrib_SUPC_RemovalStatement → SFLean.Full.Contrib.UFK.P_Contrib_SUPC_FieldDensityStatement →
  _root_.SFLean.Full.Contrib.SUPT.FreeCutoffStatement → SFLean.Full.Contrib.UFK.P_Contrib_SUPC_SlabLawStatement → ∀ s, _root_.SFLean.Full.Contrib.SUPC.GoodSpatialC s →
    ∃ k : _root_.SFLean.Full.Thermal.Slab.KernelConstants, ∃ C C0 : ℝ,
      _root_.SFLean.Full.Thermal.Slab.kernelConstantsValid k ∧ 0 < C ∧ 0 < C0 ∧
      ∀ q, _root_.SFLean.Full.Contrib.SUPC.InRange s 3 q →
        _root_.SFLean.Full.Thermal.Slab.scaleRanges (_root_.SFLean.Full.Contrib.SUPT.spatial s) (_root_.SFLean.Full.Contrib.SUPC.native q) →
        k.floor q.t.val ≤ _root_.SFLean.Full.Contrib.SUPC.density q → ∀ E lam A, 0 < lam →
          _root_.SFLean.Full.Thermal.Slab.smallness k (_root_.SFLean.Full.Contrib.SUPC.native q) E lam C0 →
          (∫⁻ x, _root_.ENNReal.ofReal (_root_.Real.exp (lam*_root_.SFLean.Full.Contrib.SUPC.statistic s q E A x)) ∂_root_.SFLean.Full.Contrib.SUPC.slab q) ≤
            _root_.ENNReal.ofReal (_root_.Real.exp ((C*_root_.SFLean.Full.Contrib.SUPC.density q*
              _root_.SFLean.Full.Thermal.Slab.weightedEta k (_root_.SFLean.Full.Contrib.SUPC.native q) E lam +
              _root_.SFLean.Full.Thermal.Slab.remainder k (_root_.SFLean.Full.Contrib.SUPC.native q) C)*A.card))

end SFLean.Full.Contrib.UFK
