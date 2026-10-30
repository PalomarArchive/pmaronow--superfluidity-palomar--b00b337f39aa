module

public import SFLean.Full.Contrib.AMM.Model
public import SFLean.Full.Fix2.THM2.Kernel
public import SFLean.Full.Thermal.Slab.MarkovNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.AMM
open Thermal.Slab

def ExitLaplaceReductionStatement : Prop :=
  FreeLawProbabilityStatement → GaussianMaximumStatement → StrongMarkovExitStatement →
    ExitLaplaceStatement

def BinGeometryReductionStatement : Prop :=
  ExitCountFiniteStatement → ∀ j, Fix2.THM2.BinGeometryStatementV2 j

def ExitKernelSelectionStatement : Prop :=
  ExitLaplaceStatement → ∀ s : Spatial, Fix2.THM2.kernelEstimateSelection s
    (fun k => ∀ j, kernelJobValid s k j →
      unmarkedKernel s j ≤ ENNReal.ofReal
        (k.C*j.q.t^(-3/2 : ℝ)*Real.exp (-k.c*(j.n:ℝ)^2/j.q.t)))

def RareKernelSelectionStatement : Prop :=
  GaussianMaximumStatement → ∀ s : Spatial, FreeCutoffsStatement s →
    Fix2.THM2.kernelEstimateSelection s (fun k => ∀ j, kernelJobValid s k j →
      unmarkedKernel s j ≤ ENNReal.ofReal (k.C*j.q.t^(-3/2 : ℝ)*epsilon k j.q j.E))

def TubeSelectionStatement : Prop :=
  ConfinementStatement → ∀ s : Spatial, Fix2.THM2.TubeLowerStatementV2 s

/-- Geometric means use adjustable constants before the final constants are selected. -/
def InterpolationReductionStatement : Prop :=
  (∀ j, Fix2.THM2.BinGeometryStatementV2 j) →
  ExitLaplaceStatement → GaussianMaximumStatement → ExitKernelSelectionStatement →
  RareKernelSelectionStatement → TubeSelectionStatement →
  ∀ s : Spatial, FreeCutoffsStatement s → Fix2.THM2.LocalizedInterpolationStatementV2 s

def NeighborhoodCoverSupplyStatement : Prop :=
  ∀ j, Fix2.THM2.NeighborhoodCoverStatementV2 j

end SFLean.Full.Contrib.AMM
