module

public import SFLean.Full.Fix2.THM2.Physical

@[expose] public section

noncomputable section
namespace SFLean.Full.Fix2.THM2
open SFLean.Full.Thermal.Slab

def GaussianEtaSumStatementV2 (k : KernelConstants) : Prop :=
  kernelConstantsValid k → GaussianEtaSumStatement k
def UniformRemainderStatementV2 (s : Spatial) (k : KernelConstants) (C : ℝ) : Prop :=
  spatialRanges s → kernelConstantsValid k → UniformRemainderStatement s k C

def VisitorNumericsStatementV2 (s : Spatial) (k : KernelConstants) (C C0 : ℝ) : Prop :=
  spatialRanges s → kernelConstantsValid k → 0 < C → 0 < C0 →
    GaussianEtaSumStatementV2 k → UniformRemainderStatementV2 s k C →
      VisitorNumericsStatement s k C C0
def DiameterNumericsStatementV2 (s : Spatial) (k : KernelConstants) (C C0 : ℝ) : Prop :=
  spatialRanges s → kernelConstantsValid k → 0 < C → 0 < C0 →
    GaussianEtaSumStatementV2 k → UniformRemainderStatementV2 s k C →
      DiameterNumericsStatement s k C C0
def IrregularNumericsStatementV2 (s : Spatial) (k : KernelConstants) (C C0 : ℝ) : Prop :=
  spatialRanges s → kernelConstantsValid k → 0 < C → 0 < C0 →
    GaussianEtaSumStatementV2 k → UniformRemainderStatementV2 s k C →
      IrregularNumericsStatement s k C C0

theorem visitorNumerics_from_seriesV2 (s : Spatial) (k : KernelConstants) (C C0 : ℝ)
    (h : VisitorNumericsFromSeriesStatement s k C C0) : VisitorNumericsStatementV2 s k C C0 :=
  fun hs hk hC hC0 heta hrem => h hs hk hC hC0 (heta hk) (hrem hs hk)
theorem diameterNumerics_from_seriesV2 (s : Spatial) (k : KernelConstants) (C C0 : ℝ)
    (h : DiameterNumericsFromSeriesStatement s k C C0) : DiameterNumericsStatementV2 s k C C0 :=
  fun hs hk hC hC0 heta hrem => h hs hk hC hC0 (heta hk) (hrem hs hk)
theorem irregularNumerics_from_seriesV2 (s : Spatial) (k : KernelConstants) (C C0 : ℝ)
    (h : IrregularNumericsFromSeriesStatement s k C C0) : IrregularNumericsStatementV2 s k C C0 :=
  fun hs hk hC hC0 heta hrem => h hs hk hC hC0 (heta hk) (hrem hs hk)

theorem numericalSupply_from_partsV2 (s : Spatial) (k : KernelConstants) (C C0 : ℝ)
    (hs : spatialRanges s) (hk : kernelConstantsValid k) (hC : 0 < C) (hC0 : 0 < C0)
    (heta : GaussianEtaSumStatementV2 k) (hrem : UniformRemainderStatementV2 s k C)
    (hv : VisitorNumericsStatementV2 s k C C0) (hd : DiameterNumericsStatementV2 s k C C0)
    (hi : IrregularNumericsStatementV2 s k C C0) :
    VisitorNumericsStatement s k C C0 ∧ DiameterNumericsStatement s k C C0 ∧
      IrregularNumericsStatement s k C C0 :=
  ⟨hv hs hk hC hC0 heta hrem, hd hs hk hC hC0 heta hrem, hi hs hk hC hC0 heta hrem⟩

end SFLean.Full.Fix2.THM2
