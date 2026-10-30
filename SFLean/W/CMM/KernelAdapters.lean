module

public import SFLean.Full.Contrib.CMM.KernelLeaves

@[expose] public section

namespace SFLean.Full.W.CMM
open SFLean.Full.Contrib

theorem ExitLaplaceReductionStatement_of_torus (h : AMM.ExitLaplaceReductionStatement) :
    CMM.ExitLaplaceReductionStatement := h

theorem BinGeometryReductionStatement_of_torus (h : AMM.BinGeometryReductionStatement) :
    CMM.BinGeometryReductionStatement := h

theorem ExitKernelSelectionStatement_of_torus (h : AMM.ExitKernelSelectionStatement) :
    CMM.ExitKernelSelectionStatement := h

theorem RareKernelSelectionStatement_of_torus (h : AMM.RareKernelSelectionStatement) :
    CMM.RareKernelSelectionStatement := h

theorem TubeSelectionStatement_of_torus (h : AMM.TubeSelectionStatement) :
    CMM.TubeSelectionStatement := h

theorem InterpolationReductionStatement_of_torus (h : AMM.InterpolationReductionStatement) :
    CMM.InterpolationReductionStatement := h

theorem NeighborhoodCoverSupplyStatement_of_torus (h : AMM.NeighborhoodCoverSupplyStatement) :
    CMM.NeighborhoodCoverSupplyStatement := h

theorem GaussianMaximumStatement_of_torus
    (h : SFLean.Full.Thermal.Slab.GaussianMaximumStatement) :
    SFLean.Full.Thermal.Slab.GaussianMaximumStatement := h

theorem ExitCountFiniteStatement_of_torus
    (h : SFLean.Full.Thermal.Slab.ExitCountFiniteStatement) :
    SFLean.Full.Thermal.Slab.ExitCountFiniteStatement := h

theorem DeterministicMarkovStatement_of_torus
    (h : SFLean.Full.Thermal.Slab.DeterministicMarkovStatement) :
    SFLean.Full.Thermal.Slab.DeterministicMarkovStatement := h

theorem ExitStopAdaptedStatement_of_torus
    (h : SFLean.Full.Thermal.Slab.ExitStopAdaptedStatement) :
    SFLean.Full.Thermal.Slab.ExitStopAdaptedStatement := h

theorem GridMarkovFromDeterministicStatement_of_torus
    (h : SFLean.Full.Thermal.Slab.GridMarkovFromDeterministicStatement) :
    SFLean.Full.Thermal.Slab.GridMarkovFromDeterministicStatement := h

theorem ExitMarkovFromGridStatement_of_torus
    (h : SFLean.Full.Thermal.Slab.ExitMarkovFromGridStatement) :
    SFLean.Full.Thermal.Slab.ExitMarkovFromGridStatement := h

theorem ColorFieldBoundStatementV2_of_torus
    (h : SFLean.Full.Fix2.THM2.ColorFieldBoundStatementV2) :
    SFLean.Full.Fix2.THM2.ColorFieldBoundStatementV2 := h

end SFLean.Full.W.CMM
