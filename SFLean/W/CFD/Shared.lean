module

public import SFLean.Full.Contrib.CFD.Penalty
public import SFLean.W.AFD.Basic
public import SFLean.W.AFD.Nonzero
public import SFLean.W.THX001.Minmax

@[expose] public section

noncomputable section
namespace SFLean.Full.W.CFD
open SFLean.Full.Contrib

theorem HeatComparisonStatement_of_torus (h : AFD.HeatComparisonStatement) :
    CFD.HeatComparisonStatement := h

theorem KineticEntropyStatement_of_torus (h : AFD.KineticEntropyStatement) :
    CFD.KineticEntropyStatement := h

theorem NormalizedInsertionStatement_of_torus (h : AFD.NormalizedInsertionStatement) :
    CFD.NormalizedInsertionStatement := h

theorem FrameEnergyStatement_of_torus (h : AFD.FrameEnergyStatement) :
    CFD.FrameEnergyStatement := h

theorem FourierFrameStatement_of_torus (h : AFD.FourierFrameStatement) :
    CFD.FourierFrameStatement := h

theorem NonzeroSectorsStatement_of_torus (h : AFD.NonzeroSectorsStatement) :
    CFD.NonzeroSectorsStatement := h

theorem NonzeroSectorsStatement_holds : CFD.NonzeroSectorsStatement :=
  AFD.NonzeroSectorsStatement_holds

theorem OutsideDecrementStatement_of_torus (h : AFD.OutsideDecrementStatement) :
    CFD.OutsideDecrementStatement := h

theorem OutsideDecrementStatement_holds : CFD.OutsideDecrementStatement :=
  AFD.OutsideDecrementStatement_holds

theorem ColorIsometryStatement_of_torus (h : AFD.ColorIsometryStatement) :
    CFD.ColorIsometryStatement := h

theorem ColorIsometryStatement_holds : CFD.ColorIsometryStatement :=
  AFD.ColorIsometryStatement_holds

theorem DensitySpectralizationStatement_of_torus (h : AFD.DensitySpectralizationStatement) :
    CFD.DensitySpectralizationStatement := h

theorem DensitySpectralizationStatement_holds : CFD.DensitySpectralizationStatement :=
  AFD.DensitySpectralizationStatement_holds

theorem ColorCountStatement_of_torus (h : AFD.ColorCountStatement) :
    CFD.ColorCountStatement := h

theorem ColorCountStatement_holds : CFD.ColorCountStatement := AFD.ColorCountStatement_holds

theorem CellEnergyStatement_of_torus (h : AFD.CellEnergyStatement) :
    CFD.CellEnergyStatement := h

theorem CellEnergyStatement_holds : CFD.CellEnergyStatement := AFD.CellEnergyStatement_holds

theorem NearEnergyStatement_of_torus (h : AFD.NearEnergyStatement) :
    CFD.NearEnergyStatement := h

theorem NearEnergyStatement_holds : CFD.NearEnergyStatement := AFD.NearEnergyStatement_holds

theorem ShellMasksStatement_of_torus (h : AFD.ShellMasksStatement) :
    CFD.ShellMasksStatement := h

theorem ShellAveragingStatement_of_torus (h : AFD.ShellAveragingStatement) :
    CFD.ShellAveragingStatement := h

theorem LatticeWeightsStatement_of_torus (h : AFD.LatticeWeightsStatement) :
    CFD.LatticeWeightsStatement := h

theorem ScalarSquareStatement_of_torus (h : AFD.ScalarSquareStatement) :
    CFD.ScalarSquareStatement := h

theorem ScalarSquareStatement_holds : CFD.ScalarSquareStatement := AFD.ScalarSquareStatement_holds

theorem ExpectedSquareStatement_of_torus (h : AFD.ExpectedSquareStatement) :
    CFD.ExpectedSquareStatement := h

theorem MinmaxIdentificationStatement_holds : CFD.MinmaxIdentificationStatement :=
  THX001.MinmaxIdentificationStatement_holds

end SFLean.Full.W.CFD
