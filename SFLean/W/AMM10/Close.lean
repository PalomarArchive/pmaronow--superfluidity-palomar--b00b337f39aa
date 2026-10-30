module

public import SFLean.W.AMM10.Restart
public import SFLean.W.AMM10.Tail

@[expose] public section

namespace SFLean.Full.W.AMM10

theorem ExitLaplaceIterationStatement_holds :
    SFLean.Full.Contrib.AMM10.ExitLaplaceIterationStatement :=
  ExitLaplaceIterationStatement_of_restart ExitRestartIntegralStatement_holds

theorem ExitLaplaceReductionStatement_holds :
    SFLean.Full.Contrib.AMM.ExitLaplaceReductionStatement :=
  ExitLaplaceReductionStatement_of_iteration
    ExitLaplaceIterationStatement_holds

end SFLean.Full.W.AMM10
