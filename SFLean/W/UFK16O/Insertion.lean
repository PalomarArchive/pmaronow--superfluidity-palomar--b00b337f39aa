module

public import SFLean.W.UFK16O.Taylor
public import SFLean.W.UFK16S.Insertion

@[expose] public section

/-! The exact original leaf `SFLean.Full.Contrib.UFK.EuclideanFieldInsertionStatement`.
UFK16S reduced it to two analytic statements; both are proved in this directory. -/

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.UFK16O

theorem EuclideanFieldInsertionStatement_holds :
    SFLean.Full.Contrib.UFK.EuclideanFieldInsertionStatement :=
  SFLean.Full.W.UFK16S.EuclideanFieldInsertionStatement_of_residuals
    EuclideanLinearBridgeMomentStatement_holds EuclideanBridgeTaylorPairBoundStatement_holds

end SFLean.Full.W.UFK16O
