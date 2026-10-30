module

public import SFLean.W.UFK15S.Gaussian

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.UFK15S

theorem EuclideanFieldGrowthStatement_holds :
    SFLean.Full.Contrib.UFK.EuclideanFieldGrowthStatement :=
  SFLean.Full.W.UFK15.EuclideanFieldGrowthStatement_of_endpoint
    EuclideanGaussianSchurStatement_holds

end SFLean.Full.W.UFK15S
