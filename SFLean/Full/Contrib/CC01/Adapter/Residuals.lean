module

public import SFLean.Full.Fix2.LTOR.SurgeryBridge

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.CC01.Adapter
open SFLean.Full.Torus SFLean.Full.Fix2.LTOR

def PointwiseAdapterStatement : Prop :=
  ∀ c : Choices, PreparedV2 c → ∀ p : SlabParams, ScaledInput c p →
    ∃ A : SurgeryAdapter p, EncodingAgreementV2 c p A

end SFLean.Full.Contrib.CC01.Adapter
