module

public import SFLean.Full.Contrib.SUPC.Spatial
public import SFLean.W.BHYP.Entropy
public import SFLean.W.SDX025.KernelProductTrace

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.SUPC

/-- The periodic chart and form dictionary is separate from the approved input. -/
def TorusFKStatement : Prop := BHYP.FeynmanKacStatement → SUPT.ScalarFKStatement

theorem productTrace : SUPT.ProductTraceStatement := by
  intro N L G _
  exact SFLean.Full.W.SDX025.KernelProductTraceStatement_holds _

theorem entropySSA : SUPT.EntropySSAStatement :=
  SFLean.Full.W.BHYP.StrongSubadditivityStatement_holds ℕ ℕ ℕ

theorem mixtureDPI : SUPT.MixtureDPIStatement :=
  SFLean.Full.W.BHYP.CommonMixtureStatement_holds _ (SFLean.Full.Entropy.coordinateBasis ℕ)

end SFLean.Full.Contrib.SUPC
