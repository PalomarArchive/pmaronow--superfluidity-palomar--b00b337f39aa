module

public import SFLean.Full.Thermal.Slab.FreePaths

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.AMM14
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

def ExitDiameterStatement : Prop :=
  ∀ w : SinglePath, ∀ a b : Time,
    ‖w a-w b‖ ≤ 2*(exitCount w:ℝ)+4

end SFLean.Full.Contrib.AMM14
