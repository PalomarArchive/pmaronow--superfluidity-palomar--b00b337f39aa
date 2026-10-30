module

public import SFLean.W.RESID320.Torus

@[expose] public section

noncomputable section
open Set

namespace SFLean.Full.W.RESID320
open SFLean.Full.Thermal.Energy

theorem OneParticleModeExistenceStatement_holds :
    SFLean.Full.Contrib.RESID202.OneParticleModeExistenceStatement := by
  intro g hg O hO _hne_top hne
  apply modes_of_infinite g hg O
  cases g with
  | torus L => exact torus_local_infinite L O hne
  | container U => exact container_local_infinite U O hg.1.1 hO hne

end SFLean.Full.W.RESID320
