module

public import SFLean.W.RTW096.PeriodicBounds

@[expose] public section

namespace SFLean.Full.W.RTW096

theorem DyadicLatticeDerivationStatement_holds :
    SFLean.Full.Routes.DyadicLatticeDerivationStatement := by
  intro ha hs hd hi
  exact ⟨dyadic_floor_of_density hd, dyadic_periodic_of_fresh ha hs hi⟩

end SFLean.Full.W.RTW096
