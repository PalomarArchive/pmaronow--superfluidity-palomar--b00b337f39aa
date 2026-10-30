module

public import SFLean.W.PATH011.BridgeSymmetries

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.PATH011

open SFLean.Full.Defs.Paths

def permuteSectors (N : ℕ) (π : Equiv.Perm (Fin N)) : Sector N ≃ Sector N where
  toFun k i := k (π i)
  invFun k i := k (π.symm i)
  left_inv k := by funext i; simp only [π.apply_symm_apply]
  right_inv k := by funext i; simp only [π.symm_apply_apply]

theorem torusBridge_survives_reverse (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (X Y : Start N) :
    torusBridge N L β X Y (survives N L a) =
      torusBridge N L β Y X (survives N L a) := by
  rw [torusBridge_survives, torusBridge_survives]
  calc
    _ = ∑' k : Sector N, endpointWeight N β Y (liftedEndpoint N L X (-k)) *
        survivalMass N L a β Y (liftedEndpoint N L X (-k)) := by
      apply tsum_congr
      intro k
      rw [endpointWeight_reverse, survivalMass_reverse]
    _ = _ := (Equiv.neg (Sector N)).tsum_eq (fun k =>
      endpointWeight N β Y (liftedEndpoint N L X k) *
        survivalMass N L a β Y (liftedEndpoint N L X k))

theorem torusBridge_survives_permute (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (π : Equiv.Perm (Fin N)) (X Y : Start N) :
    torusBridge N L β (fun i => X (π i)) (fun i => Y (π i)) (survives N L a) =
      torusBridge N L β X Y (survives N L a) := by
  rw [torusBridge_survives, torusBridge_survives]
  rw [← (permuteSectors N π).tsum_eq (fun k =>
    endpointWeight N β (fun i => X (π i)) (liftedEndpoint N L (fun i => Y (π i)) k) *
      survivalMass N L a β (fun i => X (π i))
        (liftedEndpoint N L (fun i => Y (π i)) k))]
  apply tsum_congr
  intro k
  change endpointWeight N β (fun i => X (π i))
      (fun i => liftedEndpoint N L Y k (π i)) *
      survivalMass N L a β (fun i => X (π i))
        (fun i => liftedEndpoint N L Y k (π i)) = _
  rw [endpointWeight_permute, survivalMass_permute]

theorem TorusKilledSymmetryStatement_holds :
    SFLean.Full.Defs.Paths.TorusKilledSymmetryStatement := by
  intro N L a β X Y
  constructor
  · exact torusBridge_survives_reverse N L a β (representative N L X) (representative N L Y)
  · intro π
    exact torusBridge_survives_permute N L a β π (representative N L X) (representative N L Y)

end SFLean.Full.W.PATH011
