module

public import SFLean.W.SLW006.Winding
public import SFLean.W.SLW008.CatGluing
public import SFLean.W.SLW010.EndpointSupport
public import SFLean.W.SLW036.Deterministic

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.SLX007
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem torus_piece_additivity
    (N : ℕ) (L : Length) (a : ℝ) (hs : TorusStanding N L a)
    (β δ : Duration) (hle : δ.val ≤ β.val) :
    ∀ᵐ w ∂decomposedLaw (torusGas N L a) β δ,
      (torusGas N L a).piece (Cat (torusGas N L a) β δ w) =
        ∑ j, (torusGas N L a).piece (w.2 j) :=
  SFLean.Full.W.SLW006.torus_piece_additivity schedule
    SFLean.Full.W.SLW008.CatGluingStatement_holds
    SFLean.Full.W.SLW010.EndpointSupportStatement_holds
    lift_exists lift_displacement_unique N L a hs β δ hle

theorem piece_additivity_self :
    Physical fun _ _ _ _ G => ∀ (β : Duration) (w : Decomposed _ _ β β),
      G.piece (Cat G β β w) = ∑ j, G.piece (w.2 j) :=
  SFLean.Full.W.SLW036.physical_single_slab_additivity

end SFLean.Full.W.SLX007
