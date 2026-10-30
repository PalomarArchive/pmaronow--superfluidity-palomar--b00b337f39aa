module

public import SFLean.Full.Contrib.CMM.TraceLeaves
public import SFLean.W.AMM36.Exponential

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace SFLean.Full.W.CMM36
open SFLean.Full.Contrib.CMM
open SFLean.Full.Thermal.Slab

theorem GrandExponentialStatement_holds :
    SFLean.Full.Contrib.CMM.GrandExponentialStatement := by
  intro a _ n hc hs
  have hx : ∀ m, 0 ≤ cycleTerm a.constants a.q a.sites n m := by
    intro m
    unfold cycleTerm SFLean.Full.Contrib.AMM.cycleTerm
    positivity
  unfold idealGrand
  simp_rw [hc]
  unfold coefficient SFLean.Full.Contrib.AMM.coefficient
  exact (SFLean.Full.W.AMM36.tsum_coefficients_eq_mass _).trans
    (SFLean.Full.W.AMM36.occupationMass_tsum _ hx hs)

end SFLean.Full.W.CMM36
