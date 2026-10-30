module

public import SFLean.W.AMM36.Exponential

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace SFLean.Full.W.AMM36
open SFLean.Full.Contrib.AMM
open SFLean.Full.Thermal.Slab

theorem GrandExponentialStatement_holds :
    SFLean.Full.Contrib.AMM.GrandExponentialStatement := by
  intro a _ n hc hs
  have hx : ∀ m, 0 ≤ cycleTerm a.k (SFLean.Full.Contrib.SUPT.native a.q)
      (sites a.q a.A) n m := by
    intro m
    unfold cycleTerm
    positivity
  unfold idealGrand
  simp_rw [hc]
  unfold coefficient
  exact (tsum_coefficients_eq_mass _).trans (occupationMass_tsum _ hx hs)

end SFLean.Full.W.AMM36
