module

public import SFLean.W.CC01.OldLabel.Parseval
public import SFLean.Full.Defs.Paths.BridgeNodes
public import SFLean.Full.Normal.InsertionAssembly
public import SFLean.W.NIX011.DistinguishedClosedForm
public import SFLean.W.NIX012.DistinguishedCompact
public import SFLean.W.NIX013.DistinguishedCarrier
public import SFLean.W.NIX014.FreeHeat
public import SFLean.W.NIX022.MinmaxBridge
public import SFLean.W.OPW035.GaussianLatticeHeat

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.OldLabel
open SFLean.Full.Operators SFLean.Full.Normal

theorem distinguishedSpectrum : DistinguishedSpectrumStatement :=
  distinguished_spectrum NIX011.DistinguishedClosedFormStatement_holds
    NIX012.DistinguishedCompactStatement_holds NIX013.DistinguishedCarrierStatement_holds
    NIX022.DistinguishedMinmaxBridgeStatement_holds NIX014.DistinguishedFreeHeatStatement_holds
    OPW035.GaussianLatticeHeatStatement_holds

theorem distinguishedEigenbasis (n : ℕ) (L : Length) (a : ℝ) (ha : 0 < a)
    (hne : (torusAllowed (n + 1) L a).Nonempty) :
    ∃ e : HilbertBasis ℕ ℂ (physicalSpace (distinguishedDomain n L a)),
      ∀ j, (e j : TorusL2 (n + 1) L) = scalar (distinguishedEigenJet n L a j) :=
  spectral_basis _ _ _ (distinguishedSpectrum n L a ha hne).1

theorem heatWeight_half_square (β : SFLean.Full.Defs.Paths.Duration) (E : EReal)
    (hbot : E ≠ ⊥) (htop : E ≠ ⊤) :
    heatWeight β.val E = ENNReal.ofReal
      (Real.exp (-(SFLean.Full.Defs.Paths.halfDuration β).val * E.toReal) ^ 2) := by
  rw [heatWeight, ite_eq_right htop, ite_eq_right hbot, pow_two, ← Real.exp_add]
  congr 2
  change -β.val * E.toReal = -(β.val / 2) * E.toReal + -(β.val / 2) * E.toReal
  ring

end SFLean.Full.W.CC01.OldLabel
