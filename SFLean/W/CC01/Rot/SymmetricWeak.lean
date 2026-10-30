module

public import SFLean.W.CC01.Rot.MagneticPermutation

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.Operators
open SFLean.Full.Contrib.CC01.Rot

theorem symmetricWeakEigen_holds : SFLean.Full.Contrib.CC01.Rot.SymmetricWeakEigenStatement := by
  intro p hp hne hpi k u E v hv
  have hs := spectralJets_spec _ _ _ (eigenfamily p hp hne hpi)
  have hu : u ∈ symFormDomain p := hs.2.1 k
  have he := hs.2.2.2.2.2 k (jetSum p v) (jetSum_mem p hp hpi hv)
  change magneticPair p (jetSum p v) u = (E : ℂ) * inner ℂ (scalar (jetSum p v)) (scalar u) at he
  rw [magneticPair_sum_left p hp, inner_sum_left] at he
  simp only [magneticPair_pull_left p hp hpi _ v hu, inner_pull_left p hp hpi _ v hu,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  have hc : (Fintype.card (Equiv.Perm (Fin p.N)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hc
  calc
    _ = (E : ℂ) * ((Fintype.card (Equiv.Perm (Fin p.N)) : ℂ) *
        inner ℂ (scalar v) (scalar u)) := he
    _ = _ := by ring

end SFLean.Full.W.CC01.Rot
