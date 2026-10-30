module

public import SFLean.W.CC01.OldLabel.DonorDomain
public import SFLean.W.CC01.OldLabel.Spectrum

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.OldLabel
open SFLean.Full.Operators SFLean.Full.Normal

theorem distinguished_full_weak_eigen_equation (n : ℕ) (L : Length) (a E : ℝ)
    (u : TorusJet (n + 1) L) (hu : u ∈ distinguishedDomain n L a)
    (heigen : ∀ v ∈ distinguishedDomain n L a,
      kineticPair v u = (E : ℂ) * inner ℂ (scalar v) (scalar u)) :
    ∀ v ∈ OAI.HardSphere.dirichletDomain (n + 1) L a,
      OAI.HardSphere.Variational.gradientPairing
        (oaiJetMap (F2OP007.scalarTransport (n + 1) L) u) v =
          (E : ℂ) * inner ℂ
            (oaiJetMap (F2OP007.scalarTransport (n + 1) L) u).1 v.1 := by
  let U := oaiJetMap (F2OP007.scalarTransport (n + 1) L) u
  have hsym (v : OAI.HardSphere.Jet (n + 1) L)
      (hv : v ∈ oaiJetMap (F2OP007.scalarTransport (n + 1) L) '' distinguishedDomain n L a) :
      OAI.HardSphere.Variational.gradientPairing U v = (E : ℂ) * inner ℂ U.1 v.1 := by
    obtain ⟨w, hw, rfl⟩ := hv
    have h := congrArg (starRingEnd ℂ) (heigen w hw)
    simpa only [U, ← F2OP007.donorJet_pair (n + 1) L, oaiJetMap,
      (F2OP007.scalarTransport (n + 1) L).inner_map_map, map_mul, Complex.conj_ofReal,
      inner_conj_symm, OAI.HardSphere.Variational.gradientPairing, map_sum] using h
  have hperm (σ : Equiv.Perm (Fin n)) :
      OAI.HardSphere.permutationJet (fixFirst σ) U = U := donor_oldPullback_fixed hu σ
  intro v hv
  have hgp (σ : Equiv.Perm (Fin n)) :
      OAI.HardSphere.Variational.gradientPairing U
        (OAI.HardSphere.permutationJet (fixFirst σ) v) =
          OAI.HardSphere.Variational.gradientPairing U v := by
    conv_lhs => rw [← hperm σ]
    exact OAI.HardSphere.gradientPairing_permutationJet (fixFirst σ) U v
  have hip (σ : Equiv.Perm (Fin n)) :
      inner ℂ U.1 (OAI.HardSphere.permutationJet (fixFirst σ) v).1 = inner ℂ U.1 v.1 := by
    calc
      _ = inner ℂ (OAI.HardSphere.permutationJet (fixFirst σ) U).1
          (OAI.HardSphere.permutationJet (fixFirst σ) v).1 := by rw [hperm σ]
      _ = _ := OAI.HardSphere.inner_permutationPullback (fixFirst σ) U.1 v.1
  have he := hsym (oldJetSum n L v) (oldJetSum_mem_image hv)
  simp only [oldJetSum, OAI.HardSphere.gradientPairing_sum_right, hgp,
    Prod.fst_sum, inner_sum, hip, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  apply mul_left_cancel₀ (show (Fintype.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 by
    exact_mod_cast Fintype.card_ne_zero)
  rw [he]
  ring

theorem donor_distinguished_heat_action (n : ℕ) (L : Length) (a : ℝ)
    (ha : 0 < a) (hne : (torusAllowed (n + 1) L a).Nonempty)
    (t : ℝ) (ht : 0 < t) (j : ℕ) :
    OAI.HardSphere.formHeat (n + 1) L a t
      (F2OP007.scalarTransport (n + 1) L (scalar (distinguishedEigenJet n L a j))) =
      (Real.exp (-t * (minmax scalar (distinguishedDomain n L a) kinetic j).toReal) : ℂ) •
        F2OP007.scalarTransport (n + 1) L (scalar (distinguishedEigenJet n L a j)) := by
  have hu := spectralJets_spec _ _ _ (distinguishedSpectrum n L a ha hne).1
  have hE : 0 ≤ (minmax scalar (distinguishedDomain n L a) kinetic j).toReal :=
    eigenfamily_lowerBound _ kinetic kineticPair _ _ 0 (kineticPairLaws _) hu.2
      (fun v _ => by simpa only [zero_mul] using kinetic_nonnegative v) j
  exact F2OP007.donor_formHeat_weak_eigen (n + 1) L a _ _
    (donor_mem_dirichlet (hu.2.1 j)) hE
    (distinguished_full_weak_eigen_equation n L a _ _ (hu.2.1 j) (hu.2.2.2.2.2 j)) t ht

end SFLean.Full.W.CC01.OldLabel
