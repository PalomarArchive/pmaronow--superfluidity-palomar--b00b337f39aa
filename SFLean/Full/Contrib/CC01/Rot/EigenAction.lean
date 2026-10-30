module

public import SFLean.Full.Contrib.CC01.Rot.Rows

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.W

theorem bose_on_symmetric (p : Problem) (hp : Valid p) (hpi : PermutationInvariant p)
    (t : Duration) (f : Hilbert p) (hf : f ∈ Operators.physicalSpace (symFormDomain p)) :
    boseTransition p t f = transition p t.val f := by
  have hsym := ((MGX119.mem_supportedSymmetric p hp.2.1 f).mp
    (MGX119.physicalSpace_le_supportedSymmetric p hp.2.1 hf)).2
  have hP (σ : Equiv.Perm (Fin p.N)) : OPW009.torusPullback σ.symm f = f :=
    Lp.ext ((OPW009.torusPullback_ae σ.symm f).trans (hsym σ.symm))
  have he := MGX118.symKernelSpec_unique p t _ _ (symmetricFamily p hp hpi t)
    (MGX070.averagedTransition_spec p hpi t
      (MGX065.N16DisintegrationStatement_holds construction laws killing cell p hp t))
  rw [he, MGX070.averagedTransition, smul_apply, sum_apply]
  simp only [ContinuousLinearMap.comp_apply, hP, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [smul_smul]
  simp [Nat.factorial_ne_zero]

theorem eigenAction_of_weak (hweak : SymmetricWeakEigenStatement) : N19BoseEigenActionStatement := by
  intro hfk _ p hp hne hpi t _ k
  let u := Operators.spectralJets (symFormDomain p)
    (fun v => (magneticPair p v v).re) (magneticPair p) k
  let E := (Operators.minmax Operators.scalar (symFormDomain p)
    (fun v => (magneticPair p v v).re) k).toReal
  have hs := Operators.spectralJets_spec _ _ _ (eigenfamily p hp hne hpi)
  have hu : Operators.scalar u ∈ Operators.physicalSpace (symFormDomain p) :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, hs.2.1 k, rfl⟩)
  have hleft := MGX118.shiftedPair_left_eigen p (formDomain p) u E (hweak p hp hne hpi k)
  obtain ⟨hden, he⟩ := MGX118.resolvent_eigenvector p (resolventSpec p hp) u
    (MGX118.symFormDomain_subset_formDomain p (hs.2.1 k)) (hs.2.2.1.norm_eq_one k) E hleft
  change boseTransition p t (Operators.scalar u) = (Real.exp (-t.val * E) : ℂ) • Operators.scalar u
  rw [bose_on_symmetric p hp hpi t _ hu, hfk p hp t.val t.property]
  exact MGX118.formHeat_eigenvector p t.val E t.property hden
    (resolventSpec p hp).1.isSelfAdjoint _ he

end SFLean.Full.Contrib.CC01.Rot
