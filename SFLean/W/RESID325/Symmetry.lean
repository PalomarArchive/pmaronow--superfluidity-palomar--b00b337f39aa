module

public import SFLean.W.ACAL28.Averaging
public import SFLean.W.THX001.FormBounds

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID325
open SFLean.Full.Thermal.Energy THW079 ACAL28

theorem permutationJet_fixed {g : Geometry} {r : ℝ} {j : ℕ}
    {v : Jet g j} (hv : v ∈ formDomain g r j univ true)
    (π : Equiv.Perm (Fin j)) : permutationJet g π v = v := by
  exact form_jet_ext
    (permutationJet_domain g r j π (bosonicDomain_subset_labelled g r j univ hv))
    (bosonicDomain_subset_labelled g r j univ hv)
    (scalar_permutation_invariant g r j univ v hv π)

theorem formPair_permutation (g : Geometry) {j : ℕ} (W : Point → ℝ)
    (π : Equiv.Perm (Fin j)) (u v : Jet g j) :
    formPair W (permutationJet g π u) (permutationJet g π v) = formPair W u v := by
  have hk := kineticInner_permutation g π u v
  unfold kineticInner at hk
  unfold formPair
  rw [hk]
  congr 1
  have he : (fun Z : Config j => (particleSum W Z : ℂ) *
      star ((permutationCLM g π u.1) Z) * (permutationCLM g π v.1) Z) =ᵐ[configLaw g j]
      (fun Z => (particleSum W (permuteConfig π Z) : ℂ) *
        star (u.1 (permuteConfig π Z)) * v.1 (permuteConfig π Z)) := by
    filter_upwards [coe_permutationCLM g π u.1, coe_permutationCLM g π v.1]
      with Z hu hv
    rw [hu, hv]
    congr 3
    exact (Equiv.sum_comp π (fun i => W (Z i))).symm
  exact (integral_congr_ae he).trans
    ((permuteConfig_preserving g π).integral_comp
      (OAI.HardSphere.permuteLift π).toHomeomorph.measurableEmbedding
      (fun Z : Config j => (particleSum W Z : ℂ) * star (u.1 Z) * v.1 Z))

theorem formPair_sum_left {g : Geometry} {j : ℕ} {W : Point → ℝ}
    (hW : boundedField W) {ι : Type*} (s : Finset ι) (u : ι → Jet g j)
    (v : Jet g j) : formPair W (∑ i ∈ s, u i) v = ∑ i ∈ s, formPair W (u i) v := by
  rw [THX001.formPair_star, THW005.formPair_sum_right hW, star_sum]
  exact Finset.sum_congr rfl fun i _ => (THX001.formPair_star W (u i) v).symm

/-- A symmetric weak solution also satisfies every labelled form test. -/
theorem weakEigenvector_labelled {g : Geometry} {r a : ℝ} {j : ℕ}
    {W : Point → ℝ} (hW : boundedField W) {v : Jet g j}
    (hv : weakEigenvector g r j W a v) :
    ∀ u ∈ formDomain g r j univ false,
      formPair W u v = (a : ℂ) * inner ℂ u.1 v.1 := by
  intro u hu
  have hp (π : Equiv.Perm (Fin j)) :
      formPair W (permutationJet g π u) v = formPair W u v := by
    exact (congrArg (formPair W (permutationJet g π u))
      (permutationJet_fixed hv.1 π).symm).trans (formPair_permutation g W π u v)
  have hi (π : Equiv.Perm (Fin j)) :
      inner ℂ (permutationCLM g π u.1) v.1 = inner ℂ u.1 v.1 := by
    exact (congrArg (inner ℂ (permutationCLM g π u.1))
      (scalar_permutation_invariant g r j univ v hv.1 π).symm).trans
      (inner_permutationCLM g π u.1 v.1)
  have hh := hv.2 (sumPermutationJet g j u) (sumPermutationJet_domain g r j hu)
  have hs : formPair W (sumPermutationJet g j u) v =
      (Nat.factorial j : ℂ) * formPair W u v := by
    simp only [sumPermutationJet, _root_.sum_apply]
    rw [formPair_sum_left hW]
    simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hs, sumPermutationJet_fst, sum_inner] at hh
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul] at hh
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j) :
    (Nat.factorial j : ℂ) ≠ 0)
  linear_combination hh

end SFLean.Full.W.RESID325
