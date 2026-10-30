module

public import SFLean.W.ACAL28.Locality

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL28
open Thermal.Energy Thermal.Spatial THW079

theorem inner_permutationCLM (g : Geometry) {j : ℕ} (π : Equiv.Perm (Fin j))
    (f h : Scalar g j) :
    inner ℂ (permutationCLM g π f) (permutationCLM g π h) = inner ℂ f h :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (permuteConfig_preserving g π)).inner_map_map f h

theorem permutationJet_comp (g : Geometry) {j : ℕ}
    (π τ : Equiv.Perm (Fin j)) (u : Jet g j) :
    permutationJet g π (permutationJet g τ u) = permutationJet g (π*τ) u := by
  apply Prod.ext
  · exact permutationCLM_comp g π τ u.1
  · funext p
    change permutationCLM g π (permutationCLM g τ (u.2 _)) = _
    rw [permutationCLM_comp]
    rfl

theorem sumPermutationJet_invariant (g : Geometry) {j : ℕ}
    (u : Jet g j) (τ : Equiv.Perm (Fin j)) :
    permutationJet g τ (sumPermutationJet g j u) = sumPermutationJet g j u := by
  simp only [sumPermutationJet, _root_.sum_apply, map_sum,
    permutationJet_comp]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => permutationJet g π u)

theorem kineticInner_permutation (g : Geometry) {j : ℕ}
    (π : Equiv.Perm (Fin j)) (u v : Jet g j) :
    kineticInner (permutationJet g π u) (permutationJet g π v) = kineticInner u v := by
  change (∑ p : Direction j,
    inner ℂ (permutationCLM g π (u.2 (π.symm p.1, p.2)))
      (permutationCLM g π (v.2 (π.symm p.1, p.2)))) = _
  simp only [inner_permutationCLM]
  exact (Equiv.prodCongr π.symm (Equiv.refl (Fin 3))).sum_comp
    (fun p => inner ℂ (u.2 p) (v.2 p))

theorem sumPermutationJet_norm_sq (g : Geometry) (j : ℕ) (u : Jet g j) :
    ‖(sumPermutationJet g j u).1‖^2 = (Nat.factorial j : ℝ) *
      (∑ π : Equiv.Perm (Fin j), inner ℂ u.1 (permutationCLM g π u.1)).re := by
  let S := sumPermutationJet g j u
  have hinv (π : Equiv.Perm (Fin j)) : permutationCLM g π S.1 = S.1 :=
    congrArg Prod.fst (sumPermutationJet_invariant g u π)
  have hi (π : Equiv.Perm (Fin j)) :
      inner ℂ (permutationCLM g π u.1) S.1 = inner ℂ u.1 S.1 := by
    calc
      _ = inner ℂ (permutationCLM g π u.1) (permutationCLM g π S.1) :=
        congrArg (inner ℂ (permutationCLM g π u.1)) (hinv π).symm
      _ = _ := inner_permutationCLM g π u.1 S.1
  have hpair : inner ℂ S.1 S.1 = (Nat.factorial j : ℂ) *
      ∑ π : Equiv.Perm (Fin j), inner ℂ u.1 (permutationCLM g π u.1) := by
    calc
      _ = inner ℂ (∑ π : Equiv.Perm (Fin j), permutationCLM g π u.1) S.1 :=
        congrArg (fun f => inner ℂ f S.1) (sumPermutationJet_fst g j u)
      _ = ∑ π : Equiv.Perm (Fin j), inner ℂ (permutationCLM g π u.1) S.1 :=
        sum_inner _ _ _
      _ = (Nat.factorial j : ℂ) * inner ℂ u.1 S.1 := by
        simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin, nsmul_eq_mul]
      _ = _ := by rw [show S.1 = ∑ π : Equiv.Perm (Fin j), permutationCLM g π u.1 from
        sumPermutationJet_fst g j u, inner_sum]
  have hreal := congrArg Complex.re hpair
  have hself : (inner ℂ S.1 S.1).re = ‖S.1‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hself] at hreal
  simpa only [Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero] using hreal

theorem sumPermutationJet_kinetic (g : Geometry) (j : ℕ) (u : Jet g j) :
    kinetic (sumPermutationJet g j u) = (Nat.factorial j : ℝ) *
      (∑ π : Equiv.Perm (Fin j), kineticInner u (permutationJet g π u)).re := by
  let S := sumPermutationJet g j u
  have hi (π : Equiv.Perm (Fin j)) :
      kineticInner (permutationJet g π u) S = kineticInner u S := by
    calc
      _ = kineticInner (permutationJet g π u) (permutationJet g π S) :=
        congrArg (kineticInner (permutationJet g π u))
          (sumPermutationJet_invariant g u π).symm
      _ = _ := kineticInner_permutation g π u S
  have hleft : kineticInner S S =
      ∑ π : Equiv.Perm (Fin j), kineticInner (permutationJet g π u) S := by
    dsimp only [kineticInner, S, sumPermutationJet]
    simp only [_root_.sum_apply, Prod.snd_sum, Finset.sum_apply, sum_inner]
    rw [Finset.sum_comm]
  have hright : kineticInner u S =
      ∑ π : Equiv.Perm (Fin j), kineticInner u (permutationJet g π u) := by
    dsimp only [kineticInner, S, sumPermutationJet]
    simp only [_root_.sum_apply, Prod.snd_sum, Finset.sum_apply, inner_sum]
    rw [Finset.sum_comm]
  have hpair : kineticInner S S = (Nat.factorial j : ℂ) *
      ∑ π : Equiv.Perm (Fin j), kineticInner u (permutationJet g π u) := by
    rw [hleft]
    simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, hright]
  have hreal := congrArg Complex.re hpair
  simpa only [kineticInner_self, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero] using hreal

theorem kinetic_smul (g : Geometry) (j : ℕ) (c : ℂ) (u : Jet g j) :
    kinetic (c • u) = ‖c‖^2 * kinetic u := by
  simp only [kinetic, Prod.smul_snd, Pi.smul_apply, norm_smul, mul_pow, Finset.mul_sum]

end SFLean.Full.W.ACAL28
