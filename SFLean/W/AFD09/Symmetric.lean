module

public import SFLean.W.AFD09.Torus

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD09
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab

def symmetricField (N : ℕ) (L : Length) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (X Y : Start N) : ℝ≥0∞ :=
  (N.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin N),
    torusField N L r u W X (fun i => Y (π i))

attribute [local irreducible] euclideanField torusField symmetricField

theorem measurable_symmetricField (N : ℕ) (L : Length) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1) :
    Measurable (fun p : Start N × Start N => symmetricField N L r u W p.1 p.2) := by
  unfold symmetricField
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro π _
  exact (measurable_torusField N L r u W hm hW).comp
    (show Measurable (fun p : Start N × Start N => (p.1, fun i => p.2 (π i))) by fun_prop)

theorem symmetricField_reverse (N : ℕ) (L : Length) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (hp : ∀ x (k : Fin 3 → ℤ), W (x+L.val • integerVector k) = W x)
    (X Y : Start N) : symmetricField N L r u W X Y = symmetricField N L r u W Y X := by
  unfold symmetricField
  congr 1
  refine Fintype.sum_equiv (Equiv.symmEquiv (Fin N) (Fin N)) _ _ ?_
  intro π
  rw [torusField_reverse N L r u W hm hW hp]
  change torusField N L r u W (fun i => Y (π i)) X =
    torusField N L r u W Y (fun i => X (π.symm i))
  simpa only [Equiv.apply_symm_apply] using
    (torusField_permute N L r u W hm hW (fun i => Y (π i)) X π.symm).symm

theorem symmetricField_split (N : ℕ) (L : Length) (r : ℝ) (s t : Duration)
    (W : R3 → ℝ) (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (hp : ∀ x (k : Fin 3 → ℤ), W (x+L.val • integerVector k) = W x)
    (X Z : Start N) :
    (∫⁻ Y, symmetricField N L r s W X Y * symmetricField N L r t W Y Z
      ∂startLaw N L) = symmetricField N L r (addDuration s t) W X Z := by
  let c : ℝ≥0∞ := (N.factorial : ℝ≥0∞)⁻¹
  have hm' (π σ : Equiv.Perm (Fin N)) : Measurable (fun Y : Start N =>
      torusField N L r s W X (fun i => Y (π i)) *
        torusField N L r t W Y (fun i => Z (σ i))) :=
    ((measurable_torusField N L r s W hm hW).comp
      (show Measurable (fun Y : Start N => (X, fun i => Y (π i))) by fun_prop)).mul
      (measurable_torusField N L r t W hm hW).of_uncurry_right
  have hfirst (u : Duration) (U V : Start N) (π : Equiv.Perm (Fin N)) :
      torusField N L r u W U (fun i => V (π i)) =
        torusField N L r u W (fun i => U (π.symm i)) V := by
    simpa only [Equiv.symm_apply_apply] using
      torusField_permute N L r u W hm hW (fun i => U (π.symm i)) V π
  have he (Y : Start N) :
      symmetricField N L r s W X Y * symmetricField N L r t W Y Z =
        c * c * ∑ π : Equiv.Perm (Fin N), ∑ σ : Equiv.Perm (Fin N),
          torusField N L r s W X (fun i => Y (π i)) *
            torusField N L r t W Y (fun i => Z (σ i)) := by
    simp only [symmetricField, c]
    rw [mul_mul_mul_comm, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [he]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun π _ =>
      Finset.measurable_sum _ fun σ _ => hm' π σ),
    lintegral_finsetSum _ (fun π _ => Finset.measurable_sum _ fun σ _ => hm' π σ)]
  simp_rw [lintegral_finsetSum _ (fun σ _ => hm' _ σ)]
  have hi (π σ : Equiv.Perm (Fin N)) :
      (∫⁻ Y, torusField N L r s W X (fun i => Y (π i)) *
        torusField N L r t W Y (fun i => Z (σ i)) ∂startLaw N L) =
          torusField N L r (addDuration s t) W X (fun i => Z ((σ * π) i)) := by
    simp_rw [hfirst s X _ π]
    rw [← torusField_split N L r s t W hm hW hp]
    exact (hfirst (addDuration s t) X (fun i => Z (σ i)) π).symm
  simp_rw [hi]
  have hs (π : Equiv.Perm (Fin N)) :
      (∑ σ : Equiv.Perm (Fin N),
        torusField N L r (addDuration s t) W X (fun i => Z ((σ*π) i))) =
        ∑ σ : Equiv.Perm (Fin N),
          torusField N L r (addDuration s t) W X (fun i => Z (σ i)) :=
    Equiv.sum_comp (Equiv.mulRight π)
      (fun σ => torusField N L r (addDuration s t) W X (fun i => Z (σ i)))
  simp_rw [hs]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm,
    Fintype.card_fin]
  rw [mul_assoc c c, ← mul_assoc c (N.factorial : ℝ≥0∞),
    ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero N) (by simp), one_mul]
  unfold symmetricField
  rfl

theorem symmetricField_diagonal (N : ℕ) (L : Length) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (hp : ∀ x (k : Fin 3 → ℤ), W (x+L.val • integerVector k) = W x) (X : Start N) :
    symmetricField N L r (addDuration u u) W X X =
      ∫⁻ Y, symmetricField N L r u W X Y * symmetricField N L r u W X Y ∂startLaw N L := by
  rw [← symmetricField_split N L r u u W hm hW hp]
  exact lintegral_congr fun Y => congrArg (fun z => symmetricField N L r u W X Y * z)
    (symmetricField_reverse N L r u W hm hW hp Y X)

end SFLean.Full.W.AFD09
