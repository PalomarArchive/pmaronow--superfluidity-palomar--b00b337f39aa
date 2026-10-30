module

public import SFLean.W.CFD09.Euclidean

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD09
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab

def symmetricContainerField (N : ℕ) (U : Set R3) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (X Y : Start N) : ℝ≥0∞ :=
  (N.factorial : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin N),
    containerField N U r u W X (fun i => Y (π i))

attribute [local irreducible] containerField symmetricContainerField

theorem measurable_symmetricContainerField (N : ℕ) (U : Set R3) (hU : IsOpen U)
    (r : ℝ) (u : Duration) (W : R3 → ℝ) (hm : Measurable W)
    (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1) :
    Measurable (fun p : Start N × Start N => symmetricContainerField N U r u W p.1 p.2) := by
  unfold symmetricContainerField
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro π _
  exact (measurable_containerField N U hU r u W hm hW).comp
    (show Measurable (fun p : Start N × Start N => (p.1, fun i => p.2 (π i))) by fun_prop)

theorem symmetricContainerField_reverse (N : ℕ) (U : Set R3) (hU : IsOpen U)
    (r : ℝ) (u : Duration) (W : R3 → ℝ) (hm : Measurable W)
    (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1) (X Y : Start N) :
    symmetricContainerField N U r u W X Y = symmetricContainerField N U r u W Y X := by
  unfold symmetricContainerField
  congr 1
  refine Fintype.sum_equiv (Equiv.symmEquiv (Fin N) (Fin N)) _ _ ?_
  intro π
  rw [containerField_reverse N U hU r u W hm hW]
  change containerField N U r u W (fun i => Y (π i)) X =
    containerField N U r u W Y (fun i => X (π.symm i))
  simpa only [Equiv.apply_symm_apply] using
    (containerField_permute N U hU r u W hm hW (fun i => Y (π i)) X π.symm).symm

theorem symmetricContainerField_split (N : ℕ) (U : Set R3) (hU : IsOpen U)
    (r : ℝ) (s t : Duration) (W : R3 → ℝ) (hm : Measurable W)
    (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1) (X Z : Start N) :
    (∫⁻ Y, symmetricContainerField N U r s W X Y * symmetricContainerField N U r t W Y Z
      ∂configurationLebesgue N) = symmetricContainerField N U r (addDuration s t) W X Z := by
  let c : ℝ≥0∞ := (N.factorial : ℝ≥0∞)⁻¹
  have hm' (π σ : Equiv.Perm (Fin N)) : Measurable (fun Y : Start N =>
      containerField N U r s W X (fun i => Y (π i)) *
        containerField N U r t W Y (fun i => Z (σ i))) :=
    ((measurable_containerField N U hU r s W hm hW).comp
      (show Measurable (fun Y : Start N => (X, fun i => Y (π i))) by fun_prop)).mul
      (measurable_containerField N U hU r t W hm hW).of_uncurry_right
  have hfirst (u : Duration) (V V' : Start N) (π : Equiv.Perm (Fin N)) :
      containerField N U r u W V (fun i => V' (π i)) =
        containerField N U r u W (fun i => V (π.symm i)) V' := by
    simpa only [Equiv.symm_apply_apply] using
      containerField_permute N U hU r u W hm hW (fun i => V (π.symm i)) V' π
  have he (Y : Start N) :
      symmetricContainerField N U r s W X Y * symmetricContainerField N U r t W Y Z =
        c * c * ∑ π : Equiv.Perm (Fin N), ∑ σ : Equiv.Perm (Fin N),
          containerField N U r s W X (fun i => Y (π i)) *
            containerField N U r t W Y (fun i => Z (σ i)) := by
    simp only [symmetricContainerField, c]
    rw [mul_mul_mul_comm, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [he]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun π _ =>
      Finset.measurable_sum _ fun σ _ => hm' π σ),
    lintegral_finsetSum _ (fun π _ => Finset.measurable_sum _ fun σ _ => hm' π σ)]
  simp_rw [lintegral_finsetSum _ (fun σ _ => hm' _ σ)]
  have hi (π σ : Equiv.Perm (Fin N)) :
      (∫⁻ Y, containerField N U r s W X (fun i => Y (π i)) *
        containerField N U r t W Y (fun i => Z (σ i)) ∂configurationLebesgue N) =
          containerField N U r (addDuration s t) W X (fun i => Z ((σ * π) i)) := by
    simp_rw [hfirst s X _ π]
    rw [← containerField_split N U hU r s t W hm hW]
    exact (hfirst (addDuration s t) X (fun i => Z (σ i)) π).symm
  simp_rw [hi]
  have hs (π : Equiv.Perm (Fin N)) :
      (∑ σ : Equiv.Perm (Fin N),
        containerField N U r (addDuration s t) W X (fun i => Z ((σ*π) i))) =
        ∑ σ : Equiv.Perm (Fin N),
          containerField N U r (addDuration s t) W X (fun i => Z (σ i)) :=
    Equiv.sum_comp (Equiv.mulRight π)
      (fun σ => containerField N U r (addDuration s t) W X (fun i => Z (σ i)))
  simp_rw [hs]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm,
    Fintype.card_fin]
  rw [mul_assoc c c, ← mul_assoc c (N.factorial : ℝ≥0∞),
    ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero N) (by simp), one_mul]
  unfold symmetricContainerField
  rfl

theorem symmetricContainerField_diagonal (N : ℕ) (U : Set R3) (hU : IsOpen U)
    (r : ℝ) (u : Duration) (W : R3 → ℝ) (hm : Measurable W)
    (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1) (X : Start N) :
    symmetricContainerField N U r (addDuration u u) W X X =
      ∫⁻ Y, symmetricContainerField N U r u W X Y *
        symmetricContainerField N U r u W X Y ∂configurationLebesgue N := by
  rw [← symmetricContainerField_split N U hU r u u W hm hW]
  exact lintegral_congr fun Y => congrArg (fun z => symmetricContainerField N U r u W X Y * z)
    (symmetricContainerField_reverse N U hU r u W hm hW Y X)

end SFLean.Full.W.CFD09
