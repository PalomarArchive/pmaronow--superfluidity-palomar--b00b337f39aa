module

public import SFLean.Full.Torus.Exposure

@[expose] public section

noncomputable section
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.CC01.Dens
open SFLean.Full.Torus

/-- A finite equivalence class, with no arbitrary choice of a representative. -/
def finiteClass {I : Type*} [Fintype I] (R : I → I → Prop) (i : I) : Finset I :=
  Finset.univ.filter (R i)

theorem finiteClass_eq {I : Type*} [Fintype I] (R : I → I → Prop)
    (hR : Equivalence R) {i j : I} (hij : R i j) :
    finiteClass R i = finiteClass R j := by
  ext k
  simp only [finiteClass, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hik => hR.trans (hR.symm hij) hik, fun hjk => hR.trans hij hjk⟩

/-- Averaging over every representative exactly cancels the class multiplicity. -/
theorem finite_class_average {I : Type*} [Fintype I] (R : I → I → Prop)
    (hR : Equivalence R) (f : I → ℝ≥0∞) :
    (∑ i, ((finiteClass R i).card : ℝ≥0∞)⁻¹ * ∑ j ∈ finiteClass R i, f j) = ∑ j, f j := by
  classical
  have hnonzero (i : I) : ((finiteClass R i).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨i, by simp [finiteClass, hR.refl i]⟩).ne'
  simp_rw [finiteClass, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hterm (i : I) :
      (if R i j then ((Finset.univ.filter (R i)).card : ℝ≥0∞)⁻¹ * f j else 0) =
        if R j i then ((finiteClass R j).card : ℝ≥0∞)⁻¹ * f j else 0 := by
    by_cases hij : R i j
    · rw [ite_eq_left hij, ite_eq_left (hR.symm hij)]
      change ((finiteClass R i).card : ℝ≥0∞)⁻¹ * f j = _
      rw [finiteClass_eq R hR hij]
    · rw [ite_eq_right hij, ite_eq_right (fun hji => hij (hR.symm hji))]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  change (∑ _i ∈ finiteClass R j, ((finiteClass R j).card : ℝ≥0∞)⁻¹ * f j) = f j
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (hnonzero j) (by simp), one_mul]

/-- The full permutations that share the same exposed assignment on frozen rows. -/
def agreesOutside (p : SlabParams) (L : Allocation p)
    (σ τ : Equiv.Perm (Row p)) : Prop :=
  ∀ i ∉ retained p L, σ i = τ i

theorem agreesOutside_equivalence (p : SlabParams) (L : Allocation p) :
    Equivalence (agreesOutside p L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ i _
    rfl
  · intro σ τ h i hi
    exact (h i hi).symm
  · intro σ τ υ hστ hτυ i hi
    exact (hστ i hi).trans (hτυ i hi)

theorem frozen_permutation_average (p : SlabParams) (L : Allocation p)
    (f : Equiv.Perm (Row p) → ℝ≥0∞) :
    (∑ σ, ((finiteClass (agreesOutside p L) σ).card : ℝ≥0∞)⁻¹ *
      ∑ τ ∈ finiteClass (agreesOutside p L) σ, f τ) = ∑ τ, f τ :=
  finite_class_average (agreesOutside p L) (agreesOutside_equivalence p L) f

end SFLean.Full.W.CC01.Dens
