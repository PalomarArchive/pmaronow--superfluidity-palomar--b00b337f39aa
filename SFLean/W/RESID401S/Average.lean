module

public import SFLean.W.OPW010.CarrierDensity

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID401S
open Operators

def permutationAverage {N : ℕ} (k : Ambient N → Ambient N → ℂ)
    (X Y : Ambient N) : ℂ :=
  (N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), k X (ambientPermute σ Y)

theorem permutationAverage_action {N : ℕ} (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (k : Ambient N → Ambient N → ℂ) (f : containerSpace N U a) (X : Ambient N)
    (hi : Integrable (fun Y => k X Y * (f : ContainerL2 N) Y) (ambientLaw N)) :
    Integrable (fun Y => permutationAverage k X Y * (f : ContainerL2 N) Y) (ambientLaw N) ∧
    (∫ Y, permutationAverage k X Y * (f : ContainerL2 N) Y ∂ambientLaw N) =
      ∫ Y, k X Y * (f : ContainerL2 N) Y ∂ambientLaw N := by
  classical
  have he (σ : Equiv.Perm (Fin N)) :
      (fun Y => k X (ambientPermute σ Y) * (f : ContainerL2 N) (ambientPermute σ Y))
        =ᵐ[ambientLaw N] (fun Y => k X (ambientPermute σ Y) * (f : ContainerL2 N) Y) := by
    filter_upwards [(OPW010.carrier_subset_physical N U a hU f.property).2 σ] with Y hY
    rw [hY]
  have his (σ : Equiv.Perm (Fin N)) :
      Integrable (fun Y => k X (ambientPermute σ Y) * (f : ContainerL2 N) Y)
        (ambientLaw N) :=
    ((OPW010.permutation_preserves σ).integrable_comp_of_integrable hi).congr (he σ)
  have hes (σ : Equiv.Perm (Fin N)) :
      (∫ Y, k X (ambientPermute σ Y) * (f : ContainerL2 N) Y ∂ambientLaw N) =
        ∫ Y, k X Y * (f : ContainerL2 N) Y ∂ambientLaw N := by
    calc
      _ = ∫ Y, k X (ambientPermute σ Y) *
          (f : ContainerL2 N) (ambientPermute σ Y) ∂ambientLaw N :=
        (integral_congr_ae (he σ)).symm
      _ = _ := (OPW010.permutation_preserves σ).integral_comp
        (OPW010.permutation σ).toHomeomorph.measurableEmbedding
        (fun Y => k X Y * (f : ContainerL2 N) Y)
  constructor
  · convert (integrable_finsetSum Finset.univ (fun σ _ => his σ)).const_mul
      (N.factorial : ℂ)⁻¹ using 1
    funext Y
    simp only [permutationAverage, mul_assoc, Finset.sum_mul]
  · simp only [permutationAverage, mul_assoc, Finset.sum_mul]
    rw [integral_const_mul, integral_finsetSum _ (fun σ _ => his σ)]
    simp only [hes, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)), one_mul]

end SFLean.Full.W.RESID401S
