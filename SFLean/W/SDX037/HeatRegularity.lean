module

public import SFLean.Full.Thermal.Sandwich.OperatorAdapters
public import SFLean.W.SDX037.SpectralForms

@[expose] public section

noncomputable section

open scoped BigOperators
open SFLean.Full.Thermal.Sandwich

namespace SFLean.Full.W.SDX037

variable {H F AIndex BIndex : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem restriction_basis_formValue (K : Hamiltonian H AIndex)
    (L : Hamiltonian F BIndex) (i : H →ₗᵢ[ℂ] F)
    (hR : FormRestriction K L i) (j : AIndex) :
    formValue L (i (K.basis j)) = K.energy j := by
  rw [← basis_formValue K j]
  exact congrArg Complex.re
    (hR.2 (K.basis j) (basis_mem_formDomain K j)
      (K.basis j) (basis_mem_formDomain K j)).symm

theorem restriction_lower_bound (K : Hamiltonian H AIndex)
    (L : Hamiltonian F BIndex) (i : H →ₗᵢ[ℂ] F)
    (hR : FormRestriction K L i) (B : ℝ) (hB : ∀ n, B ≤ L.energy n) :
    ∀ j, B ≤ K.energy j := by
  intro j
  have hD := (hR.1 (K.basis j)).mp (basis_mem_formDomain K j)
  have hb := formValue_lower_bound L B hB (i (K.basis j)) hD
  simpa only [i.norm_map, K.basis.orthonormal.norm_eq_one, one_pow, mul_one,
    restriction_basis_formValue K L i hR j] using hb

/-- Restricting the form decreases every finite heat trace. -/
theorem restriction_heat_bound (K : Hamiltonian H AIndex)
    (L : Hamiltonian F BIndex) (i : H →ₗᵢ[ℂ] F)
    (hR : FormRestriction K L i) (t : ℝ)
    (hheat : Summable (fun n => Real.exp (-t * L.energy n))) :
    Summable (fun j => Real.exp (-t * K.energy j)) ∧
      heatTrace K t ≤ heatTrace L t := by
  let p (j : AIndex) (n : BIndex) : ℝ :=
    ‖inner ℂ (L.basis n) (i (K.basis j))‖ ^ 2
  have hrows (j : AIndex) :
      Summable (fun n => Real.exp (-t * L.energy n) * p j n) ∧
      Real.exp (-t * K.energy j) ≤ ∑' n, Real.exp (-t * L.energy n) * p j n := by
    have hD := (hR.1 (K.basis j)).mp (basis_mem_formDomain K j)
    have hnorm : ‖i (K.basis j)‖ = 1 := by
      rw [i.norm_map, K.basis.orthonormal.norm_eq_one]
    simpa only [p, restriction_basis_formValue K L i hR j] using
      unit_form_heat_bound L t (i (K.basis j)) hD hnorm hheat
  have hon : Orthonormal ℂ (fun j => i (K.basis j)) :=
    K.basis.orthonormal.comp_linearIsometry i
  have hbessel (S : Finset AIndex) (n : BIndex) : ∑ j ∈ S, p j n ≤ 1 := by
    simpa only [p, norm_inner_symm (L.basis n), L.basis.orthonormal.norm_eq_one,
      one_pow] using hon.sum_inner_products_le (s := S) (L.basis n)
  have hsum (S : Finset AIndex) :
      ∑ j ∈ S, Real.exp (-t * K.energy j) ≤ heatTrace L t := by
    change _ ≤ ∑' n, Real.exp (-t * L.energy n)
    calc
      ∑ j ∈ S, Real.exp (-t * K.energy j)
          ≤ ∑ j ∈ S, ∑' n, Real.exp (-t * L.energy n) * p j n :=
        Finset.sum_le_sum (fun j _ => (hrows j).2)
      _ = ∑' n, ∑ j ∈ S, Real.exp (-t * L.energy n) * p j n :=
        (Summable.tsum_finsetSum (fun j _ => (hrows j).1)).symm
      _ ≤ ∑' n, Real.exp (-t * L.energy n) := by
        apply Summable.tsum_le_tsum _ (summable_sum (fun j _ => (hrows j).1)) hheat
        intro n
        rw [← Finset.mul_sum]
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (hbessel S n) (Real.exp_nonneg (-t * L.energy n))
  exact ⟨summable_of_sum_le (fun _ => Real.exp_nonneg _) hsum,
    Real.tsum_le_of_sum_le (fun _ => Real.exp_nonneg _) hsum⟩

theorem SubspaceHeatRegularityStatement_holds (K : Hamiltonian H AIndex)
    (L : Hamiltonian F BIndex) (i : H →ₗᵢ[ℂ] F) :
    SFLean.Full.Thermal.Sandwich.SubspaceHeatRegularityStatement K L i := by
  intro hL hR
  obtain ⟨B, hB⟩ := hL.1
  exact ⟨⟨B, restriction_lower_bound K L i hR B hB⟩,
    fun t ht => (restriction_heat_bound K L i hR t (hL.2 t ht)).1⟩

end SFLean.Full.W.SDX037
