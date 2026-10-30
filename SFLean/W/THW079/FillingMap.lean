module

public import SFLean.W.THW079.Configuration

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW079

open Thermal.Energy Thermal.Spatial

def fillingCoefficient (n k : ℕ) : ℝ :=
  Real.sqrt (Nat.choose (n+k) k) / (Nat.factorial (n+k) : ℝ)

theorem fillingCoefficient_nonneg (n k : ℕ) : 0 ≤ fillingCoefficient n k := by
  exact div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)

theorem fillingCoefficient_pos (n k : ℕ) : 0 < fillingCoefficient n k := by
  apply div_pos
  · exact Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left k n)))
  · exact Nat.cast_pos.mpr (Nat.factorial_pos _)

theorem fillingCoefficient_normalization (n k : ℕ) :
    fillingCoefficient n k ^ 2 * (Nat.factorial (n+k) : ℝ) *
      (Nat.factorial n : ℝ) * (Nat.factorial k : ℝ) = 1 := by
  have hc : (Nat.choose (n+k) k : ℝ) * (Nat.factorial n : ℝ) *
      (Nat.factorial k : ℝ) = (Nat.factorial (n+k) : ℝ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n k
  have hf : (Nat.factorial (n+k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  dsimp only [fillingCoefficient]
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp
  nlinarith [hc]

def fillingMap (g : Geometry) (n k : ℕ) (h : Scalar g k) :
    Scalar g n →L[ℂ] Scalar g (n+k) :=
  (fillingCoefficient n k : ℂ) •
    ∑ π : Equiv.Perm (Fin (n+k)), (permutationCLM g π).comp (tensorConfig g n k h)

theorem fillingMap_apply (g : Geometry) (n k : ℕ) (h : Scalar g k) (f : Scalar g n) :
    fillingMap g n k h f = (fillingCoefficient n k : ℂ) •
      ∑ π : Equiv.Perm (Fin (n+k)), permutationCLM g π (tensorConfig g n k h f) := by
  simp [fillingMap]

theorem fillingMap_formula (g : Geometry) (n k : ℕ) (h : Scalar g k) (f : Scalar g n) :
    ∀ᵐ X ∂configLaw g (n+k),
      fillingMap g n k h f X =
        ((Real.sqrt (Nat.choose (n+k) k) / (Nat.factorial (n+k) : ℝ) : ℝ) : ℂ) *
          ∑ π : Equiv.Perm (Fin (n+k)),
            f (fun i => X (π (Fin.castAdd k i))) * h (fun i => X (π (Fin.natAdd n i))) := by
  have hp (π : Equiv.Perm (Fin (n+k))) :
      ∀ᵐ X ∂configLaw g (n+k),
        permutationCLM g π (tensorConfig g n k h f) X =
          f (fun i => X (π (Fin.castAdd k i))) * h (fun i => X (π (Fin.natAdd n i))) :=
    (coe_permutationCLM g π (tensorConfig g n k h f)).trans
      ((permuteConfig_preserving g π).quasiMeasurePreserving.tendsto_ae.eventually
        (coe_tensorConfig g n k h f))
  rw [fillingMap_apply]
  filter_upwards [Lp.coeFn_smul (fillingCoefficient n k : ℂ)
      (∑ π : Equiv.Perm (Fin (n+k)), permutationCLM g π (tensorConfig g n k h f)),
    Lp.coeFn_finsetSum Finset.univ
      (fun π : Equiv.Perm (Fin (n+k)) => permutationCLM g π (tensorConfig g n k h f)),
    Filter.eventually_all.2 hp] with X hc hs hπ
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hc hs
  rw [hc, hs]
  congr 1
  exact Finset.sum_congr rfl fun π _ => hπ π

theorem norm_fillingMap_le (g : Geometry) (n k : ℕ) (h : Scalar g k) (f : Scalar g n) :
    ‖fillingMap g n k h f‖ ≤ Real.sqrt (Nat.choose (n+k) k) * ‖f‖ * ‖h‖ := by
  rw [fillingMap_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (fillingCoefficient_nonneg n k)]
  calc
    _ ≤ fillingCoefficient n k *
        ∑ π : Equiv.Perm (Fin (n+k)), ‖permutationCLM g π (tensorConfig g n k h f)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (fillingCoefficient_nonneg n k)
    _ = _ := by
      simp only [norm_permutationCLM, norm_tensorConfig, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, fillingCoefficient]
      have hfact : (Nat.factorial (n+k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp

theorem permutationCLM_comp (g : Geometry) {n : ℕ} (π τ : Equiv.Perm (Fin n))
    (f : Scalar g n) :
    permutationCLM g π (permutationCLM g τ f) = permutationCLM g (π * τ) f := by
  change Lp.compMeasurePreserving _ (permuteConfig_preserving g π)
    (Lp.compMeasurePreserving _ (permuteConfig_preserving g τ) f) = _
  rw [← Lp.compMeasurePreserving_comp_apply]
  rfl

theorem fillingMap_permutation_invariant (g : Geometry) (n k : ℕ) (h : Scalar g k)
    (f : Scalar g n) (τ : Equiv.Perm (Fin (n+k))) :
    permutationCLM g τ (fillingMap g n k h f) = fillingMap g n k h f := by
  rw [fillingMap_apply, map_smul, map_sum]
  simp only [permutationCLM_comp]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ)
    (fun π => permutationCLM g π (tensorConfig g n k h f))

theorem fillingMap_exists_formula (p : Parameters) (k : ℕ)
    (ψ : Jet p.geometry k) :
    ∀ n, ∃ U : Scalar p.geometry n →L[ℂ] Scalar p.geometry (n+k),
      ∀ f, ∀ᵐ X ∂configLaw p.geometry (n+k),
        U f X = ((Real.sqrt (Nat.choose (n+k) k) / (Nat.factorial (n+k) : ℝ) : ℝ) : ℂ) *
          ∑ π : Equiv.Perm (Fin (n+k)),
            f (fun i => X (π (Fin.castAdd k i))) * ψ.1 (fun i => X (π (Fin.natAdd n i))) := by
  intro n
  exact ⟨fillingMap p.geometry n k ψ.1, fillingMap_formula p.geometry n k ψ.1⟩

end SFLean.Full.W.THW079
