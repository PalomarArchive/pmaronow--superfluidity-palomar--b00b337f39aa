module

public import SFLean.W.SDX016.Regularity
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

noncomputable section
open Set
open scoped BigOperators Topology

namespace SFLean.Full.W.AMM21
open SFLean.Full.Thermal.Sandwich

variable {H I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem exp_weighted_mean_le (w x : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : HasSum w 1)
    (hx : Summable (fun i => w i * x i))
    (he : Summable (fun i => w i * Real.exp (x i))) :
    Real.exp (∑' i, w i * x i) ≤ ∑' i, w i * Real.exp (x i) := by
  let m := ∑' i, w i * x i
  have hl : HasSum (fun i => Real.exp m * (w i + (w i * x i - w i * m)))
      (Real.exp m) := by
    have h := (hm.add (hx.hasSum.sub (hm.mul_right m))).mul_left (Real.exp m)
    change HasSum _ (Real.exp m * (1 + (m - 1 * m))) at h
    simpa only [one_mul, sub_self, add_zero, mul_one] using h
  rw [← hl.tsum_eq]
  apply hl.summable.tsum_le_tsum _ he
  intro i
  calc
    Real.exp m * (w i + (w i * x i - w i * m)) =
        (Real.exp m * w i) * (x i - m + 1) := by ring
    _ ≤ (Real.exp m * w i) * Real.exp (x i - m) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
        (mul_nonneg (Real.exp_nonneg _) (hw i))
    _ = w i * Real.exp (x i) := by
      rw [mul_right_comm, ← Real.exp_add]
      rw [show m + (x i - m) = x i by ring, mul_comm]

theorem spectral_exp_mean_le (K : Hamiltonian H I) (hK : HeatRegular K)
    (t : ℝ) (ht : 0 < t) (f : H) (hf : f ∈ formDomain K) (hn : ‖f‖ = 1) :
    Real.exp (-t * formValue K f) ≤
      ∑' i, Real.exp (-t * K.energy i) * ‖inner ℂ (K.basis i) f‖ ^ 2 := by
  have hm : HasSum (fun i => ‖inner ℂ (K.basis i) f‖ ^ 2) 1 := by
    simpa only [hn, one_pow] using SDX016.coefficients_hasSum K.basis f
  have hb (i : I) : ‖inner ℂ (K.basis i) f‖ ^ 2 ≤ 1 := by
    exact hm.summable.le_tsum i (fun _ _ => sq_nonneg _) |>.trans_eq hm.tsum_eq
  have he : Summable (fun i => ‖inner ℂ (K.basis i) f‖ ^ 2 *
      Real.exp (-t * K.energy i)) := by
    apply Summable.of_nonneg_of_le (fun i => by positivity) _ (hK.2 t ht)
    intro i
    exact mul_le_of_le_one_left (Real.exp_nonneg _) (hb i)
  have hx := (SDX016.formValue_hasSum K f hf).mul_left (-t)
  have hx' : HasSum (fun i => ‖inner ℂ (K.basis i) f‖ ^ 2 * (-t * K.energy i))
      (-t * formValue K f) := by
    convert hx using 1
    ext i
    ring
  have h := exp_weighted_mean_le (fun i => ‖inner ℂ (K.basis i) f‖ ^ 2)
    (fun i => -t * K.energy i) (fun i => sq_nonneg _) hm hx'.summable he
  rw [hx'.tsum_eq] at h
  simpa only [mul_comm] using h

theorem formValue_basis (K : Hamiltonian H I) (i : I) :
    formValue K (K.basis i) = K.energy i := by
  classical
  have hon := orthonormal_iff_ite.mp K.basis.orthonormal
  have hs : HasSum (fun j => K.energy j * ‖inner ℂ (K.basis j) (K.basis i)‖ ^ 2)
      (K.energy i) := by
    convert (hasSum_ite_eq i (K.energy i : ℝ)) using 1
    ext j
    by_cases hj : j = i
    · subst j
      simp only [hon, ite_true, norm_one, one_pow, mul_one]
    · simp only [hon, ite_eq_right hj, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
  exact ((SDX016.formValue_hasSum K _ (SDX016.basis_mem_formDomain K i)).unique hs)

/-- A lower comparison of quadratic forms controls the complete positive-time trace. -/
theorem heat_summable_of_form_lower (K : Hamiltonian H I) (L : Hamiltonian H J)
    (hK : HeatRegular K) (C : ℝ)
    (hD : formDomain L ⊆ formDomain K)
    (hform : ∀ f ∈ formDomain L,
      formValue K f - C * ‖f‖ ^ 2 ≤ formValue L f)
    (t : ℝ) (ht : 0 < t) :
    Summable (fun j => Real.exp (-t * L.energy j)) ∧
      heatTrace L t ≤ Real.exp (t * C) * heatTrace K t := by
  classical
  have hs (j : J) : Summable (fun i => Real.exp (-t * K.energy i) *
      ‖inner ℂ (K.basis i) (L.basis j)‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun i => by positivity) _ (hK.2 t ht)
    intro i
    have hn := norm_inner_le_norm (𝕜 := ℂ) (K.basis i) (L.basis j)
    rw [K.basis.orthonormal.norm_eq_one, L.basis.orthonormal.norm_eq_one,
      mul_one] at hn
    have hsq : ‖inner ℂ (K.basis i) (L.basis j)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (inner ℂ (K.basis i) (L.basis j))]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) hsq
  have hp (j : J) : Real.exp (-t * L.energy j) ≤
      Real.exp (t * C) * ∑' i, Real.exp (-t * K.energy i) *
        ‖inner ℂ (K.basis i) (L.basis j)‖ ^ 2 := by
    have hj := SDX016.basis_mem_formDomain L j
    have hq := hform (L.basis j) hj
    rw [formValue_basis, L.basis.orthonormal.norm_eq_one, one_pow, mul_one] at hq
    calc
      Real.exp (-t * L.energy j) ≤
          Real.exp (t * C) * Real.exp (-t * formValue K (L.basis j)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (spectral_exp_mean_le K hK t ht _ (hD hj) (L.basis.orthonormal.norm_eq_one j))
        (Real.exp_nonneg _)
  have hfinite (s : Finset J) : (∑ j ∈ s, Real.exp (-t * L.energy j)) ≤
      Real.exp (t * C) * heatTrace K t := by
    calc
      _ ≤ ∑ j ∈ s, Real.exp (t * C) * ∑' i, Real.exp (-t * K.energy i) *
          ‖inner ℂ (K.basis i) (L.basis j)‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => hp j
      _ = Real.exp (t * C) * ∑' i, Real.exp (-t * K.energy i) *
          (∑ j ∈ s, ‖inner ℂ (K.basis i) (L.basis j)‖ ^ 2) := by
        rw [← Finset.mul_sum, ← (hasSum_sum (fun j (_ : j ∈ s) => (hs j).hasSum)).tsum_eq]
        simp only [Finset.mul_sum]
      _ ≤ Real.exp (t * C) * heatTrace K t := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        apply Summable.tsum_le_tsum _
          ((hasSum_sum (fun j (_ : j ∈ s) => (hs j).hasSum)).summable.congr
            (fun i => (Finset.mul_sum s _ _).symm)) (hK.2 t ht)
        intro i
        apply mul_le_of_le_one_right (Real.exp_nonneg _)
        have h := L.basis.orthonormal.sum_inner_products_le (K.basis i) (s := s)
        simpa only [norm_inner_symm (K.basis i), K.basis.orthonormal.norm_eq_one,
          one_pow] using h
  have hsum := summable_of_sum_le (fun j => (Real.exp_pos _).le) hfinite
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfinite⟩

theorem heatRegular_of_form_lower (K : Hamiltonian H I) (L : Hamiltonian H J)
    (hK : HeatRegular K) (C : ℝ)
    (hD : formDomain L ⊆ formDomain K)
    (hform : ∀ f ∈ formDomain L,
      formValue K f - C * ‖f‖ ^ 2 ≤ formValue L f) : HeatRegular L := by
  obtain ⟨B, hB⟩ := hK.1
  refine ⟨⟨B - C, ?_⟩, fun t ht => (heat_summable_of_form_lower K L hK C hD hform t ht).1⟩
  intro j
  have hj := SDX016.basis_mem_formDomain L j
  have hlow := SDX016.formValue_lower_bound K B hB (L.basis j) (hD hj)
  have hcomp := hform (L.basis j) hj
  rw [formValue_basis, L.basis.orthonormal.norm_eq_one, one_pow, mul_one] at hcomp
  rw [L.basis.orthonormal.norm_eq_one, one_pow, mul_one] at hlow
  linarith

end SFLean.Full.W.AMM21
