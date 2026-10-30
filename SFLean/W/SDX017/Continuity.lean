module

public import SFLean.W.SDX017.Heat
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped BigOperators Topology
open SFLean.Full.Thermal.Sandwich

namespace SFLean.Full.W.SDX017

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem heat_difference_norm_sq (K : Hamiltonian H I) (hK : HeatRegular K)
    (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (f : H) :
    (∑' i, (Real.exp (-t * K.energy i) - Real.exp (-s * K.energy i)) ^ 2 *
      ‖inner ℂ (K.basis i) f‖ ^ 2) = ‖heat K t f - heat K s f‖ ^ 2 := by
  have hp := (basis_hasSum_norm_sq K (heat K t f - heat K s f)).tsum_eq
  simpa only [inner_sub_right, heat_coefficient K hK t ht,
    heat_coefficient K hK s hs, ← sub_mul, norm_mul, mul_pow,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hp

theorem heat_weight_bound (K : Hamiltonian H I) (B : ℝ) (hB : ∀ i, B ≤ K.energy i)
    (T t : ℝ) (ht : 0 ≤ t) (hT : t ≤ T) (i : I) :
    Real.exp (-t * K.energy i) ≤ Real.exp (T * |B|) := by
  apply Real.exp_le_exp.mpr
  calc
    -t * K.energy i = t * (-K.energy i) := by ring
    _ ≤ t * |B| := mul_le_mul_of_nonneg_left
      ((neg_le_neg (hB i)).trans (neg_le_abs B)) ht
    _ ≤ T * |B| := mul_le_mul_of_nonneg_right hT (abs_nonneg B)

theorem HeatStrongContinuityStatement_holds (K : Hamiltonian H I) :
    HeatStrongContinuityStatement K := by
  intro hK f s hs
  obtain ⟨B, hB⟩ := hK.1
  let T := s + 1
  let C := Real.exp (T * |B|)
  have hC : 0 < C := Real.exp_pos _
  have hsT : s ≤ T := by dsimp [T]; linarith
  have hs0 : 0 ≤ s := hs
  have hsum : Summable (fun i => (2 * C) ^ 2 * ‖inner ℂ (K.basis i) f‖ ^ 2) :=
    (basis_hasSum_norm_sq K f).summable.mul_left _
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[Ici 0] s)
    (f := fun t : ℝ => fun i =>
      (Real.exp (-t * K.energy i) - Real.exp (-s * K.energy i)) ^ 2 *
        ‖inner ℂ (K.basis i) f‖ ^ 2)
    (g := fun _ : I => (0 : ℝ)) hsum ?_ ?_
  · have heq : (fun t : ℝ => ∑' i,
        (Real.exp (-t * K.energy i) - Real.exp (-s * K.energy i)) ^ 2 *
          ‖inner ℂ (K.basis i) f‖ ^ 2) =ᶠ[𝓝[Ici 0] s]
        (fun t => ‖heat K t f - heat K s f‖ ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact heat_difference_norm_sq K hK t s ht hs0 f
    have hd : Tendsto (fun t => ‖heat K t f - heat K s f‖ ^ 2)
        (𝓝[Ici 0] s) (𝓝 0) := by
      simpa only [tsum_zero] using hlim.congr' heq
    have hn := Real.continuous_sqrt.continuousAt.tendsto.comp hd
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hn
  · intro i
    have hi : Continuous (fun t : ℝ =>
        (Real.exp (-t * K.energy i) - Real.exp (-s * K.energy i)) ^ 2 *
          ‖inner ℂ (K.basis i) f‖ ^ 2) := by fun_prop
    simpa only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul] using
      (hi.tendsto s).mono_left nhdsWithin_le_nhds
  · have htT : ∀ᶠ t : ℝ in 𝓝[Ici 0] s, t ≤ T :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (by dsimp [T]; linarith))
    filter_upwards [self_mem_nhdsWithin, htT] with t ht htT
    intro i
    have hti := heat_weight_bound K B hB T t ht htT i
    have hsi := heat_weight_bound K B hB T s hs0 hsT i
    change Real.exp (-t * K.energy i) ≤ C at hti
    change Real.exp (-s * K.energy i) ≤ C at hsi
    have hab : |Real.exp (-t * K.energy i) - Real.exp (-s * K.energy i)| ≤ 2 * C :=
      abs_le.mpr ⟨by linarith [Real.exp_pos (-t * K.energy i)],
        by linarith [Real.exp_pos (-s * K.energy i)]⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hab 2)

end SFLean.Full.W.SDX017
