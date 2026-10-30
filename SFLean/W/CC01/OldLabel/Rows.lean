module

public import SFLean.W.CC01.OldLabel.Pairing
public import SFLean.W.NIX020.KernelAverage
public import SFLean.W.F2OP001.Parseval

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.OldLabel
open SFLean.Full.Operators SFLean.Full.Normal SFLean.Full.Defs

theorem oldKernelAverage_zero_outside_left (n : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) (X Y : Configuration (n + 1) L)
    (hX : X ∉ torusAllowed (n + 1) L a) :
    NIX021.oldKernelAverage n L a β X Y = 0 := by
  simp only [NIX021.oldKernelAverage,
    NIX020.killedKernel_zero_outside (n + 1) L a β X _ hX,
    Finset.sum_const_zero, mul_zero]

theorem oldKernelAverage_zero_outside_right (n : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) (X Y : Configuration (n + 1) L)
    (hY : Y ∉ torusAllowed (n + 1) L a) :
    NIX021.oldKernelAverage n L a β X Y = 0 := by
  rw [NIX021.oldKernelAverage_symm]
  exact oldKernelAverage_zero_outside_left n L a β Y X hY

theorem oldKernelAverage_uniform_bound (n : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y,
      NIX021.oldKernelAverage n L a β X Y ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hb⟩ := FOX011.torusBridge_uniform_bound (n + 1) L β
  refine ⟨C, hC, fun X Y => ?_⟩
  have hk (σ : Equiv.Perm (Fin n)) :
      Paths.killedKernel (n + 1) L a β X (oldPermute σ Y) ≤ ENNReal.ofReal C :=
    (measure_mono (subset_univ _)).trans (hb _ _)
  calc
    _ ≤ (n.factorial : ℝ≥0∞)⁻¹ * ∑ _ : Equiv.Perm (Fin n), ENNReal.ofReal C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hk σ) zero_le
    _ = ENNReal.ofReal C := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, ENNReal.inv_mul_cancel
        (by exact_mod_cast Nat.factorial_ne_zero n) (by simp), one_mul]

theorem oldKernelRow_memLp (n : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) (X : Configuration (n + 1) L) :
    MemLp (fun Y => ((NIX021.oldKernelAverage n L a β X Y).toReal : ℂ))
      2 (torusLaw (n + 1) L) := by
  letI := OPW009.torusLaw_finite (n + 1) L
  obtain ⟨C, hC, hb⟩ := oldKernelAverage_uniform_bound n L a β
  apply MemLp.of_bound
    (Complex.measurable_ofReal.comp
      (((NIX021.measurable_oldKernelAverage n L a β).comp
        (measurable_const.prodMk measurable_id)).ennreal_toReal)).aestronglyMeasurable C
  exact Eventually.of_forall fun Y => by
    change ‖((NIX021.oldKernelAverage n L a β X Y).toReal : ℂ)‖ ≤ C
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb X Y)).trans_eq
      (ENNReal.toReal_ofReal hC.le)

def oldKernelRow (n : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration)
    (X : Configuration (n + 1) L) : TorusL2 (n + 1) L :=
  (oldKernelRow_memLp n L a β X).toLp _

theorem oldKernelRow_ae (n : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration)
    (X : Configuration (n + 1) L) :
    oldKernelRow n L a β X =ᵐ[torusLaw (n + 1) L]
      fun Y => ((NIX021.oldKernelAverage n L a β X Y).toReal : ℂ) :=
  (oldKernelRow_memLp n L a β X).coeFn_toLp

theorem oldKernelRow_supported (n : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration)
    (X : Configuration (n + 1) L) :
    ∀ᵐ Y ∂torusLaw (n + 1) L, Y ∉ torusAllowed (n + 1) L a →
      oldKernelRow n L a β X Y = 0 := by
  filter_upwards [oldKernelRow_ae n L a β X] with Y hY
  intro hout
  rw [hY, oldKernelAverage_zero_outside_right n L a β X Y hout]
  simp

theorem oldKernelRow_invariant (n : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration)
    (X : Configuration (n + 1) L) (σ : Equiv.Perm (Fin n)) :
    NIX021.oldPullback σ (oldKernelRow n L a β X) = oldKernelRow n L a β X := by
  apply Lp.ext
  filter_upwards [NIX021.oldPullback_ae σ (oldKernelRow n L a β X),
    (NIX021.oldPermute_measurePreserving σ).quasiMeasurePreserving.ae_eq_comp
      (oldKernelRow_ae n L a β X), oldKernelRow_ae n L a β X] with Y hp hc hY
  dsimp only [Function.comp_apply] at hc
  rw [hp, hc, hY, NIX021.oldKernelAverage_invariant_right]

theorem oldKernelRow_projection (n : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration)
    (X : Configuration (n + 1) L) :
    NIX021.oldProjection n L (oldKernelRow n L a β X) = oldKernelRow n L a β X :=
  NIX021.oldProjection_eq_self _ (oldKernelRow_invariant n L a β X)

theorem oldKernelRow_zero_outside (n : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration)
    (X : Configuration (n + 1) L) (hX : X ∉ torusAllowed (n + 1) L a) :
    oldKernelRow n L a β X = 0 := by
  apply Lp.ext
  filter_upwards [oldKernelRow_ae n L a β X,
    Lp.coeFn_zero ℂ 2 (torusLaw (n + 1) L)] with Y hY hzero
  rw [hY, hzero, oldKernelAverage_zero_outside_left n L a β X Y hX]
  simp

theorem oldKernelRow_norm_sq (n : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration)
    (X : Configuration (n + 1) L) :
    ENNReal.ofReal (‖oldKernelRow n L a β X‖ ^ 2) =
      ∫⁻ Y in torusAllowed (n + 1) L a,
        NIX021.oldKernelAverage n L a β X Y ^ 2 ∂torusLaw (n + 1) L := by
  rw [← F2OP001.l2_norm_square_integral]
  calc
    _ = ∫⁻ Y, NIX021.oldKernelAverage n L a β X Y ^ 2 ∂torusLaw (n + 1) L := by
      apply lintegral_congr_ae
      filter_upwards [oldKernelRow_ae n L a β X] with Y hY
      rw [hY, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
          (oldKernelAverage_ne_top n L a β X Y)]
    _ = _ := (setLIntegral_eq_of_support_subset (fun Y hY => by
      by_contra hout
      exact hY (by simp [oldKernelAverage_zero_outside_right n L a β X Y hout]))).symm

theorem permutation_trace_eq_row_norm (n : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) :
    ((n.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
      ∫⁻ X in torusAllowed (n + 1) L a,
        Paths.killedKernel (n + 1) L a β X (oldPermute σ X)
        ∂torusLaw (n + 1) L) =
      ∫⁻ X, ENNReal.ofReal
        (‖oldKernelRow n L a (Paths.halfDuration β) X‖ ^ 2) ∂torusLaw (n + 1) L := by
  rw [NIX021.permutation_trace_half_square]
  simp_rw [← oldKernelRow_norm_sq]
  apply setLIntegral_eq_of_support_subset
  intro X hX
  by_contra hout
  exact hX (by simp [oldKernelRow_zero_outside n L a (Paths.halfDuration β) X hout])

end SFLean.Full.W.CC01.OldLabel
