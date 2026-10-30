module

public import SFLean.W.WSFK03.Measurable
public import SFLean.W.WSFK03.Lattice

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology Classical

namespace SFLean.Full.W.WSFK03
open SFLean.Full.Contrib.BHYP
open SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι]

theorem expectedWeight_bound (L : Operators.Length) (κ : ι → ℝ)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (V : Periodic ι L → ℝ) (hV : Measurable V)
    (M : ℝ) (hM : ∀ x, |V x| ≤ M) (t : Duration) (x y : Euclidean ι) :
    ‖∫ w, pathWeight G V t (pinnedPath L κ t x y w) ∂bridgeNoiseLaw ι‖ ≤
      Real.exp (t.val * M) := by
  let := bridgeNoise_probability ι
  have hi := pinnedWeight_integrable L κ G hG V hV M hM t x y
  calc
    _ ≤ ∫ w, ‖pathWeight G V t (pinnedPath L κ t x y w)‖ ∂bridgeNoiseLaw ι :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _, Real.exp (t.val * M) ∂bridgeNoiseLaw ι :=
      integral_mono hi.norm (integrable_const _) (fun w => weight_bound G V M hM t _
        (potential_integrable L V hV M hM _))
    _ = _ := by simp

theorem gaussian_nonneg (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (t : Duration) (x y : Euclidean ι) : 0 ≤ gaussianDensity ι κ t x y := by
  unfold gaussianDensity
  apply Finset.prod_nonneg
  intro i _
  have hi := hκ i
  have ht := t.property
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)

theorem mass_le_bound (L : Operators.Length) (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (V : Periodic ι L → ℝ) (hV : Measurable V)
    (M : ℝ) (hM : ∀ x, |V x| ≤ M) (t : Duration) (x y : Periodic ι L) :
    periodicMass ι L κ G V t x y ≤
      latticeBound L κ t * ENNReal.ofReal (Real.exp (t.val * M)) := by
  unfold periodicMass
  rw [latticeBound, ← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro k
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => majorant_nonneg L κ hκ t i (k i)),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => majorant_nonneg L κ hκ t i (k i))]
  apply ENNReal.ofReal_le_ofReal
  let X : Euclidean ι := WithLp.toLp 2 (periodicRepresentative ι L x)
  let Y : Euclidean ι := WithLp.toLp 2
    (fun i => periodicRepresentative ι L y i + L.val * (k i : ℝ))
  change gaussianDensity ι κ t X Y *
    (∫ w, pathWeight G V t (pinnedPath L κ t X Y w) ∂bridgeNoiseLaw ι) ≤ _
  have hi : (∫ w, pathWeight G V t (pinnedPath L κ t X Y w) ∂bridgeNoiseLaw ι) ≤
      Real.exp (t.val * M) :=
    (le_abs_self _).trans (expectedWeight_bound L κ G hG V hV M hM t X Y)
  calc
    _ ≤ gaussianDensity ι κ t X Y * Real.exp (t.val * M) :=
      mul_le_mul_of_nonneg_left hi (gaussian_nonneg κ hκ t X Y)
    _ ≤ _ := mul_le_mul_of_nonneg_right (gaussian_domination L κ hκ t x y k)
      (Real.exp_nonneg _)

theorem mass_finite (L : Operators.Length) (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (V : Periodic ι L → ℝ) (hV : Measurable V)
    (M : ℝ) (hM : ∀ x, |V x| ≤ M) (t : Duration) (x y : Periodic ι L) :
    periodicMass ι L κ G V t x y ≠ ⊤ :=
  ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (latticeBound_finite L κ hκ t) ENNReal.ofReal_ne_top)
    (mass_le_bound L κ hκ G hG V hV M hM t x y)

theorem kernel_uniform_bound (L : Operators.Length) (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (V : Periodic ι L → ℝ) (hV : Measurable V)
    (M : ℝ) (hM : ∀ x, |V x| ≤ M) (t : Duration) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖periodicKernel ι L κ G V t x y‖ ≤ C := by
  refine ⟨(latticeBound L κ t * ENNReal.ofReal (Real.exp (t.val * M))).toReal,
    ENNReal.toReal_nonneg, fun x y => ?_⟩
  rw [kernel_eq_toReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (latticeBound_finite L κ hκ t) ENNReal.ofReal_ne_top)
    (mass_le_bound L κ hκ G hG V hV M hM t x y)

theorem PeriodicKernelBoundStatement_holds :
    SFLean.Full.Contrib.WSFK.PeriodicKernelBoundStatement := by
  intro ι _ _ L κ hκ G hG V hV hbound t
  obtain ⟨M, hM⟩ := hbound
  exact ⟨kernel_measurable L κ G hG V hV t, kernel_uniform_bound L κ hκ G hG V hV M hM t⟩

end SFLean.Full.W.WSFK03
