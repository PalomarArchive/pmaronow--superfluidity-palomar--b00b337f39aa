module

public import SFLean.W.ACAL20.KernelIntegrability

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID205
open Thermal.Energy

abbrev featureLaw (g : Geometry) (n : ℕ) : Measure (ℕ × Config n) :=
  Measure.count.prod (configLaw g n)

def weightedVector {g : Geometry} {j : ℕ} (σ : State g j)
    (z : ℕ × Config j) : ℂ :=
  (Real.sqrt (σ.weight z.1) : ℂ) * (σ.vector z.1).1 z.2

theorem weightedVector_stronglyMeasurable {g : Geometry} {j : ℕ} (σ : State g j) :
    StronglyMeasurable (weightedVector σ) := by
  exact THX006.stronglyMeasurable_countable_family fun n =>
    (Lp.stronglyMeasurable (σ.vector n).1).const_mul (Real.sqrt (σ.weight n) : ℂ)

theorem weightedVector_norm_sq {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) (z : ℕ × Config j) :
    ‖weightedVector σ z‖ ^ 2 = σ.weight z.1 * ‖(σ.vector z.1).1 z.2‖ ^ 2 := by
  simp only [weightedVector, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hσ.1 _)]

theorem weightedVector_memLp {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) : MemLp (weightedVector σ) 2 (featureLaw g j) := by
  apply (memLp_two_iff_integrable_sq_norm
    (weightedVector_stronglyMeasurable σ).aestronglyMeasurable).mpr
  simpa only [weightedVector_norm_sq hσ] using ACAL20.diagonal_count_integrable hσ

def featureInput {g : Geometry} {i j : ℕ} (hi : i ≤ j) (σ : State g j)
    (z : (ℕ × Config (j-i)) × Config i) : ℂ :=
  weightedVector σ (z.1.1, joinConfig hi z.2 z.1.2)

def feature {g : Geometry} {i j : ℕ} (hi : i ≤ j) (σ : State g j)
    (X : Config i) : Lp ℂ 2 (featureLaw g (j-i)) :=
  THW008.sliceL2 (featureLaw g (j-i)) (featureInput hi σ) X

theorem featureInput_preserving (g : Geometry) {i j : ℕ} (hi : i ≤ j) :
    MeasurePreserving
      (fun z : (ℕ × Config (j-i)) × Config i =>
        (z.1.1, joinConfig hi z.2 z.1.2))
      ((featureLaw g (j-i)).prod (configLaw g i)) (featureLaw g j) := by
  let := THW008.configLaw_sigmaFinite g i
  let := THW008.configLaw_sigmaFinite g (j-i)
  exact ((MeasurePreserving.id (Measure.count : Measure ℕ)).prod
    ((THW008.joinConfig_measurePreserving g hi).comp
      Measure.measurePreserving_swap)).comp
    (measurePreserving_prodAssoc Measure.count (configLaw g (j-i)) (configLaw g i))

theorem featureInput_stronglyMeasurable {g : Geometry} {i j : ℕ}
    (hi : i ≤ j) (σ : State g j) : StronglyMeasurable (featureInput hi σ) :=
  (weightedVector_stronglyMeasurable σ).comp_measurable
    (featureInput_preserving g hi).measurable

theorem featureInput_memLp {g : Geometry} {i j : ℕ} (hi : i ≤ j)
    {σ : State g j} (hσ : spectralStateValid σ) :
    MemLp (featureInput hi σ) 2 ((featureLaw g (j-i)).prod (configLaw g i)) :=
  (weightedVector_memLp hσ).comp_measurePreserving (featureInput_preserving g hi)

theorem feature_stronglyMeasurable {g : Geometry} {i j : ℕ}
    (hi : i ≤ j) (σ : State g j) : StronglyMeasurable (feature hi σ) := by
  let := THW008.configLaw_sigmaFinite g i
  let := THW008.configLaw_sigmaFinite g (j-i)
  exact THW008.sliceL2_stronglyMeasurable (featureLaw g (j-i))
    (featureInput_stronglyMeasurable hi σ)

theorem feature_good {g : Geometry} {i j : ℕ} (hi : i ≤ j)
    {σ : State g j} (hσ : spectralStateValid σ) :
    ∀ᵐ X ∂configLaw g i,
      MemLp (fun z => featureInput hi σ (z,X)) 2 (featureLaw g (j-i)) := by
  let := THW008.configLaw_sigmaFinite g i
  let := THW008.configLaw_sigmaFinite g (j-i)
  exact THW008.sliceL2_memLp_ae _ _ (featureInput_stronglyMeasurable hi σ)
    (featureInput_memLp hi hσ)

/-- The retained kernel is a Gram kernel on the set of square-integrable columns. -/
theorem feature_inner {g : Geometry} {i j : ℕ} (hi : i ≤ j)
    {σ : State g j} (hσ : spectralStateValid σ) {X Y : Config i}
    (hX : MemLp (fun z => featureInput hi σ (z,X)) 2 (featureLaw g (j-i)))
    (hY : MemLp (fun z => featureInput hi σ (z,Y)) 2 (featureLaw g (j-i))) :
    inner ℂ (feature hi σ Y) (feature hi σ X) =
      ∫ Z, stateKernel σ (joinConfig hi X Z) (joinConfig hi Y Z)
        ∂configLaw g (j-i) := by
  let := THW008.configLaw_sigmaFinite g (j-i)
  have hcX := THW008.sliceL2_coe (featureLaw g (j-i)) hX
  have hcY := THW008.sliceL2_coe (featureLaw g (j-i)) hY
  have heq : (fun z => inner ℂ (feature hi σ Y z) (feature hi σ X z)) =ᵐ[
      featureLaw g (j-i)]
      (fun z : ℕ × Config (j-i) => (σ.weight z.1 : ℂ) *
        (σ.vector z.1).1 (joinConfig hi X z.2) *
          star ((σ.vector z.1).1 (joinConfig hi Y z.2))) := by
    filter_upwards [hcX, hcY] with z hx hy
    change feature hi σ X z = _ at hx
    change feature hi σ Y z = _ at hy
    rw [hx, hy]
    rw [RCLike.inner_apply]
    change ((Real.sqrt (σ.weight z.1) : ℂ) *
      (σ.vector z.1).1 (joinConfig hi X z.2)) *
      star ((Real.sqrt (σ.weight z.1) : ℂ) *
      (σ.vector z.1).1 (joinConfig hi Y z.2)) = _
    rw [star_mul, show star (Real.sqrt (σ.weight z.1) : ℂ) =
      (Real.sqrt (σ.weight z.1) : ℂ) from Complex.conj_ofReal _]
    have hs : (Real.sqrt (σ.weight z.1) : ℂ) ^ 2 = (σ.weight z.1 : ℂ) := by
      exact_mod_cast Real.sq_sqrt (hσ.1 z.1)
    calc
      _ = (Real.sqrt (σ.weight z.1) : ℂ) ^ 2 *
          (σ.vector z.1).1 (joinConfig hi X z.2) *
            star ((σ.vector z.1).1 (joinConfig hi Y z.2)) := by
        ring
      _ = _ := by rw [hs]
  have hint := (L2.integrable_inner (feature hi σ Y) (feature hi σ X)).congr heq
  rw [L2.inner_def, integral_congr_ae heq, integral_prod_symm _ hint]
  apply integral_congr_ae
  filter_upwards [hint.prod_left_ae] with Z hZ
  simpa only [stateKernel, count_real_singleton, one_smul] using integral_countable hZ

end SFLean.Full.W.RESID205
