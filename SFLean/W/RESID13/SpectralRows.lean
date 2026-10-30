module

public import SFLean.W.RESID13.GramDiagonal
public import SFLean.W.THX006.Ensemble
public import SFLean.Full.Contrib.CC01.HalfTrace.Parseval

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID13
open SFLean.Full.Thermal.Energy
open THW008

def spectralFeature {g : Geometry} {j : ℕ} (σ : State g j) (a : ℝ)
    (z : ℕ × Config j) : ℂ :=
  (Real.sqrt (a * σ.weight z.1) : ℂ) * (σ.vector z.1).1 z.2

theorem spectralFeature_measurable {g : Geometry} {j : ℕ} (σ : State g j) (a : ℝ) :
    StronglyMeasurable (spectralFeature σ a) := by
  exact THX006.stronglyMeasurable_countable_family (fun m =>
    (Lp.stronglyMeasurable (σ.vector m).1).const_mul
      (Real.sqrt (a * σ.weight m) : ℂ))

theorem spectralFeature_norm_sq {g : Geometry} {j : ℕ} {σ : State g j}
    (hw : ∀ m, 0 ≤ σ.weight m) {a : ℝ} (ha : 0 ≤ a) (z : ℕ × Config j) :
    ‖spectralFeature σ a z‖ ^ 2 = a * σ.weight z.1 * ‖(σ.vector z.1).1 z.2‖ ^ 2 := by
  rw [spectralFeature, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (mul_nonneg ha (hw _))]

theorem spectralFeature_pair {g : Geometry} {j : ℕ} {σ : State g j}
    (hw : ∀ m, 0 ≤ σ.weight m) {a : ℝ} (ha : 0 ≤ a) (m : ℕ) (X Y : Config j) :
    inner ℂ (spectralFeature σ a (m,Y)) (spectralFeature σ a (m,X)) =
      (a : ℂ) * (σ.weight m : ℂ) * (σ.vector m).1 X * star ((σ.vector m).1 Y) := by
  change spectralFeature σ a (m,X) * star (spectralFeature σ a (m,Y)) = _
  simp only [spectralFeature, star_mul]
  rw [show star (Real.sqrt (a * σ.weight m) : ℂ) =
    (Real.sqrt (a * σ.weight m) : ℂ) from Complex.conj_ofReal _]
  calc
    _ = (Real.sqrt (a * σ.weight m) : ℂ) ^ 2 *
        (σ.vector m).1 X * star ((σ.vector m).1 Y) := by ring
    _ = _ := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_nonneg ha (hw _)), Complex.ofReal_mul]

theorem spectralFeature_memLp {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) {a : ℝ} (ha : 0 ≤ a) :
    MemLp (spectralFeature σ a) 2 (Measure.count.prod (configLaw g j)) := by
  let := configLaw_sigmaFinite g j
  apply (memLp_two_iff_integrable_sq_norm
    (spectralFeature_measurable σ a).aestronglyMeasurable).mpr
  simp_rw [spectralFeature_norm_sq hσ.1 ha]
  apply THX006.integrable_count_prod
    (v := fun m X => a * σ.weight m * ‖(σ.vector m).1 X‖ ^ 2)
  · intro m
    exact (((Lp.stronglyMeasurable (σ.vector m).1).norm).pow 2).const_mul _
  · intro m
    exact ((Lp.memLp (σ.vector m).1).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul _
  · have hi (m : ℕ) :
        (∫ X, ‖a * σ.weight m * ‖(σ.vector m).1 X‖ ^ 2‖ ∂configLaw g j) =
          a * σ.weight m := by
      simp_rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg ha (hσ.1 _)) (sq_nonneg _))]
      rw [integral_const_mul, THW025.scalar_norm_sq_integral, mul_assoc,
        THW025.weight_mul_norm_sq hσ]
    simpa only [hi] using hσ.2.1.summable.mul_left a

theorem row_inner {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (ν : Measure A) [SigmaFinite ν] (F : A × X → ℂ) {x y : X}
    (hx : MemLp (fun z => F (z,x)) 2 ν) (hy : MemLp (fun z => F (z,y)) 2 ν) :
    inner ℂ (sliceL2 ν F y) (sliceL2 ν F x) =
      ∫ z, inner ℂ (F (z,y)) (F (z,x)) ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [sliceL2_coe ν hx, sliceL2_coe ν hy] with z hxz hyz
  rw [hxz, hyz]

theorem row_pair_integrable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (ν : Measure A) [SigmaFinite ν] (F : A × X → ℂ) {x y : X}
    (hx : MemLp (fun z => F (z,x)) 2 ν) (hy : MemLp (fun z => F (z,y)) 2 ν) :
    Integrable (fun z => inner ℂ (F (z,y)) (F (z,x))) ν := by
  apply (L2.integrable_inner (sliceL2 ν F y) (sliceL2 ν F x)).congr
  filter_upwards [sliceL2_coe ν hx, sliceL2_coe ν hy] with z hxz hyz
  rw [hxz, hyz]

theorem spectralRow_inner {g : Geometry} {j : ℕ} {σ : State g j}
    (hw : ∀ m, 0 ≤ σ.weight m) {a : ℝ} (ha : 0 ≤ a) {X Y : Config j}
    (hX : MemLp (fun m => spectralFeature σ a (m,X)) 2 Measure.count)
    (hY : MemLp (fun m => spectralFeature σ a (m,Y)) 2 Measure.count) :
    inner ℂ (sliceL2 Measure.count (spectralFeature σ a) Y)
      (sliceL2 Measure.count (spectralFeature σ a) X) = (a : ℂ) * stateKernel σ X Y := by
  rw [row_inner Measure.count _ hX hY,
    integral_countable (row_pair_integrable Measure.count _ hX hY)]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  simp_rw [spectralFeature_pair hw ha]
  rw [stateKernel, ← tsum_mul_left]
  apply tsum_congr
  intro m
  ring

theorem spectralRow_density {g : Geometry} {j : ℕ} {σ : State g j}
    (hw : ∀ m, 0 ≤ σ.weight m) {a : ℝ} (ha : 0 ≤ a) {X : Config j}
    (hX : MemLp (fun m => spectralFeature σ a (m,X)) 2 Measure.count) :
    ENNReal.ofReal (‖sliceL2 Measure.count (spectralFeature σ a) X‖ ^ 2) =
      ENNReal.ofReal a * ∑' m, ENNReal.ofReal (σ.weight m * ‖(σ.vector m).1 X‖ ^ 2) := by
  have he : sliceL2 Measure.count (spectralFeature σ a) X =
      hX.toLp (fun m => spectralFeature σ a (m,X)) := by
    simp only [sliceL2, dite_eq_left hX]
  rw [he, ← Contrib.CC01.HalfTrace.integral_sq_norm _ hX, lintegral_count]
  simp_rw [spectralFeature_norm_sq hw ha, mul_assoc, ENNReal.ofReal_mul ha]
  exact ENNReal.tsum_mul_left

end SFLean.Full.W.RESID13
