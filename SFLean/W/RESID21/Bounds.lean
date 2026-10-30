module

public import SFLean.W.RESID21.Kernel
public import SFLean.W.AMM33.Heat
public import SFLean.W.PATH024.Geometry

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID21

open SFLean.Full.Contrib.AMM SFLean.Full.Contrib.AMM24
open SFLean.Full.Thermal.Sandwich SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths
open OAI.HardSphere.GaussianPacking

def bridgeBound (L : Length) (u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (packingConstant *
    (L.val⁻¹ ^ 3 + (Real.sqrt (4 * (duration u).val)⁻¹) ^ 3))

theorem freeBridge_uniform_bound (L : Length) (u : ℝ) (x y : R3) :
    freeBridge (.torus L) 1 u (fun _ => x) (fun _ => y) univ ≤ bridgeBound L u := by
  have hb : 0 < (4 * (duration u).val)⁻¹ := by
    have := (duration u).property
    positivity
  have hp := SFLean.Full.W.LTX030.separated_density_tsum
    (SFLean.Full.W.LTX030.latticePoint L (fun c => y c)) (fun c => x c)
    hb L.property (SFLean.Full.W.LTX030.lattice_separated L (fun c => y c))
  have he (k : Fin 3 → ℤ) :
      heatDensity (duration u) (y + L.val • integerVector k - x) =
        OAI.HardSphere.GaussianPacking.density ((4 * (duration u).val)⁻¹)
          ((fun c => x c) - SFLean.Full.W.LTX030.latticePoint L (fun c => y c) k) := by
    rw [SFLean.Full.W.AMM33.heatDensity_eq_density]
    unfold OAI.HardSphere.GaussianPacking.density kernel square
    congr 2
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    simp only [integerVector, SFLean.Full.W.LTX030.latticePoint,
      Pi.sub_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [freeBridge, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [SFLean.Full.W.F2SAN009.euclideanBridge_mass, endpointWeight,
    Fin.prod_univ_one, liftedEndpoint]
  rw [← (Equiv.funUnique (Fin 1) (Fin 3 → ℤ)).symm.tsum_eq]
  simp_rw [he]
  exact hp

def mixedBound (a : Application) (u : ℝ)
    (σ : Assignment a.q.N (a.nstar + 1)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (u * a.q.N)) *
    ENNReal.ofReal (Real.exp (-u * sectorGap a.pathJob.geometry σ)) *
      ∏ i, bridgeBound (SFLean.Full.Contrib.SUPT.length a.q)
        (kineticCoefficient 3 σ i * u)

theorem mixedBound_ne_top (a : Application) (u : ℝ)
    (σ : Assignment a.q.N (a.nstar + 1)) : mixedBound a u σ ≠ ⊤ := by
  unfold mixedBound
  apply ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

theorem mixedFieldKernel_uniform_bound (a : Application) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (hu : 0 ≤ u) (σ : Assignment a.q.N (a.nstar + 1))
    (X Y : Start a.q.N) : mixedFieldKernel a W u σ X Y ≤ mixedBound a u σ := by
  let μ (i : Fin a.q.N) := freeBridge (SFLean.Full.Contrib.SUPT.native a.q).geometry 1
    (kineticCoefficient 3 σ i * u) (fun _ => X i) (fun _ => Y i)
  let (i : Fin a.q.N) : IsFiniteMeasure (μ i) :=
    ⟨lt_top_iff_ne_top.mpr (SFLean.Full.W.F2SAN009.freeBridge_mass_ne_top _ _ _ _ _)⟩
  apply (SFLean.Full.W.AMM24.mixedFieldKernel_le a W hW u hu σ X Y).trans
  unfold SFLean.Full.Fix2.SAND.PathJob.sectorENN mixedBound
  rw [mul_assoc]
  apply mul_le_mul_right
  apply mul_le_mul_right
  apply (measure_mono (subset_univ _) : Measure.pi μ _ ≤ Measure.pi μ univ).trans
  rw [Measure.pi_univ]
  apply Finset.prod_le_prod
  intro i _
  exact freeBridge_uniform_bound _ _ _ _

def symmetricBound (a : Application) (u : ℝ)
    (σ : Assignment a.q.N (a.nstar + 1)) : ℝ≥0∞ :=
  (a.q.N.factorial : ℝ≥0∞)⁻¹ * ∑ _π : Equiv.Perm (Fin a.q.N), mixedBound a u σ

theorem symmetricBound_ne_top (a : Application) (u : ℝ)
    (σ : Assignment a.q.N (a.nstar + 1)) : symmetricBound a u σ ≠ ⊤ := by
  apply ENNReal.mul_ne_top
  · apply ENNReal.inv_ne_top.mpr
    exact_mod_cast Nat.factorial_ne_zero a.q.N
  · exact ENNReal.sum_ne_top.mpr fun _ _ => mixedBound_ne_top a u σ

theorem symmetricMixedKernel_uniform_bound (a : Application) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (hu : 0 ≤ u) (σ τ : Assignment a.q.N (a.nstar + 1))
    (X Y : Start a.q.N) : symmetricMixedKernel a W u σ τ X Y ≤ symmetricBound a u σ := by
  apply mul_le_mul_right
  apply Finset.sum_le_sum
  intro π _
  split_ifs
  · exact mixedFieldKernel_uniform_bound a W hW u hu σ X _
  · exact bot_le

theorem sectorLaw_finite (a : Application)
    (σ : Assignment a.q.N (a.nstar + 1)) : IsFiniteMeasure (sectorLaw a σ) := by
  constructor
  apply lt_of_le_of_lt (Measure.restrict_apply_le _ _)
  exact SFLean.Full.W.PATH024.startLaw_finite _ _

theorem mixed_row_memLp (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (hu : 0 ≤ u) (σ τ : Assignment a.q.N (a.nstar + 1))
    (X : Start a.q.N) (e : Start a.q.N → Start a.q.N) (he : Measurable e) :
    MemLp (fun Y => ((mixedFieldKernel a W u σ X (e Y)).toReal : ℂ))
      2 (sectorLaw a τ) := by
  let := sectorLaw_finite a τ
  have hm : Measurable (fun Y => mixedFieldKernel a W u σ X (e Y)) := by
    simpa only [Function.comp_def] using
      (SFLean.Full.W.AMM29.measurable_mixedFieldKernel a ha W hW u σ).comp
        (measurable_const.prodMk he)
  apply MemLp.of_bound (Complex.measurable_ofReal.comp hm.ennreal_toReal).aestronglyMeasurable
    (mixedBound a u σ).toReal
  apply Filter.Eventually.of_forall
  intro Y
  dsimp only [Function.comp_def]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono (mixedBound_ne_top a u σ)
    (mixedFieldKernel_uniform_bound a W hW u hu σ X (e Y))

theorem symmetric_row_memLp (a : Application) (ha : a.Valid) (W : R3 → ℝ)
    (hW : boundedField (SFLean.Full.Contrib.SUPT.native a.q).geometry W)
    (u : ℝ) (hu : 0 ≤ u) (σ τ : Assignment a.q.N (a.nstar + 1))
    (X : Start a.q.N) :
    MemLp (fun Y => ((symmetricMixedKernel a W u σ τ X Y).toReal : ℂ))
      2 (sectorLaw a τ) := by
  let := sectorLaw_finite a τ
  apply MemLp.of_bound (measurable_symmetric_row a ha W hW u σ τ X).aestronglyMeasurable
    (symmetricBound a u σ).toReal
  apply Filter.Eventually.of_forall
  intro Y
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono (symmetricBound_ne_top a u σ)
    (symmetricMixedKernel_uniform_bound a W hW u hu σ τ X Y)

end SFLean.Full.W.RESID21
