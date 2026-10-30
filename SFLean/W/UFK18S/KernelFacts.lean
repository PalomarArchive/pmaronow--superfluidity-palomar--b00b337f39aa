module

public import SFLean.W.HFKA06.KernelIntegrability

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK18S

open Contrib.BHYP

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)

theorem measurable_periodicBridgeExpectation (κ : ι → ℝ)
    (G : Set (Periodic ι L)) (hG : IsOpen G)
    (V : Periodic ι L → ℝ) (hV : Measurable V)
    (M : ℝ) (hbound : ∀ x, |V x| ≤ M) (t : Defs.Paths.Duration) :
    Measurable (fun z : Euclidean ι × Euclidean ι =>
      ∫ noise, pathWeight G V t
        (HFKA.periodicBridgePath ι L κ t z.1 z.2 noise) ∂bridgeNoiseLaw ι) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  have h := (HFKA.measurable_pathWeight G hG V hV M hbound t).comp
    (HFKA06.measurable_periodicBridgePath_joint ι L κ t)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_periodicMass (κ : ι → ℝ)
    (G : Set (Periodic ι L)) (hG : IsOpen G)
    (V : Periodic ι L → ℝ) (hV : Measurable V)
    (M : ℝ) (hbound : ∀ x, |V x| ≤ M) (t : Defs.Paths.Duration) :
    Measurable (fun z : Periodic ι L × Periodic ι L =>
      periodicMass ι L κ G V t z.1 z.2) := by
  have hg : Measurable (fun z : Euclidean ι × Euclidean ι =>
      gaussianDensity ι κ t z.1 z.2) := by
    apply Continuous.measurable
    unfold gaussianDensity
    fun_prop
  have hrep := HFKA06.measurable_periodicRepresentative ι L
  unfold periodicMass
  apply Measurable.tsum
  intro k
  have hlift : Measurable (fun z : Periodic ι L × Periodic ι L =>
      (WithLp.toLp 2 (periodicRepresentative ι L z.1),
        WithLp.toLp 2 (fun i => periodicRepresentative ι L z.2 i + L.val*(k i : ℝ)))) := by
    apply Measurable.prodMk
    · exact (WithLp.measurable_toLp 2 (ι → ℝ)).comp (hrep.comp measurable_fst)
    · apply (WithLp.measurable_toLp 2 (ι → ℝ)).comp
      exact Measurable.of_eval fun i =>
        (((measurable_pi_apply i).comp hrep).comp measurable_snd).add_const _
  exact ((hg.mul (measurable_periodicBridgeExpectation ι L κ G hG V hV M hbound t)).comp
    hlift).ennreal_ofReal

theorem periodicKernel_eq (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G)
    (V : Periodic ι L → ℝ) (hV : Measurable V)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, |V x| ≤ M)
    (t : Defs.Paths.Duration) (x y : Periodic ι L) :
    periodicKernel ι L κ G V t x y =
      ((periodicMass ι L κ G V t x y).toReal : ℝ) := by
  unfold periodicKernel
  rw [ite_eq_right (HFKA.PeriodicMassFinitenessStatement_holds
    ι L κ hκ G hG V hV M hM hbound t x y)]

theorem measurable_periodicKernel (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G)
    (V : Periodic ι L → ℝ) (hV : Measurable V)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, |V x| ≤ M)
    (t : Defs.Paths.Duration) :
    Measurable (fun z : Periodic ι L × Periodic ι L =>
      periodicKernel ι L κ G V t z.1 z.2) := by
  simp_rw [periodicKernel_eq ι L κ hκ G hG V hV M hM hbound t]
  exact Complex.measurable_ofReal.comp
    (measurable_periodicMass ι L κ G hG V hV M hbound t).ennreal_toReal

theorem periodicKernel_uniform_bound (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G)
    (V : Periodic ι L → ℝ) (hV : Measurable V)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, |V x| ≤ M)
    (t : Defs.Paths.Duration) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖periodicKernel ι L κ G V t x y‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := HFKA06.freeLattice_cell_bound ι L κ hκ t
  refine ⟨Real.exp (M*t.val) * C, mul_nonneg (Real.exp_nonneg _) hC, ?_⟩
  intro x y
  rw [periodicKernel_eq ι L κ hκ G hG V hV M hM hbound t,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  have hm := HFKA.periodicMass_le_free ι L κ hκ G hG V hV M hbound t x y
  have hle := hm.trans (mul_le_mul_right (hb x y) (ENNReal.ofReal (Real.exp (M*t.val))))
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)] at hle
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _) hC))

end SFLean.Full.W.UFK18S
