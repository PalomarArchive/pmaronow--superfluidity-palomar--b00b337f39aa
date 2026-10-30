module

public import SFLean.W.CFD23.Kernel
public import SFLean.W.CCAL67.Integrability
public import SFLean.Full.Contrib.CFD23.Residuals

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID302
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib
open SFLean.Full.Contrib.CFD23

theorem labelled_measurable (q : SUPC.Job) (hp : parametersValid (CFD.energy q))
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (hW : boundedField W) (t : ℝ) :
    Measurable (Function.uncurry ((containerFieldKernel q).labelled r j W t)) := by
  by_cases ht : 0 < t
  · obtain ⟨M, hM0, hM⟩ := hW.2
    have hm := CCAL67.measurable_euclideanKernel_real (Direction j) (fun _ => 1)
      (CFD23.coordinateDomain q r j) (CFD23.coordinateDomain_open q hp r j)
      (CFD23.coordinateField j W) (CFD23.coordinateField_measurable j W hW)
      ((j : ℝ) * M) (CFD23.coordinateField_bound j W M hM) ⟨t, ht⟩
    have hc : Measurable (fun Z : Config j × Config j =>
        (DEDUP01.configAmbient j Z.1, DEDUP01.configAmbient j Z.2)) := by
      fun_prop
    simpa only [Function.uncurry_def, Function.comp_def,
      CFD23.containerFieldKernel_eq q r j W t ht]
      using hm.comp hc
  · simp only [Function.uncurry_def, containerFieldKernel, ht, ↓reduceDIte]
    exact measurable_const

theorem labelled_bound (q : SUPC.Job) (hp : parametersValid (CFD.energy q))
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (hW : boundedField W) (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y, ‖((containerFieldKernel q).labelled r j W t X Y : ℂ)‖ ≤ C := by
  obtain ⟨M, hM0, hM⟩ := hW.2
  refine ⟨(∏ _p : Direction j, Real.rpow (4 * Real.pi * 1 * t) (-1 / 2 : ℝ)) *
    Real.exp (((j : ℝ) * M) * t), mul_nonneg
      (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _)
      (Real.exp_nonneg _), fun X Y => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (CFD23.containerFieldKernel_nonneg q r j W t X Y)]
  rw [CFD23.containerFieldKernel_eq q r j W t ht]
  exact CCAL67.euclideanKernel_real_le (Direction j) (fun _ => 1) (fun _ => zero_lt_one)
    (CFD23.coordinateDomain q r j) (CFD23.coordinateDomain_open q hp r j)
    (CFD23.coordinateField j W) (CFD23.coordinateField_measurable j W hW)
    ((j : ℝ) * M) (CFD23.coordinateField_bound j W M hM) ⟨t, ht⟩ _ _

theorem labelled_zero_right (q : SUPC.Job) (r : ℝ) (j : ℕ)
    (W : Point → ℝ) (t : ℝ) (X Y : Config j)
    (hy : Y ∉ allowed (CFD.energy q).geometry r j univ) :
    (containerFieldKernel q).labelled r j W t X Y = 0 := by
  by_cases ht : 0 < t
  · rw [CFD23.containerFieldKernel_eq q r j W t ht,
      CCAL67.euclideanKernel_zero_right]
    · rfl
    · simpa only [CFD23.coordinateDomain, mem_preimage,
        ContinuousLinearEquiv.symm_apply_apply] using hy
  · simp only [containerFieldKernel, ht, ↓reduceDIte]

theorem supported_memLp {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A : Set X) (hA : MeasurableSet A) (hfin : μ A ≠ ⊤)
    (f : X → ℂ) (hf : AEStronglyMeasurable f μ)
    (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C) (hz : ∀ x, x ∉ A → f x = 0) :
    MemLp f 2 μ := by
  let : IsFiniteMeasure (μ.restrict A) := ⟨by simpa using hfin.lt_top⟩
  have hr : MemLp f 2 (μ.restrict A) :=
    MemLp.of_bound hf.restrict C (Eventually.of_forall hb)
  have hi := (memLp_indicator_iff_restrict hA).mpr hr
  apply (memLp_congr_ae ?_).mp hi
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ A
  · exact indicator_of_mem hx f
  · rw [indicator_of_notMem hx, hz x hx]

theorem labelled_memLp (q : SUPC.Job) (hp : parametersValid (CFD.energy q))
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (hW : boundedField W)
    (t : ℝ) (ht : 0 < t) (X : Config j) :
    MemLp (fun Y => ((containerFieldKernel q).labelled r j W t X Y : ℂ))
      2 (configLaw (CFD.energy q).geometry j) := by
  obtain ⟨C, _, hC⟩ := labelled_bound q hp r j W hW t ht
  apply supported_memLp _ (allowed (CFD.energy q).geometry r j univ)
    (THW018.allowed_isOpen _ hp.1 r j).measurableSet
    (CCAL67.allowed_measure_ne_top _ hp.1 r j) _
    ((Complex.measurable_ofReal.comp ((labelled_measurable q hp r j W hW t).comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable) C (hC X)
  intro Y hY
  change ((containerFieldKernel q).labelled r j W t X Y : ℂ) = 0
  rw [labelled_zero_right q r j W t X Y hY, Complex.ofReal_zero]

theorem projected_memLp (q : SUPC.Job) (hp : parametersValid (CFD.energy q))
    (n : ℕ) (b : Bool) (W : Point → ℝ) (hW : boundedField W) (X : Config (n+1)) :
    MemLp (projectedHalfKernel (CFD.energy q) (containerFieldKernel q) n W b X)
      2 (configLaw (CFD.energy q).geometry (n+1)) := by
  have ht : 0 < (CFD.energy q).T⁻¹ / 2 := div_pos (inv_pos.mpr hp.2.2.2.1) (by norm_num)
  have hL := labelled_memLp q hp (radius (CFD.energy q)) (n+1) W hW _ ht X
  cases b
  · have hsum := memLp_finsetSum' Finset.univ (fun (π : Equiv.Perm (Fin n)) _ =>
      hL.comp_measurePreserving (THW018.reindex_measurePreserving _ _ (ARM.fixZero n π)))
    convert hsum.const_mul (((Nat.factorial n : ℝ)⁻¹ : ℝ) : ℂ) using 1
    funext Y
    simp [projectedHalfKernel, Finset.sum_apply]
  · have hsum := memLp_finsetSum' Finset.univ (fun (π : Equiv.Perm (Fin (n+1))) _ =>
      hL.comp_measurePreserving (THW018.reindex_measurePreserving _ _ π))
    convert hsum.const_mul (((Nat.factorial (n+1) : ℝ)⁻¹ : ℝ) : ℂ) using 1
    funext Y
    simp [projectedHalfKernel, Finset.sum_apply]

end SFLean.Full.W.RESID302
