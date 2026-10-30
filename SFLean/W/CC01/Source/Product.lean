module

public import SFLean.W.LNX047.FiniteProductResampling
public import Mathlib.Probability.Kernel.MeasurableLIntegral

@[expose] public section

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.CC01.Source

theorem ae_coordinate_slice_ne_zero {I X : Type} [Fintype I] [DecidableEq I]
    [MeasurableSpace X] (μ : I → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (A : Set (I → X)) (hA : MeasurableSet A) (i : I) :
    ∀ᵐ z ∂(Measure.pi μ).restrict A,
      ((μ i).restrict {w | Function.update z i w ∈ A}) univ ≠ 0 := by
  let M := lmarginal μ {i} (A.indicator (fun _ => (1 : ℝ≥0∞)))
  have hM (z : I → X) : M z = (μ i) {w | Function.update z i w ∈ A} := by
    dsimp only [M]
    rw [SFLean.Full.W.LNX047.lmarginal_singleton_restrict μ A hA, setLIntegral_one]
  have hMu (z : I → X) (w : X) : M (Function.update z i w) = M z :=
    lmarginal_update_of_mem μ (Finset.mem_singleton_self i) _ z w
  have hm : Measurable M :=
    (measurable_const.indicator hA).lmarginal (μ := μ) (s := {i})
  let Z : Set (I → X) := {z | M z = 0}
  have hZ : MeasurableSet Z := measurableSet_eq_fun hm measurable_const
  have hz : (∫⁻ z, Z.indicator (1 : (I → X) → ℝ≥0∞) z
      ∂(Measure.pi μ).restrict A) = 0 := by
    have hfZ : Measurable (Z.indicator (1 : (I → X) → ℝ≥0∞)) :=
      measurable_const.indicator hZ
    rw [SFLean.Full.W.LNX047.lintegral_restrict_resampling μ A hA i
      (Z.indicator (1 : (I → X) → ℝ≥0∞)) hfZ]
    apply lintegral_eq_zero_of_ae_eq_zero
    apply ae_of_all
    intro z
    by_cases he : M z = 0
    · have he' : (μ i).restrict {w | Function.update z i w ∈ A} = 0 :=
        Measure.restrict_eq_zero.mpr ((hM z).symm.trans he)
      simp [he', SFLean.Full.NCRI.normalize]
    · have he' (w : X) : Z.indicator (1 : (I → X) → ℝ≥0∞)
          (Function.update z i w) = 0 := by
        exact indicator_of_notMem (by simpa only [Z, mem_setOf_eq, hMu] using he) _
      simp_rw [he']
      exact lintegral_zero
  rw [lintegral_indicator_one hZ] at hz
  have hae : ∀ᵐ z ∂(Measure.pi μ).restrict A, M z ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using hz
  filter_upwards [hae] with z hz
  simpa only [Measure.restrict_apply_univ, ← hM] using hz

theorem lintegral_coordinate_kernel {I X Y : Type} [Fintype I] [DecidableEq I]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : I → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (A : Set (I → X)) (hA : MeasurableSet A) (i : I)
    (key : (I → X) → Y) (hkey : Measurable key)
    (hupdate : ∀ z w, key (Function.update z i w) = key z)
    (κ : Kernel Y X)
    (hκ : ∀ᵐ z ∂(Measure.pi μ).restrict A,
      κ (key z) = SFLean.Full.NCRI.normalize
        ((μ i).restrict {w | Function.update z i w ∈ A}))
    (f : Y × X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (key z, z i) ∂(Measure.pi μ).restrict A) =
      ∫⁻ z, ∫⁻ w, f (key z, w) ∂κ (key z) ∂(Measure.pi μ).restrict A := by
  have hf' : Measurable (fun z => f (key z, z i)) :=
    hf.comp (hkey.prodMk (measurable_pi_apply i))
  rw [SFLean.Full.W.LNX047.lintegral_restrict_resampling μ A hA i
    (fun z => f (key z, z i)) hf']
  apply lintegral_congr_ae
  filter_upwards [hκ] with z hz
  rw [hz]
  apply lintegral_congr
  intro w
  rw [hupdate, Function.update_self]

end SFLean.Full.W.CC01.Source
