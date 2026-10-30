module

public import SFLean.Full.NCRI.LocalNodes
public import Mathlib.MeasureTheory.Integral.Marginal

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.LNX047

theorem lmarginal_singleton_restrict {I X : Type} [DecidableEq I] [MeasurableSpace X]
    (μ : I → Measure X) (A : Set (I → X)) (hA : MeasurableSet A)
    (f : (I → X) → ℝ≥0∞) (i : I) (z : I → X) :
    lmarginal μ {i} (A.indicator f) z =
      ∫⁻ w in {w | Function.update z i w ∈ A}, f (Function.update z i w) ∂μ i := by
  rw [lmarginal_singleton]
  exact lintegral_indicator (hA.preimage (measurable_update z (a := i))) _

theorem lintegral_restrict_resampling {I X : Type} [Fintype I] [DecidableEq I]
    [MeasurableSpace X] (μ : I → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (A : Set (I → X)) (hA : MeasurableSet A) (i : I)
    (f : (I → X) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂(Measure.pi μ).restrict A) =
      ∫⁻ z, ∫⁻ w, f (Function.update z i w)
        ∂SFLean.Full.NCRI.normalize ((μ i).restrict {w | Function.update z i w ∈ A})
        ∂(Measure.pi μ).restrict A := by
  let F := lmarginal μ {i} (A.indicator f)
  let M := lmarginal μ {i} (A.indicator (fun _ => 1))
  let G := fun z => (M z)⁻¹ * F z
  have hF (z : I → X) : F z =
      ∫⁻ w in {w | Function.update z i w ∈ A}, f (Function.update z i w) ∂μ i :=
    lmarginal_singleton_restrict μ A hA f i z
  have hM (z : I → X) : M z = (μ i) {w | Function.update z i w ∈ A} := by
    dsimp only [M]
    rw [lmarginal_singleton_restrict μ A hA, setLIntegral_one]
  have hfinite (z : I → X) : M z ≠ ⊤ := by
    rw [hM]
    exact measure_ne_top _ _
  have hzero (z : I → X) (hz : M z = 0) : F z = 0 := by
    rw [hF, Measure.restrict_eq_zero.mpr (by rwa [← hM]), lintegral_zero_measure]
  have hcancel (z : I → X) : M z * G z = F z := by
    by_cases hz : M z = 0
    · simp [G, hz, hzero z hz]
    · dsimp only [G]
      rw [← mul_assoc, ENNReal.mul_inv_cancel hz (hfinite z), one_mul]
  have hG : Measurable G :=
    ((measurable_const.indicator hA).lmarginal (μ := μ) (s := {i})).inv.mul
      ((hf.indicator hA).lmarginal (μ := μ) (s := {i}))
  have hupdate (z : I → X) (w : X) : G (Function.update z i w) = G z := by
    dsimp only [G, M, F]
    rw [lmarginal_update_of_mem μ (Finset.mem_singleton_self i),
      lmarginal_update_of_mem μ (Finset.mem_singleton_self i)]
  have hslice (z : I → X) : lmarginal μ {i} (A.indicator G) z = F z := by
    rw [lmarginal_singleton_restrict μ A hA]
    calc
      _ = ∫⁻ _ in {w | Function.update z i w ∈ A}, G z ∂μ i :=
        lintegral_congr (hupdate z)
      _ = M z * G z := by rw [setLIntegral_const, hM]; exact mul_comm _ _
      _ = F z := hcancel z
  have hraw : (∫⁻ z, f z ∂(Measure.pi μ).restrict A) =
      ∫⁻ z, G z ∂(Measure.pi μ).restrict A := by
    simpa only [lintegral_indicator hA] using
      lintegral_eq_of_lmarginal_eq (μ := μ) {i} (hf.indicator hA) (hG.indicator hA)
        (funext fun z => (hslice z).symm)
  have hinner (z : I → X) :
      (∫⁻ w, f (Function.update z i w)
        ∂SFLean.Full.NCRI.normalize ((μ i).restrict {w | Function.update z i w ∈ A})) =
        G z := by
    rw [SFLean.Full.NCRI.normalize, lintegral_smul_measure, smul_eq_mul,
      Measure.restrict_apply_univ, ← hM, ← hF]
  exact hraw.trans (lintegral_congr fun z => (hinner z).symm)

theorem FiniteProductResamplingStatement_holds :
    SFLean.Full.NCRI.Local.FiniteProductResamplingStatement := by
  intro I X _ _ _ μ _ A hA
  dsimp only
  intro _ _ i f hf
  unfold SFLean.Full.NCRI.normalize
  rw [lintegral_smul_measure, lintegral_smul_measure]
  congr 1
  exact lintegral_restrict_resampling μ A hA i f hf

end SFLean.Full.W.LNX047
