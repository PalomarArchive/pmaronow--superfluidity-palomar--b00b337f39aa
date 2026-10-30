module

public import SFLean.W.RESID13.MarginalRows
public import SFLean.W.RESID13.Projection
public import SFLean.Full.Contrib.AFD28.KernelPosition

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID13
open SFLean.Full.Thermal.Energy
open THW008

theorem KernelPositionMarginalStatement_holds :
    SFLean.Full.Contrib.AFD28.KernelPositionMarginalStatement := by
  intro g J n k e he σ ρ B c w hσ hρ hB hb hc hw hkernel
  let := configLaw_sigmaFinite g n
  let := configLaw_sigmaFinite g k
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let F := spectralFeature ρ w
  let G := marginalFeature e σ c B
  have hFm : StronglyMeasurable F := spectralFeature_measurable ρ w
  have hGm : StronglyMeasurable G := marginalFeature_measurable e σ c hB
  have hFlp : MemLp F 2 (Measure.count.prod (configLaw g n)) :=
    spectralFeature_memLp hρ hw.le
  have hGlp : MemLp G 2 ((Measure.count.prod (configLaw g k)).prod (configLaw g n)) :=
    marginalFeature_memLp e he hσ hc.le hB hb
  have hF := sliceL2_memLp_ae Measure.count (configLaw g n) hFm hFlp
  have hG := sliceL2_memLp_ae (Measure.count.prod (configLaw g k)) (configLaw g n) hGm hGlp
  have hpairs : ∀ᵐ X ∂configLaw g n, ∀ᵐ Y ∂configLaw g n,
      inner ℂ (sliceL2 Measure.count F Y) (sliceL2 Measure.count F X) =
      inner ℂ (sliceL2 (Measure.count.prod (configLaw g k)) G Y)
        (sliceL2 (Measure.count.prod (configLaw g k)) G X) := by
    filter_upwards [hF, hG, hkernel] with X hFX hGX hkX
    filter_upwards [hF, hG, hkX] with Y hFY hGY hkXY
    rw [spectralRow_inner hρ.1 hw.le hFX hFY,
      marginalRow_inner e hσ.1 hc.le B hGX hGY, hkXY.2]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw.ne')
  have hn := gram_diagonal (configLaw g n)
    (sliceL2 Measure.count F) (sliceL2 (Measure.count.prod (configLaw g k)) G)
    (sliceL2_stronglyMeasurable Measure.count hFm)
    (sliceL2_stronglyMeasurable (Measure.count.prod (configLaw g k)) hGm) hpairs
  have hdens : (fun X => ENNReal.ofReal w *
      ∑' m, ENNReal.ofReal (ρ.weight m * ‖(ρ.vector m).1 X‖ ^ 2)) =ᵐ[configLaw g n]
      (fun X => ∫⁻ Z, ENNReal.ofReal (c * B (e (X,Z)) ^ 2) *
        ∑' m, ENNReal.ofReal (σ.weight m * ‖(σ.vector m).1 (e (X,Z))‖ ^ 2)
        ∂configLaw g k) := by
    filter_upwards [hF, hG, hn] with X hFX hGX hnX
    rw [← spectralRow_density hρ.1 hw.le hFX, ← marginalRow_density e hσ.1 hc.le hB hGX]
    exact congrArg ENNReal.ofReal hnX
  have hD : Measurable (fun X =>
      ∑' m, ENNReal.ofReal (σ.weight m * ‖(σ.vector m).1 X‖ ^ 2)) :=
    Measurable.tsum (fun m => (measurable_const.mul
      ((Lp.stronglyMeasurable (σ.vector m).1).measurable.norm.pow_const 2)).ennreal_ofReal)
  have hR : Measurable (fun X =>
      ∑' m, ENNReal.ofReal (ρ.weight m * ‖(ρ.vector m).1 X‖ ^ 2)) :=
    Measurable.tsum (fun m => (measurable_const.mul
      ((Lp.stronglyMeasurable (ρ.vector m).1).measurable.norm.pow_const 2)).ennreal_ofReal)
  have hW : Measurable (fun X => ENNReal.ofReal (c * B X ^ 2)) := by fun_prop
  change ENNReal.ofReal w • (configLaw g n).withDensity _ =
    Measure.map (fun X => (e.symm X).1)
      (((configLaw g J).withDensity _).withDensity _)
  rw [← withDensity_mul _ hD hW, projection_withDensity (configLaw g n)
    (configLaw g k) (configLaw g J) e he _ (hD.mul hW), ← withDensity_smul _ hR]
  apply withDensity_congr_ae
  filter_upwards [hdens] with X hX
  exact hX.trans (by
    apply lintegral_congr
    intro Z
    exact mul_comm _ _)

end SFLean.Full.W.RESID13
