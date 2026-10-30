module

public import SFLean.W.RESID212.Ensemble
public import SFLean.Full.Contrib.ACAL42.TraceStatements

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID212
open SFLean.Full.Thermal.Energy

theorem KernelEnsemblePositionStatement_holds :
    SFLean.Full.Contrib.ACAL42.KernelEnsemblePositionStatement := by
  intro g r j σ ρ hσ hw hm hK
  have := THX002.configLaw_sigmaFinite g j
  have hsp : spectralStateValid σ :=
    ⟨hσ.1, hσ.2.1, fun n hn => (hσ.2.2.1 n hn).2, hσ.2.2.2⟩
  have hmσ : Summable (fun n => σ.weight n * ‖(σ.vector n).1‖ ^ 2) := by
    simpa only [THW025.weight_mul_norm_sq hsp] using hσ.2.1.summable
  have hψ := AFD3301.stateField_measurable σ 1
    (measurable_const : Measurable (fun _ => (1 : ℝ)))
  have hφ := AFD3301.stateField_measurable ρ 1
    (measurable_const : Measurable (fun _ => (1 : ℝ)))
  have hψ₂ := ensemble_field_memLp hσ.1 hmσ
  have hφ₂ := ensemble_field_memLp hw hm
  have he : AFD3301.fieldKernel (ν := Measure.count)
      (AFD3301.stateField σ 1 (fun _ => 1))
        =ᵐ[(configLaw g j).prod (configLaw g j)]
      AFD3301.fieldKernel (ν := Measure.count)
        (AFD3301.stateField ρ 1 (fun _ => 1)) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (AFD3301.fieldKernel_measurable hψ) (AFD3301.fieldKernel_measurable hφ))).mpr
    filter_upwards [ensemble_field_kernel hσ.1 hmσ, ensemble_field_kernel hw hm, hK]
      with X hXψ hXφ hXK
    filter_upwards [hXψ, hXφ, hXK] with Y hYψ hYφ hYK
    exact hYψ.trans (hYK.trans hYφ.symm)
  apply Measure.ext
  intro s hs
  rw [ensemble_position_mass hσ.1 hmσ s hs, ensemble_position_mass hw hm s hs]
  congr 1
  apply AFD3301.field_weighted_integral_eq (C := 1) hψ hφ hψ₂ hφ₂ he
    (measurable_const.indicator hs)
  intro X
  by_cases hX : X ∈ s <;> simp [hX]

end SFLean.Full.W.RESID212
