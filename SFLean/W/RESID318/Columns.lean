module

public import SFLean.W.RESID318.Series

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID318

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.RESID05 SFLean.Full.Contrib.RESID318

def columnCoefficient (p : Parameters) (d : ThermalData p.geometry)
    (F : Config p.N → ℝ) (_hpos : 0 < tiltMoment p d F)
    (k : ℕ) (Z : Config p.N) : ℂ :=
  ((Real.exp (F Z) : ℂ) / (Real.sqrt (tiltMoment p d F) : ℂ)) *
    ((Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight k) : ℂ) *
      star (((gibbs p d p.N (fun _ => 0)).vector k).1 Z))

theorem columnCoefficient_measurable
    (p : Parameters) (d : ThermalData p.geometry)
    (F : Config p.N → ℝ) (hF : Measurable F)
    (hpos : 0 < tiltMoment p d F) (k : ℕ) :
    Measurable (columnCoefficient p d F hpos k) :=
  (hF.exp.complex_ofReal.div_const _).mul
    (measurable_const.mul
      (continuous_star.measurable.comp
        (Lp.stronglyMeasurable ((gibbs p d p.N (fun _ => 0)).vector k).1).measurable))

theorem columnCoefficient_ae_summable
    (p : Parameters) (d : ThermalData p.geometry)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d)
    (hs : Summable (fun k => Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight k) *
      ‖(gibbs p d p.N (fun _ => 0)).vector k‖))
    (F : Config p.N → ℝ) (hpos : 0 < tiltMoment p d F) :
    ∀ᵐ Z ∂configLaw p.geometry p.N,
      Summable (fun k => ‖columnCoefficient p d F hpos k Z •
        ((gibbs p d p.N (fun _ => 0)).vector k).1‖) := by
  filter_upwards [RESID05.rootTerm_ae_summable_norm
    (ACAL37.gibbs_zero_valid p d hd).2.1 hs] with Z hZ
  have hscalar : Summable (fun k => ‖(RESID05.rootTerm
      (gibbs p d p.N (fun _ => 0)) k Z).1‖) :=
    hZ.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_fst_le _)
  simpa only [columnCoefficient, mul_smul, RESID05.rootTerm, Prod.smul_fst,
    norm_smul] using
    hscalar.mul_left ‖(Real.exp (F Z) : ℂ) / (Real.sqrt (tiltMoment p d F) : ℂ)‖

theorem normalizedColumn_scalar_series_ae
    (p : Parameters) (d : ThermalData p.geometry)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d)
    (hs : Summable (fun k => Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight k) *
      ‖(gibbs p d p.N (fun _ => 0)).vector k‖))
    (F : Config p.N → ℝ) (hpos : 0 < tiltMoment p d F) :
    ∀ᵐ Z ∂configLaw p.geometry p.N,
      (normalizedColumn p d F hpos Z).1 =
        ∑' k, columnCoefficient p d F hpos k Z •
          ((gibbs p d p.N (fun _ => 0)).vector k).1 := by
  filter_upwards [RESID05.rootTerm_ae_summable_norm
    (ACAL37.gibbs_zero_valid p d hd).2.1 hs] with Z hZ
  have hscalar : Summable (fun k => ‖(RESID05.rootTerm
      (gibbs p d p.N (fun _ => 0)) k Z).1‖) :=
    hZ.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_fst_le _)
  change ((Real.exp (F Z) : ℂ) / (Real.sqrt (tiltMoment p d F) : ℂ)) •
    (RESID05.rootColumn (gibbs p d p.N (fun _ => 0)) Z).1 = _
  rw [RESID05.rootColumn_scalar hZ]
  simpa only [RESID05.rootTerm, Prod.smul_fst, columnCoefficient, mul_smul] using
    (hscalar.of_norm.tsum_const_smul
      ((Real.exp (F Z) : ℂ) / (Real.sqrt (tiltMoment p d F) : ℂ))).symm

theorem NormalizedColumnMeasurabilityStatement_of_residual
    (hm : ScalarSeriesDisagreementMeasurabilityStatement) :
    SFLean.Full.Contrib.RESID05.NormalizedColumnMeasurabilityStatement := by
  intro p d _ hd _ hs F hF _ _ _ _ hpos
  let : SigmaFinite (configLaw p.geometry p.N) :=
    SFLean.Full.W.THW008.configLaw_sigmaFinite _ _
  have hseries := scalarSeries_aestronglyMeasurable_of_disagreement hm
    (fun k => ((gibbs p d p.N (fun _ => 0)).vector k).1)
    (columnCoefficient p d F hpos) (columnCoefficient_measurable p d F hF hpos)
    (columnCoefficient_ae_summable p d hd hs F hpos)
  apply hseries.congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (normalizedColumn_scalar_series_ae p d hd hs F hpos)] with ZX hZX
  exact congrArg (fun u : Scalar p.geometry p.N => u ZX.2) hZX.symm

theorem NormalizedColumnMeasurabilityStatementV3_holds :
    NormalizedColumnMeasurabilityStatementV3 := by
  intro p d _ hd _ hs F hF _ _ _ _ hpos
  exact ⟨normalizedKernel p d F hpos,
    RESID05.normalizedKernel_stronglyMeasurable p d F hF hpos,
    RESID05.normalizedColumn_scalar_ae p d hd hs F hpos⟩

end SFLean.Full.W.RESID318
