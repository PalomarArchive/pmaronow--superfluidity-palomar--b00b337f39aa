module

public import SFLean.Full.Contrib.CCAL55.HeatDensity
public import SFLean.W.THW023.StateLaw
public import SFLean.W.F2OP001.Parseval

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CCAL55
open SFLean.Full.Contrib SFLean.Full.Contrib.CCAL SFLean.Full.Contrib.CCAL55
open SFLean.Full.Challenge.V2.Stiffness
open SFLean.Full.Thermal.Energy

theorem configuration_preserving (h : ConfigurationLawStatement) (q : SUPC.Job) :
    MeasurePreserving (configurationEquiv q.N)
      (configLaw (energyParameters q).geometry q.N) (Paths.configurationLebesgue q.N) :=
  h (SUPC.region q) q.N

theorem heatDensity_measurable (q : SUPC.Job)
    (d : ThermalData (energyParameters q).geometry) : Measurable (nativeHeatDensity q d) := by
  apply Measurable.tsum
  intro k
  exact measurable_const.mul (((Lp.stronglyMeasurable _).measurable.norm.pow_const 2).ennreal_ofReal)

theorem nativeHeatDensity_integral (q : SUPC.Job)
    (hp : parametersValid (energyParameters q))
    (d : ThermalData (energyParameters q).geometry)
    (hd : MinmaxBasisStatement (energyParameters q) d)
    (hn : nonzeroSector (energyParameters q).geometry (radius (energyParameters q)) q.N) :
    (∫⁻ X, nativeHeatDensity q d X ∂configLaw (energyParameters q).geometry q.N) =
      partition (energyParameters q) q.N (fun _ => 0) := by
  have hb := hd q.N hp.2.1 hn (fun _ => 0) zeroField_bounded
  have hN : q.N ≠ 0 := Nat.ne_of_gt hp.2.1
  unfold nativeHeatDensity
  rw [lintegral_tsum]
  · rw [partition, ite_eq_right hN]
    apply tsum_congr
    intro k
    rw [lintegral_const_mul _
      (((Lp.stronglyMeasurable _).measurable.norm.pow_const 2).ennreal_ofReal)]
    rw [SFLean.Full.W.F2OP001.l2_norm_square_integral]
    rw [hb.2.2.1.norm_eq_one k]
    simp only [one_pow, ENNReal.ofReal_one, mul_one]
    rfl
  · intro k
    exact (measurable_const.mul
      (((Lp.stronglyMeasurable _).measurable.norm.pow_const 2).ennreal_ofReal)).aemeasurable

theorem equilibrium_eq_normalizedHeat (q : SUPC.Job)
    (hp : parametersValid (energyParameters q))
    (d : ThermalData (energyParameters q).geometry)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 (energyParameters q) d) :
    equilibriumLaw (energyParameters q) d =
      (partition (energyParameters q) q.N (fun _ => 0))⁻¹ •
        (configLaw (energyParameters q).geometry q.N).withDensity (nativeHeatDensity q d) := by
  have hb := hd.1 q.N hp.2.1 hd.2.2.2.2 (fun _ => 0) zeroField_bounded
  have hZ := (hd.2.2.1 q.N hd.2.2.2.2 (fun _ => 0) zeroField_bounded).1
  have hpos := ENNReal.toReal_pos hZ.1 hZ.2
  have hN : q.N ≠ 0 := Nat.ne_of_gt hp.2.1
  rw [← withDensity_smul _ (heatDensity_measurable q d)]
  dsimp only [equilibriumLaw, positionLaw, gibbs, energyParameters]
  congr 1
  funext X
  simp only [ite_eq_right hN]
  dsimp only [Pi.smul_apply, smul_eq_mul]
  unfold nativeHeatDensity
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  have hw : heatWeight q.T.val
      (spectralLevel (energyParameters q).geometry (radius (energyParameters q))
        q.N (fun _ => 0) k) ≠ ⊤ := by
    simp only [heatWeight, ite_eq_right (hb.1 k).2, ite_eq_right (hb.1 k).1]
    exact ENNReal.ofReal_ne_top
  erw [div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos hpos,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hw,
    ENNReal.ofReal_toReal hZ.2, div_eq_mul_inv]
  ac_rfl

theorem map_withDensity_configuration (h : ConfigurationLawStatement) (q : SUPC.Job)
    (f : Paths.Start q.N → ℝ≥0∞) (hf : Measurable f) :
    ((configLaw (energyParameters q).geometry q.N).withDensity
      (fun X => f (configurationEquiv q.N X))).map (configurationEquiv q.N) =
      (Paths.configurationLebesgue q.N).withDensity f := by
  ext s hs
  rw [Measure.map_apply (configuration_preserving h q).measurable hs,
    withDensity_apply _ ((configuration_preserving h q).measurable hs), withDensity_apply _ hs]
  exact (configuration_preserving h q).setLIntegral_comp_preimage hs hf

theorem equilibrium_probability (q : SUPC.Job)
    (d : ThermalData (energyParameters q).geometry)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 (energyParameters q) d) :
    IsProbabilityMeasure (equilibriumLaw (energyParameters q) d) :=
  (SFLean.Full.W.THW023.StateLawStatement_holds _ _ q.N univ
    (gibbs (energyParameters q) d q.N (fun _ => 0))
    (hd.2.2.1 q.N hd.2.2.2.2 (fun _ => 0) zeroField_bounded).2.1).1

end SFLean.Full.W.CCAL55
