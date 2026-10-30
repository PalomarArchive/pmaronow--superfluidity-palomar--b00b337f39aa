module

public import SFLean.Full.Contrib.ACAL02.HeatDensity
public import SFLean.W.ACAL.Dict
public import SFLean.W.THW023.StateLaw
public import SFLean.W.FOX002.TorusDiagonal
public import SFLean.W.F2OP001.Parseval

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.ACAL02
open SFLean.Full.Contrib.ACAL SFLean.Full.Contrib.ACAL02
open SFLean.Full.Challenge.V2.Stiffness
open SFLean.Full.Thermal.Energy

theorem project_preserving (q : SFLean.Full.Contrib.SUPT.Job) :
    MeasurePreserving (projectConfiguration q)
      (configLaw (energyParameters q).geometry q.N)
      (Paths.torusLebesgue q.N (SFLean.Full.Contrib.SUPT.length q)) := by
  have h := SFLean.Full.W.THW003.project_preserving q.N
    (SFLean.Full.Contrib.SUPT.length q)
  have hLaw : SFLean.Full.W.THW003.quotientLaw q.N
      (SFLean.Full.Contrib.SUPT.length q) =
      Paths.torusLebesgue q.N (SFLean.Full.Contrib.SUPT.length q) := by
    change _ = SFLean.Full.Defs.Paths.torusLebesgue _ _
    rw [← SFLean.Full.W.FOX002.torusLaw_eq_torusLebesgue]
    symm
    exact SFLean.Full.W.OPW001.OAINamedLawStatement_holds _ _
  rw [hLaw] at h
  exact h

theorem heatDensity_measurable (q : SFLean.Full.Contrib.SUPT.Job)
    (d : ThermalData (energyParameters q).geometry) : Measurable (nativeHeatDensity q d) := by
  apply Measurable.tsum
  intro k
  exact measurable_const.mul (((Lp.stronglyMeasurable _).measurable.norm.pow_const 2).ennreal_ofReal)

theorem nativeHeatDensity_integral (q : SFLean.Full.Contrib.SUPT.Job)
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

theorem equilibrium_eq_normalizedHeat (q : SFLean.Full.Contrib.SUPT.Job)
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

theorem map_withDensity_project (q : SFLean.Full.Contrib.SUPT.Job)
    (f : Paths.Configuration q.N (SFLean.Full.Contrib.SUPT.length q) → ℝ≥0∞)
    (hf : Measurable f) :
    ((configLaw (energyParameters q).geometry q.N).withDensity
      (fun X => f (projectConfiguration q X))).map (projectConfiguration q) =
    (Paths.torusLebesgue q.N (SFLean.Full.Contrib.SUPT.length q)).withDensity f := by
  ext s hs
  rw [Measure.map_apply (project_preserving q).measurable hs,
    withDensity_apply _ ((project_preserving q).measurable hs), withDensity_apply _ hs]
  exact (project_preserving q).setLIntegral_comp_preimage hs hf

end SFLean.Full.W.ACAL02
