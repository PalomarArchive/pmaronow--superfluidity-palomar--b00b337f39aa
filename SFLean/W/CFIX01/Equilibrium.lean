module

public import SFLean.W.CFIX01.NativeAction
public import SFLean.W.CCAL55.Equilibrium
public import SFLean.W.CCAL55.EigenExpansion

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFIX01
open SFLean.Full.Contrib SFLean.Full.Contrib.CCAL SFLean.Full.Contrib.CCAL55
open SFLean.Full.Thermal.Energy

attribute [local irreducible] boseKernelMass

theorem native_half_expansion (hlaw : ConfigurationLawStatement)
    (q : SUPC.Job) (hq : SUPC.ShapeRange q)
    (hp : parametersValid (energyParameters q))
    (d : ThermalData (energyParameters q).geometry)
    (hd : MinmaxBasisStatement (energyParameters q) d)
    (hn : nonzeroSector (energyParameters q).geometry (radius (energyParameters q)) q.N) :
    ∀ᵐ X ∂configLaw (energyParameters q).geometry q.N,
      (∫⁻ Y, boseKernelMass q.N (SUPC.length q) (q.alpha / SUPC.density q) q.shape
        (Defs.Paths.halfDuration (Challenge.V2.Stiffness.betaOf q.T))
          (configurationEquiv q.N X) Y ^ 2 ∂Defs.Paths.configurationLebesgue q.N) =
        nativeHeatDensity q d X := by
  have hb := hd q.N hp.2.1 hn (fun _ => 0) zeroField_bounded
  let t := Defs.Paths.halfDuration (Challenge.V2.Stiffness.betaOf q.T)
  have hc (k : ℕ) : ∀ᵐ X ∂configLaw (energyParameters q).geometry q.N,
      inner ℂ (CCAL55.nativeRow hlaw q hq t X) (d.eigenjet q.N (fun _ => 0) k).1 =
        (Real.exp (-t.val * (spectralLevel (energyParameters q).geometry
          (radius (energyParameters q)) q.N (fun _ => 0) k).toReal) : ℂ) *
            (d.eigenjet q.N (fun _ => 0) k).1 X := by
    filter_upwards [native_kernel_on_weakEigenvector hlaw q hq hp hn t _ _ (hb.2.1 k)]
      with X hX
    rw [CCAL55.nativeRow_inner]
    exact hX.2
  filter_upwards [ae_all_iff.mpr hc] with X hX
  rw [CCAL55.nativeRow_squareMass hlaw q hq t X,
    CCAL55.nativeRow_parseval hlaw q hq hp d hd hn t X]
  unfold nativeHeatDensity
  apply tsum_congr
  intro k
  rw [hX k, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  exact CCAL55.halfCoefficient_square q.T _ (hb.1 k).1 (hb.1 k).2

theorem native_density_eq_diagonal (hlaw : ConfigurationLawStatement)
    (q : SUPC.Job) (hq : SUPC.ShapeRange q)
    (hp : parametersValid (energyParameters q))
    (d : ThermalData (energyParameters q).geometry)
    (hd : MinmaxBasisStatement (energyParameters q) d)
    (hn : nonzeroSector (energyParameters q).geometry (radius (energyParameters q)) q.N) :
    nativeHeatDensity q d =ᵐ[configLaw (energyParameters q).geometry q.N]
      fun X => boseKernelMass q.N (SUPC.length q) (q.alpha / SUPC.density q) q.shape
        (Challenge.V2.Stiffness.betaOf q.T) (configurationEquiv q.N X)
          (configurationEquiv q.N X) := by
  filter_upwards [native_half_expansion hlaw q hq hp d hd hn] with X hX
  exact hX.symm.trans (CCAL55.boseKernelMass_diagonal_half_square q.N (SUPC.length q)
    (q.alpha / SUPC.density q) q.shape hq.1 (SUPC.region_open q hq)
    (Challenge.V2.Stiffness.betaOf q.T) (configurationEquiv q.N X)).symm

theorem EquilibriumDictionaryStatementV3_holds :
    SFLean.Full.Contrib.CFIX.EquilibriumDictionaryStatementV3 := by
  intro hlaw _hjet _hfk q hq hp d hd
  have hdiag := native_density_eq_diagonal hlaw q hq hp d hd.1 hd.2.2.2.2
  have hZ := CCAL55.partition_eq_pathPartition hlaw q hq hp d hd.1 hd.2.2.2.2 hdiag
  rw [CCAL55.equilibrium_eq_normalizedHeat q hp d hd, withDensity_congr_ae hdiag]
  rw [Measure.map_smul _ (CCAL55.configuration_preserving hlaw q).measurable.aemeasurable,
    CCAL55.map_withDensity_configuration hlaw q _ (CCAL55.diagonal_measurable q hq), hZ]
  exact (CCAL55.containerBose_map_start q.N (SUPC.length q) (q.alpha / SUPC.density q)
    q.shape hq.1 (Challenge.V2.Stiffness.betaOf q.T)).symm

end SFLean.Full.W.CFIX01
