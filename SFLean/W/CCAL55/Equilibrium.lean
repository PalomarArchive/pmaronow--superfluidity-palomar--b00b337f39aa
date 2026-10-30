module

public import SFLean.W.CCAL55.Transport
public import SFLean.W.CCAL55.Kernel

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CCAL55
open SFLean.Full.Contrib SFLean.Full.Contrib.CCAL SFLean.Full.Contrib.CCAL55
open SFLean.Full.Challenge.V2.Stiffness
open SFLean.Full.Thermal.Energy

attribute [local irreducible] boseKernelMass

theorem diagonal_measurable (q : SUPC.Job) (hq : SUPC.ShapeRange q) :
    Measurable (fun X : Defs.Paths.Start q.N => boseKernelMass q.N (SUPC.length q)
      (q.alpha / SUPC.density q) q.shape (betaOf q.T) X X) := by
  have hf : Measurable (fun X : Defs.Paths.Start q.N => (X, X)) :=
    measurable_id.prodMk measurable_id
  exact (boseKernelMass_measurable q.N (SUPC.length q) (q.alpha / SUPC.density q)
    q.shape hq.1 (betaOf q.T)).comp hf

theorem nativeDensity_eq_diagonal (h : HalfKernelExpansionStatement)
    (hlaw : ConfigurationLawStatement) (hjet : ContainerJetDictionaryStatement)
    (hfk : BHYP.FeynmanKacStatement) (q : SUPC.Job) (hq : SUPC.ShapeRange q)
    (hp : parametersValid (energyParameters q))
    (d : ThermalData (energyParameters q).geometry)
    (hd : MinmaxBasisStatement (energyParameters q) d)
    (hn : nonzeroSector (energyParameters q).geometry (radius (energyParameters q)) q.N) :
    nativeHeatDensity q d =ᵐ[configLaw (energyParameters q).geometry q.N]
      fun X => boseKernelMass q.N (SUPC.length q) (q.alpha / SUPC.density q) q.shape
        (betaOf q.T) (configurationEquiv q.N X) (configurationEquiv q.N X) := by
  filter_upwards [h hlaw hjet hfk q hq hp d hd hn] with X hX
  exact hX.symm.trans (boseKernelMass_diagonal_half_square q.N (SUPC.length q)
    (q.alpha / SUPC.density q) q.shape hq.1 (SUPC.region_open q hq)
    (betaOf q.T) (configurationEquiv q.N X)).symm

theorem partition_eq_pathPartition (hlaw : ConfigurationLawStatement)
    (q : SUPC.Job) (hq : SUPC.ShapeRange q) (hp : parametersValid (energyParameters q))
    (d : ThermalData (energyParameters q).geometry)
    (hd : MinmaxBasisStatement (energyParameters q) d)
    (hn : nonzeroSector (energyParameters q).geometry (radius (energyParameters q)) q.N)
    (hdiag : nativeHeatDensity q d =ᵐ[configLaw (energyParameters q).geometry q.N]
      fun X => boseKernelMass q.N (SUPC.length q) (q.alpha / SUPC.density q) q.shape
        (betaOf q.T) (configurationEquiv q.N X) (configurationEquiv q.N X)) :
    partition (energyParameters q) q.N (fun _ => 0) =
      Defs.Paths.containerPartition q.N (SUPC.length q) (q.alpha / SUPC.density q)
        q.shape (betaOf q.T) := by
  rw [← nativeHeatDensity_integral q hp d hd hn, lintegral_congr_ae hdiag]
  rw [(configuration_preserving hlaw q).lintegral_comp (diagonal_measurable q hq)]
  exact (containerPartition_eq_diagonal q.N (SUPC.length q) (q.alpha / SUPC.density q)
    q.shape hq.1 (betaOf q.T)).symm

theorem EquilibriumDictionaryStatement_of_halfKernelExpansion
    (h : HalfKernelExpansionStatement) : CCAL.EquilibriumDictionaryStatement := by
  intro hlaw hjet hfk q hq hp d hd
  have hdiag := nativeDensity_eq_diagonal h hlaw hjet hfk q hq hp d hd.1 hd.2.2.2.2
  have hZ := partition_eq_pathPartition hlaw q hq hp d hd.1 hd.2.2.2.2 hdiag
  rw [equilibrium_eq_normalizedHeat q hp d hd, withDensity_congr_ae hdiag]
  rw [Measure.map_smul _ (configuration_preserving hlaw q).measurable.aemeasurable,
    map_withDensity_configuration hlaw q _ (diagonal_measurable q hq), hZ]
  exact (containerBose_map_start q.N (SUPC.length q) (q.alpha / SUPC.density q)
    q.shape hq.1 (betaOf q.T)).symm

end SFLean.Full.W.CCAL55
