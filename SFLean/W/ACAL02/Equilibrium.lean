module

public import SFLean.W.ACAL02.Transport
public import SFLean.W.ACAL02.Endpoint
public import SFLean.Full.Challenge.V2.CorrespondenceSCStiffnessPaths

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.ACAL02
open SFLean.Full.Contrib.ACAL SFLean.Full.Contrib.ACAL02
open SFLean.Full.Challenge.V2.Stiffness
open SFLean.Full.Thermal.Energy

theorem diagonal_measurable (q : SFLean.Full.Contrib.SUPT.Job) :
    Measurable (fun X => Paths.symmetrizedKernel q.N
      (SFLean.Full.Contrib.SUPT.length q) (q.alpha / SFLean.Full.Contrib.SUPT.density q)
      (betaOf q.T) X X) := by
  rw [SFLean.Full.Challenge.V2.CorrespondenceSCStiffnessPaths.symmetrizedKernel_eq]
  have hf : Measurable (fun X : SFLean.Full.Defs.Paths.Configuration q.N
      (SFLean.Full.Contrib.SUPT.length q) => (X, X)) := measurable_id.prodMk measurable_id
  simpa only [Function.comp_def] using
    (SFLean.Full.W.FOX002.symmetrizedKernel_measurable q.N
    (SFLean.Full.Contrib.SUPT.length q) (q.alpha / SFLean.Full.Contrib.SUPT.density q)
    (betaOf q.T)).comp hf

theorem nativeDensity_eq_diagonal
    (h : HalfKernelExpansionStatement)
    (hjet : TorusJetDictionaryStatement)
    (hfk : SFLean.Full.Contrib.SUPT.ScalarFKStatement)
    (htr : SFLean.Full.Contrib.SUPT.ProductTraceStatement)
    (q : SFLean.Full.Contrib.SUPT.Job) (hK : 100 ≤ q.K.val)
    (hp : parametersValid (energyParameters q))
    (d : ThermalData (energyParameters q).geometry)
    (hd : MinmaxBasisStatement (energyParameters q) d)
    (hn : nonzeroSector (energyParameters q).geometry (radius (energyParameters q)) q.N) :
    nativeHeatDensity q d =ᵐ[configLaw (energyParameters q).geometry q.N]
      fun X => Paths.symmetrizedKernel q.N (SFLean.Full.Contrib.SUPT.length q)
        (q.alpha / SFLean.Full.Contrib.SUPT.density q) (betaOf q.T)
        (projectConfiguration q X) (projectConfiguration q X) := by
  filter_upwards [h hjet hfk htr q hK hp d hd hn] with X hX
  rw [SFLean.Full.Challenge.V2.CorrespondenceSCStiffnessPaths.symmetrizedKernel_eq,
    SFLean.Full.Challenge.V2.CorrespondenceSCStiffnessPaths.torusLebesgue_eq] at hX
  rw [SFLean.Full.Challenge.V2.CorrespondenceSCStiffnessPaths.symmetrizedKernel_eq]
  rw [← hX]
  have hs := SFLean.Full.W.FOX002.diagonal_eq_half_square q.N
    (SFLean.Full.Contrib.SUPT.length q) (q.alpha / SFLean.Full.Contrib.SUPT.density q)
    (betaOf q.T) (projectConfiguration q X)
  rw [SFLean.Full.W.FOX002.torusLaw_eq_torusLebesgue] at hs
  exact hs.symm

theorem partition_eq_pathPartition (q : SFLean.Full.Contrib.SUPT.Job)
    (hp : parametersValid (energyParameters q))
    (d : ThermalData (energyParameters q).geometry)
    (hd : MinmaxBasisStatement (energyParameters q) d)
    (hn : nonzeroSector (energyParameters q).geometry (radius (energyParameters q)) q.N)
    (hdiag : nativeHeatDensity q d =ᵐ[configLaw (energyParameters q).geometry q.N]
      fun X => Paths.symmetrizedKernel q.N (SFLean.Full.Contrib.SUPT.length q)
        (q.alpha / SFLean.Full.Contrib.SUPT.density q) (betaOf q.T)
        (projectConfiguration q X) (projectConfiguration q X)) :
    partition (energyParameters q) q.N (fun _ => 0) =
      Paths.partition q.N (SFLean.Full.Contrib.SUPT.length q)
        (q.alpha / SFLean.Full.Contrib.SUPT.density q) (betaOf q.T) := by
  rw [← nativeHeatDensity_integral q hp d hd hn, lintegral_congr_ae hdiag]
  rw [(project_preserving q).lintegral_comp (diagonal_measurable q)]
  have ht := SFLean.Full.W.FOX002.diagonal_eq_pathPartition q.N
    (SFLean.Full.Contrib.SUPT.length q) (q.alpha / SFLean.Full.Contrib.SUPT.density q)
    (betaOf q.T)
  rw [SFLean.Full.W.FOX002.torusLaw_eq_torusLebesgue] at ht
  exact ht

theorem EquilibriumDictionaryStatement_of_halfKernelExpansion
    (h : HalfKernelExpansionStatement) :
    SFLean.Full.Contrib.ACAL.EquilibriumDictionaryStatement := by
  intro hjet hfk htr q hK hp d hd
  have hdiag := nativeDensity_eq_diagonal h hjet hfk htr q hK hp d hd.1 hd.2.2.2.2
  have hZ := partition_eq_pathPartition q hp d hd.1 hd.2.2.2.2 hdiag
  rw [equilibrium_eq_normalizedHeat q hp d hd,
    withDensity_congr_ae hdiag]
  rw [Measure.map_smul _ (project_preserving q).measurable.aemeasurable,
    map_withDensity_project q _ (diagonal_measurable q), hZ]
  exact (bose_map_start q.N (SFLean.Full.Contrib.SUPT.length q)
    (q.alpha / SFLean.Full.Contrib.SUPT.density q) (betaOf q.T)).symm

end SFLean.Full.W.ACAL02
