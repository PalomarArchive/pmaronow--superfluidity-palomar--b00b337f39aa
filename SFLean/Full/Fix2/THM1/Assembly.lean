module

public import SFLean.Full.Fix2.THM1.Families

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Fix2.THM1
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem spatial_assembly_v2 (p : Parameters) (d : ThermalData p.geometry)
    (profile : Finset Site → Point → ℝ) (b ell theta a B E C alow Bmean C0 : ℝ)
    (hp : parametersValid p) (hb : 0 < b) (ha : 0 ≤ a) (hC0 : 0 < C0)
    (hsmall : (2*Bmean)*b^3 ≤ theta/C0)
    (hd : GibbsCertificationStatementV2 p d) (hn : NonzeroSectorsStatement p)
    (ho : SpatialObservablesStatementV2 p)
    (hav : AveragedPenaltyStatement p b a B E) (hsq : ExpectedSquareStatement p a B E C)
    (hprofile : LowProfileSupplyStatementV2 p profile)
    (hlow : ∀ A, interiorSites p.geometry A → LowMomentStatement p d A (profile A) alow)
    (hgeom : CloseComparisonStatement p b C0) (hgrad : CloseGradientStatement p b (2*Bmean))
    (hclose : ∀ A, sitesValid p.geometry A → CloseMomentAtStatementV2 p d b Bmean A) :
    SpatialTargetStatement p d b ell theta a C alow C0 :=
  spatial_assembly p d profile b ell theta a B E C alow (2*Bmean) C0 hp hb ha hC0 hsmall
    hn hd.2.2.1 hd.2.2.2.1 (ho hp.1) hav hsq (lowProfileSupply_forget_v2 p profile hprofile)
    hlow hgeom hgrad (fun A hA => (hclose A hA).2.2)

theorem package_assembly_v2 (p : Parameters) (d : ThermalData p.geometry)
    (profile : Finset Site → Point → ℝ)
    (c Cins Cf Centropy b ell theta a B E C alow Bmean C0 : ℝ)
    (hp : parametersValid p) (halpha : 1 ≤ p.alpha) (hb : 0 < b) (ha : 0 ≤ a)
    (hC0 : 0 < C0) (hsmall : (2*Bmean)*b^3 ≤ theta/C0)
    (hd : GibbsCertificationStatementV2 p d) (hLaw : StateLawStatement)
    (hn : NonzeroSectorsStatement p) (hv : GibbsVariationStatement p)
    (he : EntropyPerParticleStatementV2 p) (hl : RawLowerStatement p Centropy)
    (habsorb : c*p.alpha*(p.N : ℝ) ≤ rawLower p Centropy)
    (hCf : 0 < Cf) (hHeat : HeatSummabilityStatement p) (hRatio : FrameRatioStatement p Cins Cf)
    (hi : InsertionPartitionStatementV2 p Cins Cf) (ht : IncrementTemperatureCondition p Cf)
    (ho : SpatialObservablesStatementV2 p) (hav : AveragedPenaltyStatement p b a B E)
    (hsq : ExpectedSquareStatement p a B E C) (hprofile : LowProfileSupplyStatementV2 p profile)
    (hlow : ∀ A, interiorSites p.geometry A → LowMomentStatement p d A (profile A) alow)
    (hgeom : CloseComparisonStatement p b C0) (hgrad : CloseGradientStatement p b (2*Bmean))
    (hclose : ∀ A, sitesValid p.geometry A → CloseMomentAtStatementV2 p d b Bmean A) :
    PackageTargetStatement p d c (Cins+5/4) b ell theta a C alow C0 := by
  have hprob : IsProbabilityMeasure (equilibriumLaw p d) :=
    (hLaw p.geometry (radius p) p.N univ (gibbs p d p.N (fun _ => 0))
      (hd.2.2.1 p.N hd.2.2.2.2 (fun _ => 0) zeroField_bounded).2.1).1
  exact ⟨hd.1, hprob,
    energy_assembly_v2 p d c Centropy Cins Cf hp halpha hd hn hv he hl habsorb
      (rawIncrement_from_partition_v2 p Cins Cf hp hCf hn hHeat hRatio hi) ht,
    spatial_assembly_v2 p d profile b ell theta a B E C alow Bmean C0 hp hb ha hC0 hsmall
      hd hn ho hav hsq hprofile hlow hgeom hgrad hclose⟩

theorem uniformPackage_assembly_v2 (Cins Cf Centropy Ccut : ℝ)
    (hCf : 0 < Cf) (hCe : 0 < Centropy) (hCut : 0 < Ccut)
    (hEnergy : RawEnergyFamilyAtStatementV2 Cins Cf Centropy Ccut)
    (hTemperature : ∀ alpha0 b, TemperatureThresholdStatement alpha0 Centropy Cf Ccut b)
    (hSpatial : SpatialProviderChoicesStatementV2 (Cins+5/4)) (hLaw : StateLawStatement) :
    UniformPackageStatement Cins :=
  uniformPackage_assembly Cins Cf Centropy Ccut hCf hCe hCut
    (rawEnergyFamily_forget_v2 Cins Cf Centropy Ccut hCut hEnergy) hTemperature
    (spatialConstants_from_providers_v2 (Cins+5/4) hSpatial) hLaw

theorem uniformTorus_assembly_v2 (Cins : ℝ) (h : UniformPackageStatement Cins)
    (ho : TorusOrbitalSupplyStatement) : UniformTorusStatement Cins :=
  uniformTorus_assembly Cins h ho

theorem uniformContainer_assembly_v2 (Cins : ℝ) (h : UniformPackageStatement Cins)
    (ho : ContainerOrbitalSupplyStatement) (hGeometry : ContainerGeometryStatement) :
    UniformContainerStatement Cins := uniformContainer_assembly Cins h ho hGeometry

def ThermalBlueprintStatementV2 : Prop := ThermalBlueprintStatement

theorem thermalBlueprint_assembly_v2
    (hRaw : RawEnergyNodeFamilyStatementV2)
    (hTemperature : ∀ alpha0 C Cf Ccut b, TemperatureThresholdStatement alpha0 C Cf Ccut b)
    (hPenalty : ∀ Cinc : ℝ, 0 < Cinc → PenaltyNodeFamilyStatementV2 Cinc)
    (hLow : ∀ Cinc : ℝ, 0 < Cinc → LowNodeFamilyStatementV2 Cinc)
    (hClose : ∀ Cinc : ℝ, 0 < Cinc → CloseNodeFamilyStatementV2 Cinc)
    (hLaw : StateLawStatement) (hTorus : TorusOrbitalSupplyStatement)
    (hContainer : ContainerOrbitalSupplyStatement) (hGeometry : ContainerGeometryStatement) :
    ThermalBlueprintStatementV2 := by
  obtain ⟨Cins, Cf, C, Ccut, hi, hf, hc, hcut, _, hnodes⟩ := hRaw
  have hinc : 0 < Cins+5/4 := by linarith
  have he := rawEnergyFamily_assembly_v2 Cins Cf C Ccut hnodes
  have hs := spatialProviderChoices_assembly_v2 (Cins+5/4) hinc
    (hPenalty (Cins+5/4) hinc) (hLow (Cins+5/4) hinc) (hClose (Cins+5/4) hinc)
  have hu := uniformPackage_assembly_v2 Cins Cf C Ccut hf hc hcut he
    (fun alpha0 b => hTemperature alpha0 C Cf Ccut b) hs hLaw
  exact ⟨Cins, hi, uniformTorus_assembly_v2 Cins hu hTorus,
    uniformContainer_assembly_v2 Cins hu hContainer hGeometry⟩

end SFLean.Full.Fix2.THM1
