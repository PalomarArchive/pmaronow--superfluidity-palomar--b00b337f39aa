module

public import SFLean.Full.Thermal.Spatial.Close
public import SFLean.Full.Thermal.Energy.Temperature

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Thermal.Spatial
open Energy

def SpatialTargetStatement (p : Parameters) (d : ThermalData p.geometry)
    (b ell theta a C alow C0 : ℝ) : Prop :=
  LocalPenaltyStatement p d b a C ∧ FieldDensityStatement p d (Real.exp 1*C) ∧
    LowTailStatement p d ell (alow-2*ell) ∧ CloseTailStatement p d theta b C0⁻¹

def LowProfileSupplyStatement (p : Parameters) (profile : Finset Site → Point → ℝ) : Prop :=
  ∀ A : Finset Site, interiorSites p.geometry A → ∃ C : ℝ,
    ShortageProfileStatement p A (profile A) C ∧ Measurable (particleSum (j:=p.N) (profile A))

theorem spatial_assembly (p : Parameters) (d : ThermalData p.geometry)
    (profile : Finset Site → Point → ℝ) (b ell theta a B E C alow Bclose C0 : ℝ)
    (hp : parametersValid p) (hb : 0 < b) (ha : 0 ≤ a) (hC0 : 0 < C0)
    (hsmall : Bclose*b^3 ≤ theta/C0)
    (hn : NonzeroSectorsStatement p) (hg : GibbsStateStatement p d)
    (heq : GibbsEqualityStatement p d) (ho : SpatialObservablesStatement p)
    (hav : AveragedPenaltyStatement p b a B E) (hsq : ExpectedSquareStatement p a B E C)
    (hprofile : LowProfileSupplyStatement p profile)
    (hlow : ∀ A, interiorSites p.geometry A → LowMomentStatement p d A (profile A) alow)
    (hgeom : CloseComparisonStatement p b C0) (hgrad : CloseGradientStatement p b Bclose)
    (hclose : ∀ A, sitesValid p.geometry A → CloseMomentStatement p d b Bclose A) :
    SpatialTargetStatement p d b ell theta a C alow C0 := by
  have hpen := penalty_assembly p d b a B E C ho hav hsq
  refine ⟨hpen, density_from_penalty p d b a C hp.2.2.1 ha hb hg heq hn ho hpen, ?_, ?_⟩
  · intro A hA
    obtain ⟨Cphi, hphi, hmeas⟩ := hprofile A hA
    exact lowTail_from_moment p d A (profile A) ell alow Cphi hphi (hlow A hA) hmeas
  · intro A hA
    obtain ⟨L, hL⟩ := (hgrad A hA).1.2.2.1
    exact closeTail_from_moment p d A theta b Bclose C0 hp.2.2.2.2 hb hC0 hsmall hgeom hA
      hL.continuous.measurable (hclose A hA)

def PackageTargetStatement (p : Parameters) (d : ThermalData p.geometry)
    (c Cinc b ell theta a C alow C0 : ℝ) : Prop :=
  MinmaxBasisStatement p d ∧ IsProbabilityMeasure (equilibriumLaw p d) ∧
    EnergyTargetStatement p c Cinc ∧
    SpatialTargetStatement p d b ell theta a C alow C0

theorem package_assembly (p : Parameters) (d : ThermalData p.geometry)
    (profile : Finset Site → Point → ℝ)
    (c Cinc Cins Cf Centropy b ell theta a B E C alow Bclose C0 : ℝ)
    (hp : parametersValid p) (halpha : 1 ≤ p.alpha) (hb : 0 < b) (ha : 0 ≤ a)
    (hC0 : 0 < C0) (hsmall : Bclose*b^3 ≤ theta/C0)
    (hspec : MinmaxBasisStatement p d) (hlaw : StateLawStatement)
    (hn : NonzeroSectorsStatement p) (hg : GibbsStateStatement p d)
    (heq : GibbsEqualityStatement p d) (hv : GibbsVariationStatement p)
    (he : EntropyPerParticleStatement p) (hl : RawLowerStatement p Centropy)
    (habsorb : c*p.alpha*(p.N : ℝ) ≤ rawLower p Centropy)
    (hi : InsertionPartitionStatement p Cins Cf) (ht : IncrementTemperatureCondition p Cf)
    (hCinc : Cinc = Cins+5/4)
    (ho : SpatialObservablesStatement p) (hav : AveragedPenaltyStatement p b a B E)
    (hsq : ExpectedSquareStatement p a B E C)
    (hprofile : LowProfileSupplyStatement p profile)
    (hlow : ∀ A, interiorSites p.geometry A → LowMomentStatement p d A (profile A) alow)
    (hgeom : CloseComparisonStatement p b C0) (hgrad : CloseGradientStatement p b Bclose)
    (hclose : ∀ A, sitesValid p.geometry A → CloseMomentStatement p d b Bclose A) :
    PackageTargetStatement p d c Cinc b ell theta a C alow C0 := by
  subst Cinc
  have hprob : IsProbabilityMeasure (equilibriumLaw p d) :=
    (hlaw p.geometry (radius p) p.N univ (gibbs p d p.N (fun _ => 0))
      (hg p.N (hn p.N (by omega)) (fun _ => 0) zeroField_bounded).2.1).1
  exact ⟨hspec, hprob, energy_assembly p d c Centropy Cins Cf hp halpha hn hg heq hv he hl habsorb
    (rawIncrement_from_partition p Cins Cf hp.2.2.2.1 hi) ht,
    spatial_assembly p d profile b ell theta a B E C alow Bclose C0 hp hb ha hC0 hsmall
      hn hg heq ho hav hsq hprofile hlow hgeom hgrad hclose⟩

end SFLean.Full.Thermal.Spatial
