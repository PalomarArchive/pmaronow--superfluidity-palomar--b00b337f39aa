module

public import SFLean.Full.Operators.Easy

@[expose] public section

/-! Conditional operator assembly from the named explicit input propositions. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Operators

def ContainerKineticOperatorStatement : Prop :=
  ∀ N U a, IsOpen U → Bornology.IsBounded U →
    IsClosedForm (containerFormDomain N U a) kinetic ∧
    HasSelfAdjointOperator (containerFormDomain N U a) kineticPair ∧
    NonnegativeWeakOperatorStatement (containerFormDomain N U a) kineticPair ∧
    HasCompactResolvent (containerFormDomain N U a) kineticPair

theorem containerKineticOperator (hcore : ContainerClosedFormsStatement)
    (hrep : ∀ N, FormRepresentationStatement (H := ContainerL2 N) (ι := Direction N))
    (hcompact : ∀ N U a, Bornology.IsBounded U →
      HasCompactFormEmbedding (containerFormDomain N U a)) : ContainerKineticOperatorStatement := by
  intro N U a hopen hb
  have hc := (hcore N U a hopen hb).1
  have hp := kineticPairLaws (containerFormDomain N U a)
  obtain ⟨hA, hK⟩ := hrep N _ _ _ hc hp
  exact ⟨hc, hA, nonnegativeWeakOperator _ _ _ hp (fun u _ => kinetic_nonnegative u),
    hK (hcompact N U a hb)⟩

def TorusPackageStatement : Prop :=
  TorusCarrierDensityStatement ∧ TorusOperatorStatement ∧ TorusMinmaxSpectrumStatement ∧
    TorusHeatTraceStatement ∧ TorusHeatOperatorStatement ∧ TorusGibbsStatement ∧ TorusC2Statement

def ContainerPackageStatement : Prop :=
  ContainerCarrierDensityStatement ∧ ContainerKineticOperatorStatement ∧ ContainerOperatorStatement ∧
    ContainerMinmaxSpectrumStatement ∧ ContainerHeatTraceStatement ∧ ContainerHeatOperatorStatement ∧
    ContainerGibbsStatement ∧ ContainerC2Statement ∧ ClassicalInertiaStatement

def OperatorPackageStatement : Prop := TorusPackageStatement ∧ ContainerPackageStatement

section Paths
variable {P : Type*} [MeasurableSpace P]

theorem torusPackageFromNodes (ν : TorusPathLaw P) (w : TorusWinding P) (K : TorusBoseKernel)
    (hcarrier : TorusCarrierDensityStatement)
    (hlinear : TorusTestLinearityStatement) (hinjective : TorusScalarInjectiveStatement)
    (hcomparison : TorusTwistComparisonStatement) (htransfer : TorusClosedTwistTransferStatement)
    (hpair : TorusFormPairStatement)
    (hrep : ∀ N L, FormRepresentationStatement (H := TorusL2 N L) (ι := Direction N))
    (hcompact : TorusCompactEmbeddingStatement) (hinfinite : TorusInfiniteDimensionStatement)
    (hspectrum : ∀ N L, MinmaxSpectrumStatement (H := TorusL2 N L) (ι := Direction N))
    (henum : FreeTorusEnumerationStatement) (hlevel : TorusFreeLevelComparisonStatement)
    (hmajor : TorusHeatMajorantStatement) (hgauss : GaussianLatticeHeatStatement)
    (htwisted : TorusTwistedHeatComparisonStatement)
    (hweighted : ∀ N L, WeightedHeatFinitenessStatement (J := TorusJet N L) (H := TorusL2 N L))
    (hphysical : ∀ N L, PhysicalHeatAssemblyStatement (H := TorusL2 N L) (ι := Direction N))
    (hstate : ∀ N L, GibbsStateAssemblyStatement (H := TorusL2 N L) (ι := Direction N))
    (hFK : TorusBoseTraceIdentityStatement ν K) (hmoment : TorusWindingMomentStatement ν w)
    (hphase : TorusTwistCharacteristicStatement ν w)
    (hdom : TwistDerivativeDominationStatement (P := P))
    (hintegral : DominatedC2IntegralStatement (P := P)) : TorusPackageStatement := by
  have hcore := torusClosedForms hlinear hinjective hcomparison htransfer hpair
  have hop := torusOperator hcore hrep hcompact
  have hspec := torusMinmaxSpectrum hcore hcompact hinfinite hspectrum
  have hheat := torusHeatTrace hcore hspec henum hlevel hmajor hgauss hcomparison htwisted
    (fun N L => positiveHeat (J := TorusJet N L) (H := TorusL2 N L)) hweighted
  exact ⟨hcarrier, hop, hspec, hheat, torusHeatOperator hcore hspec hheat hphysical,
    torusGibbs hspec hheat hstate, torusC2 ν w K hheat hFK hmoment hphase hdom hintegral⟩

theorem containerPackageFromNodes (ν : ContainerPathLaw P)
    (area radiusTime : ContainerPathObservable P) (K : ContainerBoseKernel)
    (hcarrier : ContainerCarrierDensityStatement)
    (hlinear : ContainerTestLinearityStatement) (hinjective : ContainerScalarInjectiveStatement)
    (hangular : ContainerAngularBoundStatement) (htransfer : ContainerClosedRotationTransferStatement)
    (hpair : ContainerRotatingPairStatement)
    (hrep : ∀ N, FormRepresentationStatement (H := ContainerL2 N) (ι := Direction N))
    (hcube : CubeCompactEmbeddingStatement)
    (hrestrict : ∀ N, CompactEmbeddingRestrictionStatement (H := ContainerL2 N) (ι := Direction N))
    (hinfinite : ContainerInfiniteDimensionStatement)
    (hspectrum : ∀ N, MinmaxSpectrumStatement (H := ContainerL2 N) (ι := Direction N))
    (henum : FreeCubeEnumerationStatement) (hlevel : CubeFreeLevelComparisonStatement)
    (hmajor : ContainerHeatMajorantStatement) (hgauss : GaussianLatticeHeatStatement)
    (hrotation : ContainerRotatingHeatComparisonStatement)
    (hweighted : ∀ N, WeightedHeatFinitenessStatement (J := ContainerJet N) (H := ContainerL2 N))
    (hphysical : ∀ N, PhysicalHeatAssemblyStatement (H := ContainerL2 N) (ι := Direction N))
    (hstate : ∀ N, GibbsStateAssemblyStatement (H := ContainerL2 N) (ι := Direction N))
    (hFK : ContainerBoseTraceIdentityStatement ν K)
    (hmoment : ContainerRotationMomentStatement ν area radiusTime)
    (hphase : ContainerRotationCharacteristicStatement ν area radiusTime)
    (hdom : RotationDerivativeDominationStatement (P := P))
    (hintegral : DominatedC2IntegralStatement (P := P))
    (hmeas : RadiusObservableMeasurableStatement) (hbound : RadiusObservableBoundStatement)
    (haxis : RadiusAxisNullStatement)
    (hexpect : ∀ N, GibbsMultiplierExpectationStatement (X := Ambient N) (ι := Direction N))
    (hpositive : ∀ N, GibbsMultiplierStrictPositiveStatement (X := Ambient N) (ι := Direction N)) :
    ContainerPackageStatement := by
  have hcore := containerClosedForms hlinear hinjective hangular htransfer hpair
  have hcompact := containerCompactEmbedding hlinear containingCube containerDomainMonotonicity hcube hrestrict
  have hop := containerOperator hcore hrep hcompact
  have hkin := containerKineticOperator hcore hrep hcompact
  have hspec := containerMinmaxSpectrum hcore hcompact hinfinite hspectrum
  have hheat := containerHeatTrace hcore hspec containingCube henum hlevel containerDomainMonotonicity
    hmajor hgauss hangular hrotation (fun N => positiveHeat (J := ContainerJet N) (H := ContainerL2 N)) hweighted
  have hradius := containerRadiusGibbs hspec hheat hmeas hbound haxis hcarrier hexpect hpositive
  exact ⟨hcarrier, hkin, hop, hspec, hheat, containerHeatOperator hcore hspec hheat hphysical,
    containerGibbs hspec hheat hstate,
    containerC2 ν area radiusTime K hheat hFK hmoment hphase hdom hintegral,
    classicalInertiaFromRadius hradius⟩
end Paths

theorem operatorPackage (htorus : TorusPackageStatement) (hcontainer : ContainerPackageStatement) :
    OperatorPackageStatement := ⟨htorus, hcontainer⟩

end SFLean.Full.Operators
