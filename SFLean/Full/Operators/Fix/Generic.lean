module

public import SFLean.Full.Operators.Fix.Reuse.OPW023.GibbsDensity
public import SFLean.Full.Operators.Fix.Reuse.OPW024.GibbsBasis
public import SFLean.Full.Operators.Fix.Reuse.OPW025.GibbsOperator
public import SFLean.Full.Operators.Fix.Reuse.OPW040.HeatRankOne
public import SFLean.Full.Operators.Fix.Reuse.OPW041.HeatSpectralAction
public import SFLean.Full.Operators.Fix.Reuse.OPW042.HeatEvolution
public import SFLean.Full.Operators.Fix.Reuse.OPW046.HeatSemigroup
public import SFLean.Full.Operators.Fix.Reuse.OPW056.ShiftedPairBound
public import SFLean.Full.Operators.Fix.Reuse.OPW057.WeakSolve
public import SFLean.Full.Operators.Fix.Reuse.OPW058.Regularity
public import SFLean.Full.Operators.Fix.Reuse.OPW059.ResolventInverse
public import SFLean.Full.Operators.Fix.Reuse.OPW060.WeakResolventCompact
public import SFLean.Full.Operators.Fix.Reuse.OPW061.CompactBasis
public import SFLean.Full.Operators.Fix.Reuse.OPW062.PositiveShiftedResolvent
public import SFLean.Full.Operators.Fix.Reuse.OPW063.ResolventEigenfamily
public import SFLean.Full.Operators.Fix.Reuse.OPW064.Minmax
public import SFLean.Full.Operators.Assembly

@[expose] public section

/-! Completeness is quantified in the propositions so it cannot be dropped. -/
noncomputable section
open Set Filter
open scoped Topology
namespace SFLean.Full.Operators.Fix

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

def CoerciveWeakSolveStatementV2 : Prop :=
  ∀ (hH : CompleteSpace H), letI := hH; CoerciveWeakSolveStatement (H := H) (ι := ι)

def WeakResolventRegularityStatementV2 : Prop :=
  ∀ (hH : CompleteSpace H), letI := hH; WeakResolventRegularityStatement (H := H) (ι := ι)

def WeakResolventInverseStatementV2 : Prop :=
  ∀ (hH : CompleteSpace H), letI := hH; WeakResolventInverseStatement (H := H) (ι := ι)

def FormRepresentationStatementV2 : Prop :=
  ∀ (hH : CompleteSpace H), letI := hH; FormRepresentationStatement (H := H) (ι := ι)

def CompactBasisEnumerationStatementV2 : Prop :=
  CompactResolutionStatement (H := H) →
  ∀ (D : Set (FormJet H ι)) [CompleteSpace (physicalSpace D)]
    (R : physicalSpace D →L[ℂ] physicalSpace D),
    InfiniteFormDimensionStatement D → IsCompactOperator R → R.IsSymmetric →
    Function.Injective R → (∀ f, 0 ≤ (inner ℂ f (R f)).re) →
      ∃ r e, IsResolventEigenbasis D R r e

def PositiveShiftedResolventStatementV2 : Prop :=
  ∀ (hH : CompleteSpace H), letI := hH; PositiveShiftedResolventStatement (H := H) (ι := ι)

def MinmaxSpectrumStatementV2 : Prop :=
  ∀ (hH : CompleteSpace H), letI := hH; MinmaxSpectrumStatement (H := H) (ι := ι)

def HeatRankOneSummabilityStatementV2 : Prop :=
  ∀ (hH : CompleteSpace H), letI := hH; HeatRankOneSummabilityStatement (H := H) (ι := ι)

def HeatEvolutionStatementV2 : Prop :=
  ∀ (hH : CompleteSpace H), letI := hH; HeatEvolutionStatement (H := H) (ι := ι)

def HeatTraceBasisStatementV2 : Prop :=
  ∀ (hH : CompleteSpace H), letI := hH; HeatTraceBasisStatement (H := H) (ι := ι)

def HeatSemigroupStatementV2 : Prop :=
  ∀ (hH : CompleteSpace H), letI := hH; HeatSemigroupStatement (H := H) (ι := ι)

def PhysicalHeatAssemblyStatementV2 : Prop :=
  ∀ (hH : CompleteSpace H), letI := hH; PhysicalHeatAssemblyStatement (H := H) (ι := ι)

def GibbsDensityStateStatementV2 : Prop :=
  ∀ (hH : CompleteSpace H), letI := hH; GibbsDensityStateStatement (H := H) (ι := ι)

def GibbsBasisIndependenceStatementV2 : Prop :=
  ∀ (hH : CompleteSpace H), letI := hH; GibbsBasisIndependenceStatement (H := H) (ι := ι)

def GibbsStateAssemblyStatementV2 : Prop :=
  ∀ (hH : CompleteSpace H), letI := hH; GibbsStateAssemblyStatement (H := H) (ι := ι)

theorem coerciveWeakSolve_v2 : CoerciveWeakSolveStatementV2 (H := H) (ι := ι) := by
  intro hH
  letI := hH
  exact Reuse.OPW057.CoerciveWeakSolveStatement_holds

theorem weakResolventRegularity_v2 : WeakResolventRegularityStatementV2 (H := H) (ι := ι) := by
  intro hH
  letI := hH
  exact Reuse.OPW058.WeakResolventRegularityStatement_holds

theorem weakResolventInverse_v2 : WeakResolventInverseStatementV2 (H := H) (ι := ι) := by
  intro hH
  letI := hH
  exact Reuse.OPW059.WeakResolventInverseStatement_holds

theorem formRepresentation_v2 : FormRepresentationStatementV2 (H := H) (ι := ι) := by
  intro hH
  letI := hH
  exact formRepresentation Reuse.OPW056.ShiftedPairBoundStatement_holds
    (coerciveWeakSolve_v2 hH) (weakResolventRegularity_v2 hH)
    (weakResolventInverse_v2 hH) Reuse.OPW060.WeakResolventCompactStatement_holds

theorem compactBasisEnumeration_v2 : CompactBasisEnumerationStatementV2 (H := H) (ι := ι) := by
  intro hresolution D hD R hinf hc hs hi hp
  exact Reuse.OPW061.compactBasisEnumeration_on_complete_carrier
    hresolution D R hinf hc hs hi hp

theorem positiveShiftedResolvent_v2 : PositiveShiftedResolventStatementV2 (H := H) (ι := ι) := by
  intro hH
  letI := hH
  exact Reuse.OPW062.PositiveShiftedResolventStatement_holds

theorem minmaxSpectrum_v2 : MinmaxSpectrumStatementV2 (H := H) (ι := ι) := by
  intro hH
  letI := hH
  intro D q b hq hb hK hinf
  obtain ⟨c, _, R, hR, hRc, hRs, hRi, hRp⟩ := positiveShiftedResolvent_v2 hH D q b hq hb hK
  obtain ⟨r, e, he⟩ := compactBasisEnumeration_v2 compactResolution D R hinf hRc hRs hRi hRp
  obtain ⟨u, hu⟩ := Reuse.OPW063.ResolventToFormEigenfamilyStatement_holds
    D q b c R r e hq hb hR he
  have hm := Reuse.OPW064.MinmaxCharacterizationStatement_holds D q b _ u hq hb hu
  refine ⟨u, ?_, ?_⟩
  · intro k
    rw [hm k]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  · convert hu using 1
    funext k
    rw [hm k, EReal.toReal_coe]

theorem heatRankOneSummability_v2 : HeatRankOneSummabilityStatementV2 (H := H) (ι := ι) := by
  intro hH
  letI := hH
  exact Reuse.OPW040.HeatRankOneSummabilityStatement_holds

theorem heatEvolution_v2 : HeatEvolutionStatementV2 (H := H) (ι := ι) := by
  intro hH
  letI := hH
  exact Reuse.OPW042.HeatEvolutionStatement_holds

theorem heatTraceBasis_v2 : HeatTraceBasisStatementV2 (H := H) (ι := ι) := by
  intro hH
  letI := hH
  exact Reuse.OPW024.heatTraceBasis_holds

theorem heatSemigroup_v2 : HeatSemigroupStatementV2 (H := H) (ι := ι) := by
  intro hH
  letI := hH
  exact Reuse.OPW046.heatSemigroup_of_complete

theorem physicalHeatAssembly_v2 : PhysicalHeatAssemblyStatementV2 (H := H) (ι := ι) := by
  intro hH
  exact physicalHeatAssembly (heatEvolution_v2 hH) (heatSemigroup_v2 hH) (heatTraceBasis_v2 hH)

theorem gibbsDensityState_v2 : GibbsDensityStateStatementV2 (H := H) (ι := ι) := by
  intro hH
  letI := hH
  exact Reuse.OPW023.GibbsDensityStateStatement_holds

theorem gibbsBasisIndependence_v2 : GibbsBasisIndependenceStatementV2 (H := H) (ι := ι) := by
  intro hH
  letI := hH
  exact Reuse.OPW024.GibbsBasisIndependenceStatement_holds

theorem gibbsStateAssembly_v2 : GibbsStateAssemblyStatementV2 (H := H) (ι := ι) := by
  intro hH
  exact gibbsStateAssembly (gibbsDensityState_v2 hH) (gibbsBasisIndependence_v2 hH)
    Reuse.OPW025.GibbsOperatorSummabilityStatement_holds

/-- Closed tasks replace the three uninstantiated predicate templates. -/
def TestLinearityStatementV2 : Prop := TorusTestLinearityStatement ∧ ContainerTestLinearityStatement

def ScalarInjectiveStatementV2 : Prop := TorusScalarInjectiveStatement ∧ ContainerScalarInjectiveStatement

def InfiniteFormDimensionStatementV2 : Prop :=
  TorusInfiniteDimensionStatement ∧ ContainerInfiniteDimensionStatement

theorem testLinearity_v2 (hT : TorusTestLinearityStatement) (hC : ContainerTestLinearityStatement) :
    TestLinearityStatementV2 := ⟨hT, hC⟩

theorem scalarInjective_v2 (hT : TorusScalarInjectiveStatement) (hC : ContainerScalarInjectiveStatement) :
    ScalarInjectiveStatementV2 := ⟨hT, hC⟩

theorem infiniteFormDimension_v2
    (hT : TorusInfiniteDimensionStatement) (hC : ContainerInfiniteDimensionStatement) :
    InfiniteFormDimensionStatementV2 := ⟨hT, hC⟩

end SFLean.Full.Operators.Fix
