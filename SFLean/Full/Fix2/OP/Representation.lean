module

public import SFLean.Full.Fix2.OP.Domains

@[expose] public section

/-! Completeness is a declaration parameter, including for the assembly targets. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open SFLean.Full.Operators
open scoped Topology

namespace SFLean.Full.Fix2.OP

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

def CoerciveWeakSolveStatementV2 [CompleteSpace H] : Prop :=
  CoerciveWeakSolveStatement (H := H) (ι := ι)

def CompactBasisEnumerationStatementV2 [CompleteSpace H] : Prop :=
  CompactBasisEnumerationStatement (H := H) (ι := ι)

def PositiveShiftedResolventStatementV2 [CompleteSpace H] : Prop :=
  PositiveShiftedResolventStatement (H := H) (ι := ι)

def FormRepresentationStatementV2 [CompleteSpace H] : Prop :=
  FormRepresentationStatement (H := H) (ι := ι)

def MinmaxSpectrumStatementV2 [CompleteSpace H] : Prop :=
  MinmaxSpectrumStatement (H := H) (ι := ι)

theorem coerciveWeakSolveV2 [CompleteSpace H] :
    CoerciveWeakSolveStatementV2 (H := H) (ι := ι) :=
  Fix.coerciveWeakSolve_v2 inferInstance

omit [Fintype ι] in
theorem compactBasisEnumerationV2 [CompleteSpace H] :
    CompactBasisEnumerationStatementV2 (H := H) (ι := ι) := by
  intro hresolution D R hinf hc hs hi hp
  exact Fix.Reuse.OPW061.compactBasisEnumeration_on_complete_carrier
    hresolution D R hinf hc hs hi hp

theorem positiveShiftedResolventV2 [CompleteSpace H] :
    PositiveShiftedResolventStatementV2 (H := H) (ι := ι) :=
  Fix.positiveShiftedResolvent_v2 inferInstance

theorem formRepresentationFromV2 [CompleteSpace H]
    (hbound : ShiftedPairBoundStatement (H := H) (ι := ι))
    (hsolve : CoerciveWeakSolveStatementV2 (H := H) (ι := ι))
    (hregular : WeakResolventRegularityStatement (H := H) (ι := ι))
    (hinverse : WeakResolventInverseStatement (H := H) (ι := ι))
    (hcompact : WeakResolventCompactStatement (H := H) (ι := ι)) :
    FormRepresentationStatementV2 (H := H) (ι := ι) := by
  intro D q b hq hb
  obtain ⟨c, C, δ, hc, hC, hδ, hlo, hup⟩ := hbound D q b hq hb
  obtain ⟨R, hR⟩ := hsolve D q b c C δ hq hb hc hC hδ hlo hup
  obtain ⟨hs, hi, hd⟩ := hregular D q b c R hq hb hR
  refine ⟨hinverse D q b c R hq hb hR hs hi hd, ?_⟩
  intro hK
  refine ⟨c, hc, R, hcompact D b c R hK hR, ?_⟩
  intro f
  obtain ⟨u, hu, hscalar, _, heq⟩ := hR.choose_spec.2 f
  exact ⟨u, hu, hscalar, heq⟩

theorem formRepresentationV2 [CompleteSpace H] :
    FormRepresentationStatementV2 (H := H) (ι := ι) :=
  formRepresentationFromV2 Fix.Reuse.OPW056.ShiftedPairBoundStatement_holds
    coerciveWeakSolveV2 (Fix.weakResolventRegularity_v2 inferInstance)
    (Fix.weakResolventInverse_v2 inferInstance)
    Fix.Reuse.OPW060.WeakResolventCompactStatement_holds

theorem minmaxSpectrumFromV2 [CompleteSpace H]
    (hresolution : CompactResolutionStatement (H := H))
    (henumerate : CompactBasisEnumerationStatementV2 (H := H) (ι := ι))
    (hpositive : PositiveShiftedResolventStatementV2 (H := H) (ι := ι))
    (hjets : ResolventToFormEigenfamilyStatement (H := H) (ι := ι))
    (hminmax : MinmaxCharacterizationStatement (H := H) (ι := ι)) :
    MinmaxSpectrumStatementV2 (H := H) (ι := ι) := by
  intro D q b hq hb hK hinf
  obtain ⟨c, _, R, hR, hRc, hRs, hRi, hRp⟩ := hpositive D q b hq hb hK
  obtain ⟨r, e, he⟩ := henumerate hresolution D R hinf hRc hRs hRi hRp
  obtain ⟨u, hu⟩ := hjets D q b c R r e hq hb hR he
  have hm := hminmax D q b _ u hq hb hu
  refine ⟨u, ?_, ?_⟩
  · intro k
    rw [hm k]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  · convert hu using 1
    funext k
    rw [hm k, EReal.toReal_coe]

theorem minmaxSpectrumV2 [CompleteSpace H] :
    MinmaxSpectrumStatementV2 (H := H) (ι := ι) :=
  minmaxSpectrumFromV2 compactResolution compactBasisEnumerationV2 positiveShiftedResolventV2
    Fix.Reuse.OPW063.ResolventToFormEigenfamilyStatement_holds
    Fix.Reuse.OPW064.MinmaxCharacterizationStatement_holds

theorem torusMinmaxSpectrumFromV2 (hcore : TorusClosedFormsStatement)
    (hcompact : TorusCompactEmbeddingStatement) (hinf : InfiniteFormDimensionStatementV2)
    (hspec : ∀ N L, MinmaxSpectrumStatementV2 (H := TorusL2 N L) (ι := Direction N)) :
    TorusMinmaxSpectrumStatement :=
  torusMinmaxSpectrum hcore hcompact hinf.1 hspec

theorem containerMinmaxSpectrumFromV2 (hcore : ContainerClosedFormsStatement)
    (hcompact : ∀ N U a, Bornology.IsBounded U →
      HasCompactFormEmbedding (containerFormDomain N U a))
    (hinf : InfiniteFormDimensionStatementV2)
    (hspec : ∀ N, MinmaxSpectrumStatementV2 (H := ContainerL2 N) (ι := Direction N)) :
    ContainerMinmaxSpectrumStatement :=
  containerMinmaxSpectrum hcore hcompact hinf.2 hspec

end SFLean.Full.Fix2.OP
