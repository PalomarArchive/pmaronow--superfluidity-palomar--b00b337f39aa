module

public import SFLean.Full.Operators.Foundation
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

/-! Two levels of form-representation and compact-spectrum leaves. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Operators

section General
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

def IsWeakResolvent (D : Set (FormJet H ι))
    (b : FormJet H ι → FormJet H ι → ℂ) (c : ℝ)
    (R : physicalSpace D →L[ℂ] physicalSpace D) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : physicalSpace D, ∃ u ∈ D,
    scalar u = (R f : H) ∧ ‖u‖ ≤ C * ‖f‖ ∧
    ∀ v ∈ D, b v u + (c : ℂ) * inner ℂ (scalar v) (scalar u) =
      inner ℂ (scalar v) (f : H)

def ShiftedPairBoundStatement : Prop :=
  ∀ (D : Set (FormJet H ι)) q b, IsClosedForm D q → FormPairLaws D b q →
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧
      (∀ u ∈ D, δ * ‖u‖ ^ 2 ≤ q u + c * ‖scalar u‖ ^ 2) ∧
      ∀ u ∈ D, ∀ v ∈ D,
        ‖b v u + (c : ℂ) * inner ℂ (scalar v) (scalar u)‖ ≤ C * ‖v‖ * ‖u‖

def CoerciveWeakSolveStatement : Prop :=
  ∀ (D : Set (FormJet H ι)) q b c C δ,
    IsClosedForm D q → FormPairLaws D b q → 0 < c → 0 < C → 0 < δ →
    (∀ u ∈ D, δ * ‖u‖ ^ 2 ≤ q u + c * ‖scalar u‖ ^ 2) →
    (∀ u ∈ D, ∀ v ∈ D,
      ‖b v u + (c : ℂ) * inner ℂ (scalar v) (scalar u)‖ ≤ C * ‖v‖ * ‖u‖) →
    ∃ R : physicalSpace D →L[ℂ] physicalSpace D, IsWeakResolvent D b c R

def WeakResolventRegularityStatement : Prop :=
  ∀ (D : Set (FormJet H ι)) q b c (R : physicalSpace D →L[ℂ] physicalSpace D),
    IsClosedForm D q → FormPairLaws D b q → IsWeakResolvent D b c R →
      R.IsSymmetric ∧ Function.Injective R ∧ DenseRange R

def WeakResolventInverseStatement : Prop :=
  ∀ (D : Set (FormJet H ι)) q b c (R : physicalSpace D →L[ℂ] physicalSpace D),
    IsClosedForm D q → FormPairLaws D b q → IsWeakResolvent D b c R →
    R.IsSymmetric → Function.Injective R → DenseRange R → HasSelfAdjointOperator D b

def WeakResolventCompactStatement : Prop :=
  ∀ (D : Set (FormJet H ι)) b c (R : physicalSpace D →L[ℂ] physicalSpace D),
    HasCompactFormEmbedding D → IsWeakResolvent D b c R → IsCompactOperator R

def FormRepresentationStatement : Prop :=
  ∀ (D : Set (FormJet H ι)) q b, IsClosedForm D q → FormPairLaws D b q →
    HasSelfAdjointOperator D b ∧
      (HasCompactFormEmbedding D → HasCompactResolvent D b)

theorem formRepresentation
    (hbound : ShiftedPairBoundStatement (H := H) (ι := ι))
    (hsolve : CoerciveWeakSolveStatement (H := H) (ι := ι))
    (hregular : WeakResolventRegularityStatement (H := H) (ι := ι))
    (hinverse : WeakResolventInverseStatement (H := H) (ι := ι))
    (hcompact : WeakResolventCompactStatement (H := H) (ι := ι)) :
    FormRepresentationStatement (H := H) (ι := ι) := by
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

/-- The sorted basis of the compact, injective positive shifted resolvent. -/
def IsResolventEigenbasis (D : Set (FormJet H ι))
    (R : physicalSpace D →L[ℂ] physicalSpace D) (r : ℕ → ℝ)
    (e : ℕ → physicalSpace D) : Prop :=
  Orthonormal ℂ e ∧ Dense ((Submodule.span ℂ (Set.range e)).carrier) ∧
    (∀ k, 0 < r k) ∧ Antitone r ∧ Tendsto r atTop (𝓝 0) ∧
    ∀ k, R (e k) = (r k : ℂ) • e k

def CompactResolutionStatement : Prop :=
  ∀ (K : Submodule ℂ H) [CompleteSpace K] (R : K →L[ℂ] K),
    IsCompactOperator R → R.IsSymmetric →
    (⨆ z : ℂ, Module.End.eigenspace R.toLinearMap z).topologicalClosure = ⊤ ∧
    ∀ z : ℂ, z ≠ 0 → FiniteDimensional ℂ (Module.End.eigenspace R.toLinearMap z)

def CompactBasisEnumerationStatement : Prop :=
  CompactResolutionStatement (H := H) →
  ∀ (D : Set (FormJet H ι)) (R : physicalSpace D →L[ℂ] physicalSpace D),
    InfiniteFormDimensionStatement D → IsCompactOperator R → R.IsSymmetric →
    Function.Injective R → (∀ f, 0 ≤ (inner ℂ f (R f)).re) →
      ∃ r e, IsResolventEigenbasis D R r e

def PositiveShiftedResolventStatement : Prop :=
  ∀ (D : Set (FormJet H ι)) q b, IsClosedForm D q → FormPairLaws D b q →
    HasCompactFormEmbedding D →
    ∃ c : ℝ, 0 < c ∧ ∃ R : physicalSpace D →L[ℂ] physicalSpace D,
      IsWeakResolvent D b c R ∧ IsCompactOperator R ∧ R.IsSymmetric ∧
      Function.Injective R ∧ ∀ f, 0 ≤ (inner ℂ f (R f)).re

def ResolventToFormEigenfamilyStatement : Prop :=
  ∀ (D : Set (FormJet H ι)) q b c (R : physicalSpace D →L[ℂ] physicalSpace D) r e,
    IsClosedForm D q → FormPairLaws D b q →
    IsWeakResolvent D b c R → IsResolventEigenbasis D R r e →
    ∃ u, IsEigenfamily D b (fun k => (r k)⁻¹ - c) u

def MinmaxCharacterizationStatement : Prop :=
  ∀ (D : Set (FormJet H ι)) q b eigenvalues u,
    IsClosedForm D q → FormPairLaws D b q → IsEigenfamily D b eigenvalues u →
      ∀ k, minmax scalar D q k = (eigenvalues k : EReal)

def MinmaxSpectrumStatement : Prop :=
  ∀ (D : Set (FormJet H ι)) q b, IsClosedForm D q → FormPairLaws D b q →
    HasCompactFormEmbedding D → InfiniteFormDimensionStatement D →
      ∃ u, IsMinmaxEigenfamily D q b u

omit [CompleteSpace H] in
theorem minmaxSpectrum
    (hresolution : CompactResolutionStatement (H := H))
    (henumerate : CompactBasisEnumerationStatement (H := H) (ι := ι))
    (hpositive : PositiveShiftedResolventStatement (H := H) (ι := ι))
    (hjets : ResolventToFormEigenfamilyStatement (H := H) (ι := ι))
    (hminmax : MinmaxCharacterizationStatement (H := H) (ι := ι)) :
    MinmaxSpectrumStatement (H := H) (ι := ι) := by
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

end General
end SFLean.Full.Operators
