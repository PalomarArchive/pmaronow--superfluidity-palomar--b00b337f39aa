module

public import SFLean.Full.Operators.Heat
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

/-! Bounded multipliers and the canonical spectral Gibbs state. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Operators

section General
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

def GibbsDensityStateStatement : Prop :=
  ∀ (D : Set (FormJet H ι)) q b T,
    (∃ u, IsMinmaxEigenfamily D q b u) →
    0 < partition scalar D q T → partition scalar D q T ≠ ⊤ →
    (∀ f : H, 0 ≤ (inner ℂ f (gibbsDensity D q b T f)).re) ∧
    HasSum (fun k : ℕ =>
      (inner ℂ (scalar (spectralJets D q b k))
        (gibbsDensity D q b T (scalar (spectralJets D q b k)))).re) 1

def GibbsBasisIndependenceStatement : Prop :=
  ∀ (D : Set (FormJet H ι)) q b T,
    (∃ u, IsMinmaxEigenfamily D q b u) →
    0 < partition scalar D q T → partition scalar D q T ≠ ⊤ →
    ∀ (I : Type) (e : HilbertBasis I ℂ (physicalSpace D)),
      HasSum (fun i => (inner ℂ (e i : H) (gibbsDensity D q b T (e i : H))).re) 1

def GibbsOperatorSummabilityStatement : Prop :=
  ∀ (D : Set (FormJet H ι)) q b T,
    (∃ u, IsMinmaxEigenfamily D q b u) →
    0 < partition scalar D q T → partition scalar D q T ≠ ⊤ →
    ∀ B : H →L[ℂ] H,
      Summable (fun k => (spectralWeight D q T k : ℂ) *
        inner ℂ (scalar (spectralJets D q b k)) (B (scalar (spectralJets D q b k)))) ∧
      ‖gibbsOperatorExpectation D q b T B‖ ≤ ‖B‖
end General

section Multipliers
variable {X ι : Type*} [MeasurableSpace X] [Fintype ι]

def GibbsMultiplierIntegrabilityStatement : Prop :=
  ∀ (μ : Measure X) (observable : X → ℝ) C,
    Measurable observable → (∀ x, |observable x| ≤ C) →
    ∀ ψ : Lp ℂ 2 μ, Integrable (fun x => observable x * ‖ψ x‖ ^ 2) μ ∧
      |multiplicationMoment μ observable ψ| ≤ C * ‖ψ‖ ^ 2

def GibbsMultiplierExpectationStatement : Prop :=
  ∀ (μ : Measure X) (D : Set (FormJet (Lp ℂ 2 μ) ι)) q b T
    (observable : X → ℝ) (C : ℝ),
    (∃ u, IsMinmaxEigenfamily D q b u) →
    0 < partition scalar D q T → partition scalar D q T ≠ ⊤ →
    Measurable observable → (∀ x, |observable x| ≤ C) →
      Summable (fun k => spectralWeight D q T k *
        multiplicationMoment μ observable (scalar (spectralJets D q b k))) ∧
      |gibbsExpectation μ D q b T observable| ≤ C

def GibbsMultiplierTraceStatement : Prop :=
  ∀ (μ : Measure X) (D : Set (FormJet (Lp ℂ 2 μ) ι)) q b T
    (observable : X → ℝ) (C : ℝ),
    (∃ u, IsMinmaxEigenfamily D q b u) →
    0 < partition scalar D q T → partition scalar D q T ≠ ⊤ →
    Measurable observable → (∀ x, |observable x| ≤ C) →
    ∀ B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      (∀ ψ, (B ψ : X → ℂ) =ᵐ[μ] fun x => (observable x : ℂ) * ψ x) →
      gibbsOperatorExpectation D q b T B = (gibbsExpectation μ D q b T observable : ℂ)

def GibbsMultiplierStrictPositiveStatement : Prop :=
  ∀ (μ : Measure X) (D : Set (FormJet (Lp ℂ 2 μ) ι)) q b T
    (S : Set X) (observable : X → ℝ) (C : ℝ),
    (∃ u, IsMinmaxEigenfamily D q b u) →
    0 < partition scalar D q T → partition scalar D q T ≠ ⊤ →
    (∀ u ∈ D, ∀ᵐ x ∂μ, x ∉ S → scalar u x = 0) →
    Measurable observable → (∀ x, 0 ≤ observable x ∧ observable x ≤ C) →
    (∀ᵐ x ∂μ, x ∈ S → 0 < observable x) →
      0 < gibbsExpectation μ D q b T observable
end Multipliers

def RadiusObservableMeasurableStatement : Prop :=
  ∀ N U a n center, IsOpen U → Measurable (radiusObservable N U a n center)

def RadiusObservableBoundStatement : Prop :=
  ∀ N U a n center R, 0 ≤ R → ‖n‖ = 1 →
    (∀ x ∈ U, ‖x - center‖ ≤ R) →
    ∀ X, 0 ≤ radiusObservable N U a n center X ∧
      radiusObservable N U a n center X ≤ (N : ℝ) * R ^ 2

def RadiusAxisNullStatement : Prop :=
  ∀ N, 0 < N → ∀ U a n center, ‖n‖ = 1 →
    ∀ᵐ X ∂ambientLaw N, X ∈ containerAllowed N U a →
      0 < radiusObservable N U a n center X

def ContainerRadiusGibbsStatement : Prop :=
  ∀ N, 0 < N → ∀ U a T n center,
    IsOpen U → Bornology.IsBounded U → 0 < a →
    (containerAllowed N U a).Nonempty → ‖n‖ = 1 →
    let E := gibbsExpectation (ambientLaw N) (containerFormDomain N U a)
      kinetic kineticPair T (radiusObservable N U a n center)
    0 < E ∧ ∀ R, 0 ≤ R → (∀ x ∈ U, ‖x - center‖ ≤ R) → E ≤ (N : ℝ) * R ^ 2

def ClassicalInertiaStatement : Prop :=
  ∀ N, 0 < N → ∀ U a T n center,
    IsOpen U → Bornology.IsBounded U → 0 < a →
    (containerAllowed N U a).Nonempty → ‖n‖ = 1 →
    0 < classicalInertia N U a T n center ∧
      ∀ R, 0 ≤ R → (∀ x ∈ U, ‖x - center‖ ≤ R) →
        classicalInertia N U a T n center ≤ (N : ℝ) * R ^ 2 / 2

theorem classicalInertiaFromRadius (h : ContainerRadiusGibbsStatement) : ClassicalInertiaStatement := by
  intro N hN U a T n center hopen hbounded ha hne hn
  obtain ⟨hpos, hbound⟩ := h N hN U a T n center hopen hbounded ha hne hn
  constructor
  · exact mul_pos (by norm_num) hpos
  · intro R hR hU
    have he := hbound R hR hU
    change (1 / 2 : ℝ) * _ ≤ _
    linarith

end SFLean.Full.Operators
