module

public import SFLean.Full.Defs.Operators.Gibbs
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Small domain and form nodes. Open nodes are obligations, never ambient assumptions. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Operators

section General
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

def JetNormStatement : Prop :=
  ∀ u : FormJet H ι, ‖u‖ ^ 2 = ‖scalar u‖ ^ 2 + kinetic u

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem jetNorm : JetNormStatement (H := H) (ι := ι) := by
  intro u
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
  rfl

def TestLinearityStatement (S : Set (FormJet H ι)) : Prop :=
  ∃ Q : Submodule ℂ (FormJet H ι), (Q : Set _) = S

def ScalarInjectiveStatement (D : Set (FormJet H ι)) : Prop := Set.InjOn scalar D

def InfiniteFormDimensionStatement (D : Set (FormJet H ι)) : Prop :=
  ∀ k : ℕ, ∃ E : Submodule ℂ (FormJet H ι), FiniteDimensional ℂ E ∧
    Module.finrank ℂ E = k + 1 ∧ (E : Set _) ⊆ D ∧
      Set.InjOn (scalar (H := H) (ι := ι)) (E : Set (FormJet H ι))

def KineticClosedTransferStatement (S : Set (FormJet H ι)) : Prop :=
  TestLinearityStatement S → ScalarInjectiveStatement (closure S) →
    IsClosedForm (closure S) kinetic

omit [CompleteSpace H] in
theorem kineticClosedTransfer (S : Set (FormJet H ι)) : KineticClosedTransferStatement S := by
  rintro ⟨Q, hQ⟩ hi
  refine ⟨isClosed_closure, ⟨Q.topologicalClosure, ?_⟩, hi, 1, 1, 1,
    zero_lt_one, zero_lt_one, ?_⟩
  · change closure (Q : Set _) = closure S
    rw [hQ]
  · intro u _
    have hn := jetNorm (H := H) (ι := ι) u
    simp only [one_mul]
    constructor
    · exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    · constructor <;> linarith

def FormPairLaws (D : Set (FormJet H ι))
    (b : FormJet H ι → FormJet H ι → ℂ) (q : FormJet H ι → ℝ) : Prop :=
  (∀ u ∈ D, b u u = (q u : ℂ)) ∧
  (∀ u ∈ D, ∀ v ∈ D, b u v = star (b v u)) ∧
  (∀ u ∈ D, ∀ v ∈ D, ∀ w ∈ D, b u (v + w) = b u v + b u w) ∧
  (∀ c : ℂ, ∀ u ∈ D, ∀ v ∈ D, b u (c • v) = c * b u v)

def HasCompactFormEmbedding (D : Set (FormJet H ι)) : Prop :=
  ∃ Q : Submodule ℂ (FormJet H ι), (Q : Set _) = D ∧
    IsCompactOperator ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => H) none).comp Q.subtypeL)

def NonnegativeWeakOperatorStatement (D : Set (FormJet H ι))
    (b : FormJet H ι → FormJet H ι → ℂ) : Prop :=
  ∀ z ∈ weakGraph D b, 0 ≤ (inner ℂ (z.1 : H) (z.2 : H)).re

omit [CompleteSpace H] [Fintype ι] in
theorem nonnegativeWeakOperator (D : Set (FormJet H ι))
    (b : FormJet H ι → FormJet H ι → ℂ) (q : FormJet H ι → ℝ)
    (hb : FormPairLaws D b q) (hq : ∀ u ∈ D, 0 ≤ q u) :
    NonnegativeWeakOperatorStatement D b := by
  rintro z ⟨u, hu, hs, h⟩
  have he := h u hu
  rw [hs, hb.1 u hu] at he
  have hre := congrArg Complex.re he
  simpa only [Complex.ofReal_re] using hre ▸ hq u hu
end General

def TorusGeometryStatement : Prop :=
  ∀ N L a, IsOpen (torusAllowed N L a) ∧
    ∀ σ : Equiv.Perm (Fin N), ∀ X,
      X ∈ torusAllowed N L a ↔ torusPermute σ X ∈ torusAllowed N L a

def ContainerGeometryStatement : Prop :=
  ∀ N U a, IsOpen U → IsOpen (containerAllowed N U a) ∧
    ∀ σ : Equiv.Perm (Fin N), ∀ X,
      X ∈ containerAllowed N U a ↔ ambientPermute σ X ∈ containerAllowed N U a

def TorusTestLinearityStatement : Prop :=
  ∀ N L a, TestLinearityStatement (torusSmoothJets N L a)

def ContainerTestLinearityStatement : Prop :=
  ∀ N U a, TestLinearityStatement (containerSmoothJets N U a)

def TorusScalarInjectiveStatement : Prop :=
  ∀ N L a, ScalarInjectiveStatement (torusFormDomain N L a)

def ContainerScalarInjectiveStatement : Prop :=
  ∀ N U a, ScalarInjectiveStatement (containerFormDomain N U a)

def TorusCarrierDensityStatement : Prop :=
  ∀ N L a, IsOpen (torusAllowed N L a) →
    (torusSpace N L a : Set (TorusL2 N L)) = torusPhysical N L a

def ContainerCarrierDensityStatement : Prop :=
  ∀ N U a, IsOpen U →
    (containerSpace N U a : Set (ContainerL2 N)) = containerPhysical N U a

def TorusInfiniteDimensionStatement : Prop :=
  ∀ N, 0 < N → ∀ L a, 0 < a → (torusAllowed N L a).Nonempty →
    InfiniteFormDimensionStatement (torusFormDomain N L a)

def ContainerInfiniteDimensionStatement : Prop :=
  ∀ N, 0 < N → ∀ U a, IsOpen U → 0 < a → (containerAllowed N U a).Nonempty →
    InfiniteFormDimensionStatement (containerFormDomain N U a)

def TorusTwistComparisonStatement : Prop :=
  ∀ N L (ϑ : R3) (u : TorusJet N L),
    twisted ϑ u ≤ 2 * kinetic u + 2 * (N : ℝ) * ‖ϑ‖ ^ 2 / L.val ^ 2 * ‖scalar u‖ ^ 2 ∧
    kinetic u ≤ 2 * twisted ϑ u + 2 * (N : ℝ) * ‖ϑ‖ ^ 2 / L.val ^ 2 * ‖scalar u‖ ^ 2

def TorusFormPairStatement : Prop :=
  ∀ N L a ϑ, FormPairLaws (torusFormDomain N L a) (twistedPair ϑ) (twisted ϑ)

def TorusClosedTwistTransferStatement : Prop :=
  TorusTwistComparisonStatement → ∀ N L a,
    IsClosedForm (torusFormDomain N L a) kinetic →
      ∀ ϑ, IsClosedForm (torusFormDomain N L a) (twisted ϑ)

def ContainerGradientSupportStatement : Prop :=
  ∀ N U a u, u ∈ containerFormDomain N U a → ∀ p,
    ∀ᵐ X ∂ambientLaw N, X ∉ containerAllowed N U a → gradient u p X = 0

def ContainerAngularIntegrabilityStatement : Prop :=
  ∀ N U a, Bornology.IsBounded U →
    ∀ n center u v, u ∈ containerFormDomain N U a → v ∈ containerFormDomain N U a →
      Integrable (angularIntegrand n center v u) (ambientLaw N)

def ContainerAngularSymmetryStatement : Prop :=
  ∀ N U a, IsOpen U → Bornology.IsBounded U →
    ∀ n center u v, u ∈ containerFormDomain N U a → v ∈ containerFormDomain N U a →
      angularPair n center v u = star (angularPair n center u v)

def ContainerAngularBoundStatement : Prop :=
  ∀ N U a n center R,
    0 ≤ R → ‖n‖ = 1 → (∀ x ∈ U, ‖x - center‖ ≤ R) →
    ∀ u ∈ containerFormDomain N U a, ∀ ε : ℝ, 0 < ε →
      |(angularPair n center u u).re| ≤
        ε * kinetic u + (N : ℝ) * R ^ 2 / (4 * ε) * ‖scalar u‖ ^ 2

def ContainerRotatingPairStatement : Prop :=
  ∀ N U a, IsOpen U → Bornology.IsBounded U → ∀ n center ω,
      FormPairLaws (containerFormDomain N U a) (rotatingPair n center ω) (rotating n center ω)

def ContainerClosedRotationTransferStatement : Prop :=
  ContainerAngularBoundStatement → ∀ N U a, IsOpen U → Bornology.IsBounded U →
    IsClosedForm (containerFormDomain N U a) kinetic →
    ∀ n center, ‖n‖ = 1 → ∀ ω,
      IsClosedForm (containerFormDomain N U a) (rotating n center ω)

def TorusCompactEmbeddingStatement : Prop :=
  ∀ N L a, 0 < a → HasCompactFormEmbedding (torusFormDomain N L a)

def cube (R : ℝ) : Set R3 := {x | ∀ c : Fin 3, |x c| < R}

def ContainingCubeStatement : Prop :=
  ∀ U : Set R3, Bornology.IsBounded U → ∃ R : ℝ, 0 < R ∧ U ⊆ cube R

def ContainerDomainMonotonicityStatement : Prop :=
  ∀ N U V a, U ⊆ V → containerFormDomain N U a ⊆ containerFormDomain N V a

def CubeCompactEmbeddingStatement : Prop :=
  ∀ N R a, 0 < R → HasCompactFormEmbedding (containerFormDomain N (cube R) a)

section General
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

def CompactEmbeddingRestrictionStatement : Prop :=
  ∀ D E : Set (FormJet H ι),
    TestLinearityStatement D → IsClosed D → D ⊆ E →
    HasCompactFormEmbedding E → HasCompactFormEmbedding D
end General

end SFLean.Full.Operators
