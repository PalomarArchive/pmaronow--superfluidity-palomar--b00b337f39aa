module

public import SFLean.Full.Operators.PathInterfaces

@[expose] public section

/-! Assembly from domain leaves through the actual weak operator and its spectrum. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Operators

section General
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

omit [CompleteSpace H] [InnerProductSpace ℂ H] in
theorem kinetic_nonnegative (u : FormJet H ι) : 0 ≤ kinetic u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [CompleteSpace H] in
theorem kineticPairLaws (D : Set (FormJet H ι)) : FormPairLaws D kineticPair kinetic := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u _
    simp [kineticPair, kinetic, inner_self_eq_norm_sq_to_K]
  · intro u _ v _
    simp [kineticPair, inner_conj_symm]
  · intro u _ v _ w _
    simp [kineticPair, gradient, inner_add_right, Finset.sum_add_distrib]
  · intro c u _ v _
    simp [kineticPair, gradient, inner_smul_right, Finset.mul_sum]

omit [CompleteSpace H] in
theorem closedForm_lowerBound (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ)
    (h : IsClosedForm D q) : ∃ c : ℝ, ∀ u ∈ D, c * ‖scalar u‖ ^ 2 ≤ q u := by
  obtain ⟨_, _, _, c, A, B, _, _, hnorm⟩ := h
  refine ⟨-c, ?_⟩
  intro u hu
  have hh := (hnorm u hu).1
  linarith

omit [CompleteSpace H] [Fintype ι] in
theorem eigenfamily_lowerBound (D : Set (FormJet H ι)) q b eigenvalues u c
    (hb : FormPairLaws D b q) (hu : IsEigenfamily D b eigenvalues u)
    (hc : ∀ v ∈ D, c * ‖scalar v‖ ^ 2 ≤ q v) : ∀ k, c ≤ eigenvalues k := by
  obtain ⟨hmem, horth, _, _, heig⟩ := hu
  intro k
  have he := heig k (u k) (hmem k)
  rw [hb.1 (u k) (hmem k), inner_self_eq_norm_sq_to_K, horth.norm_eq_one k] at he
  have hr := congrArg Complex.re he
  have hc' := hc (u k) (hmem k)
  rw [horth.norm_eq_one k] at hc'
  norm_num at hr hc'
  linarith
end General

theorem twisted_nonnegative {N : ℕ} {L : Length} (ϑ : R3) (u : TorusJet N L) :
    0 ≤ twisted ϑ u := Finset.sum_nonneg fun _ _ => sq_nonneg _

def TorusClosedFormsStatement : Prop :=
  ∀ N L a ϑ, IsClosedForm (torusFormDomain N L a) (twisted ϑ) ∧
    FormPairLaws (torusFormDomain N L a) (twistedPair ϑ) (twisted ϑ)

def ContainerClosedFormsStatement : Prop :=
  ∀ N U a, IsOpen U → Bornology.IsBounded U →
    IsClosedForm (containerFormDomain N U a) kinetic ∧
    ∀ n center, ‖n‖ = 1 → ∀ ω,
      IsClosedForm (containerFormDomain N U a) (rotating n center ω) ∧
      FormPairLaws (containerFormDomain N U a) (rotatingPair n center ω) (rotating n center ω)

theorem torusClosedForms
    (hl : TorusTestLinearityStatement) (hi : TorusScalarInjectiveStatement)
    (hc : TorusTwistComparisonStatement) (ht : TorusClosedTwistTransferStatement)
    (hp : TorusFormPairStatement) : TorusClosedFormsStatement := by
  intro N L a ϑ
  have hkin := kineticClosedTransfer (torusSmoothJets N L a) (hl N L a) (hi N L a)
  exact ⟨ht hc N L a hkin ϑ, hp N L a ϑ⟩

theorem containerClosedForms
    (hl : ContainerTestLinearityStatement) (hi : ContainerScalarInjectiveStatement)
    (hb : ContainerAngularBoundStatement) (ht : ContainerClosedRotationTransferStatement)
    (hpair : ContainerRotatingPairStatement) : ContainerClosedFormsStatement := by
  intro N U a hopen hbounded
  have hkin := kineticClosedTransfer (containerSmoothJets N U a) (hl N U a) (hi N U a)
  refine ⟨hkin, ?_⟩
  intro n center hn ω
  exact ⟨ht hb N U a hopen hbounded hkin n center hn ω,
    hpair N U a hopen hbounded n center ω⟩

theorem containerCompactEmbedding
    (hlin : ContainerTestLinearityStatement) (hcube : ContainingCubeStatement)
    (hmono : ContainerDomainMonotonicityStatement) (hcompact : CubeCompactEmbeddingStatement)
    (hrestrict : ∀ N, CompactEmbeddingRestrictionStatement
      (H := ContainerL2 N) (ι := Direction N)) :
    ∀ N U a, Bornology.IsBounded U → HasCompactFormEmbedding (containerFormDomain N U a) := by
  intro N U a hb
  obtain ⟨R, hR, hU⟩ := hcube U hb
  have hl : TestLinearityStatement (containerFormDomain N U a) := by
    obtain ⟨Q, hQ⟩ := hlin N U a
    exact ⟨Q.topologicalClosure, congrArg closure hQ⟩
  exact hrestrict N _ _ hl isClosed_closure (hmono N U (cube R) a hU) (hcompact N R a hR)

def TorusOperatorStatement : Prop :=
  ∀ N L a, 0 < a → ∀ ϑ,
    IsClosedForm (torusFormDomain N L a) (twisted ϑ) ∧
    HasSelfAdjointOperator (torusFormDomain N L a) (twistedPair ϑ) ∧
    NonnegativeWeakOperatorStatement (torusFormDomain N L a) (twistedPair ϑ) ∧
    HasCompactResolvent (torusFormDomain N L a) (twistedPair ϑ)

def ContainerOperatorStatement : Prop :=
  ∀ N U a, IsOpen U → Bornology.IsBounded U → ∀ n center, ‖n‖ = 1 → ∀ ω,
    IsClosedForm (containerFormDomain N U a) (rotating n center ω) ∧
    HasSelfAdjointOperator (containerFormDomain N U a) (rotatingPair n center ω) ∧
    HasCompactResolvent (containerFormDomain N U a) (rotatingPair n center ω) ∧
    ∃ c : ℝ, ∀ u ∈ containerFormDomain N U a, c * ‖scalar u‖ ^ 2 ≤ rotating n center ω u

theorem torusOperator (hcore : TorusClosedFormsStatement)
    (hrep : ∀ N L, FormRepresentationStatement (H := TorusL2 N L) (ι := Direction N))
    (hcompact : TorusCompactEmbeddingStatement) : TorusOperatorStatement := by
  intro N L a ha ϑ
  obtain ⟨hc, hp⟩ := hcore N L a ϑ
  obtain ⟨hA, hK⟩ := hrep N L _ _ _ hc hp
  exact ⟨hc, hA, nonnegativeWeakOperator _ _ _ hp (fun u _ => twisted_nonnegative ϑ u),
    hK (hcompact N L a ha)⟩

theorem containerOperator (hcore : ContainerClosedFormsStatement)
    (hrep : ∀ N, FormRepresentationStatement (H := ContainerL2 N) (ι := Direction N))
    (hcompact : ∀ N U a, Bornology.IsBounded U →
      HasCompactFormEmbedding (containerFormDomain N U a)) : ContainerOperatorStatement := by
  intro N U a hopen hb n center hn ω
  obtain ⟨hc, hp⟩ := (hcore N U a hopen hb).2 n center hn ω
  obtain ⟨hA, hK⟩ := hrep N _ _ _ hc hp
  exact ⟨hc, hA, hK (hcompact N U a hb), closedForm_lowerBound _ _ hc⟩

def TorusMinmaxSpectrumStatement : Prop :=
  ∀ N, 0 < N → ∀ L a, 0 < a → (torusAllowed N L a).Nonempty →
    ∀ ϑ, ∃ u, IsMinmaxEigenfamily (torusFormDomain N L a) (twisted ϑ) (twistedPair ϑ) u

def ContainerMinmaxSpectrumStatement : Prop :=
  ∀ N, 0 < N → ∀ U a, IsOpen U → Bornology.IsBounded U → 0 < a →
    (containerAllowed N U a).Nonempty → ∀ n center, ‖n‖ = 1 → ∀ ω,
      ∃ u, IsMinmaxEigenfamily (containerFormDomain N U a)
        (rotating n center ω) (rotatingPair n center ω) u

theorem torusMinmaxSpectrum (hcore : TorusClosedFormsStatement)
    (hcompact : TorusCompactEmbeddingStatement) (hinf : TorusInfiniteDimensionStatement)
    (hspec : ∀ N L, MinmaxSpectrumStatement (H := TorusL2 N L) (ι := Direction N)) :
    TorusMinmaxSpectrumStatement := by
  intro N hN L a ha hne ϑ
  exact hspec N L _ _ _ (hcore N L a ϑ).1 (hcore N L a ϑ).2
    (hcompact N L a ha) (hinf N hN L a ha hne)

theorem containerMinmaxSpectrum (hcore : ContainerClosedFormsStatement)
    (hcompact : ∀ N U a, Bornology.IsBounded U →
      HasCompactFormEmbedding (containerFormDomain N U a))
    (hinf : ContainerInfiniteDimensionStatement)
    (hspec : ∀ N, MinmaxSpectrumStatement (H := ContainerL2 N) (ι := Direction N)) :
    ContainerMinmaxSpectrumStatement := by
  intro N hN U a hopen hb ha hne n center hn ω
  obtain ⟨hc, hp⟩ := (hcore N U a hopen hb).2 n center hn ω
  exact hspec N _ _ _ hc hp (hcompact N U a hb) (hinf N hN U a hopen ha hne)

end SFLean.Full.Operators
