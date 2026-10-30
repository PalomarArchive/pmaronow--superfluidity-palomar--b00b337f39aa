module

public import SFLean.Full.Operators.GibbsAssembly

@[expose] public section

/-! The spectral sum is identified with a heat semigroup and with its positive trace. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Operators

section General
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

def HeatBasisIndependenceStatement : Prop :=
  ∀ (D : Set (FormJet H ι)) q b u, IsMinmaxEigenfamily D q b u →
    ∀ t, 0 < t → heatSum scalar D q t ≠ ⊤ →
      heatOperator D q b t = ∑' k : ℕ,
        (Real.exp (-t * (minmax scalar D q k).toReal) : ℂ) •
          InnerProductSpace.rankOne ℂ (scalar (u k)) (scalar (u k))

def HeatTraceBasisStatement : Prop :=
  ∀ (D : Set (FormJet H ι)) q b, (∃ u, IsMinmaxEigenfamily D q b u) →
    ∀ t, 0 < t → heatSum scalar D q t ≠ ⊤ →
      ∀ (I : Type) (e : HilbertBasis I ℂ (physicalSpace D)),
        HasSum (fun i => (inner ℂ (e i : H) (heatOperator D q b t (e i : H))).re)
          (heatSum scalar D q t).toReal

def HeatSemigroupStatement : Prop :=
  ∀ (D : Set (FormJet H ι)) q b, (∃ u, IsMinmaxEigenfamily D q b u) →
    (∀ t : ℝ, 0 < t → heatSum scalar D q t ≠ ⊤) →
    (∀ s t : ℝ, 0 < s → 0 < t →
      heatOperator D q b (s + t) = (heatOperator D q b s).comp (heatOperator D q b t)) ∧
    ∀ f : physicalSpace D,
      Tendsto (fun t : ℝ => heatOperator D q b t (f : H)) (𝓝[>] 0) (𝓝 (f : H))

def IsPhysicalHeat (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ)
    (b : FormJet H ι → FormJet H ι → ℂ) : Prop :=
  (∀ s t : ℝ, 0 < s → 0 < t →
    heatOperator D q b (s + t) = (heatOperator D q b s).comp (heatOperator D q b t)) ∧
  (∀ f : physicalSpace D,
    Tendsto (fun t : ℝ => heatOperator D q b t (f : H)) (𝓝[>] 0) (𝓝 (f : H))) ∧
  (∀ f : physicalSpace D, ∀ t : ℝ, 0 < t → ∃ g : physicalSpace D,
    HasDerivAt (fun s => heatOperator D q b s (f : H)) (g : H) t ∧
    ∃ h : physicalSpace D, (h : H) = heatOperator D q b t (f : H) ∧
      (h, -g) ∈ weakGraph D b) ∧
  ∀ t : ℝ, 0 < t → ∀ (I : Type) (e : HilbertBasis I ℂ (physicalSpace D)),
    HasSum (fun i => (inner ℂ (e i : H) (heatOperator D q b t (e i : H))).re)
      (heatSum scalar D q t).toReal

def PhysicalHeatAssemblyStatement : Prop :=
  ∀ (D : Set (FormJet H ι)) q b, IsClosedForm D q → FormPairLaws D b q →
    (∃ u, IsMinmaxEigenfamily D q b u) →
    (∀ t : ℝ, 0 < t → heatSum scalar D q t ≠ ⊤) →
    (∀ m : ℕ, ∀ t : ℝ, 0 < t → weightedHeatSum scalar D q m t ≠ ⊤) →
      IsPhysicalHeat D q b

omit [CompleteSpace H] in
theorem physicalHeatAssembly (hevolution : HeatEvolutionStatement (H := H) (ι := ι))
    (hsemigroup : HeatSemigroupStatement (H := H) (ι := ι))
    (htrace : HeatTraceBasisStatement (H := H) (ι := ι)) :
    PhysicalHeatAssemblyStatement (H := H) (ι := ι) := by
  intro D q b hclosed hpair hu hfinite hweighted
  obtain ⟨hadd, hzero⟩ := hsemigroup D q b hu hfinite
  exact ⟨hadd, hzero, hevolution D q b hclosed hpair hu hweighted,
    fun t ht => htrace D q b hu t ht (hfinite t ht)⟩
end General

def TorusHeatOperatorStatement : Prop :=
  ∀ N, 0 < N → ∀ L a, 0 < a → (torusAllowed N L a).Nonempty → ∀ ϑ,
    IsPhysicalHeat (torusFormDomain N L a) (twisted ϑ) (twistedPair ϑ)

def ContainerHeatOperatorStatement : Prop :=
  ∀ N, 0 < N → ∀ U a, IsOpen U → Bornology.IsBounded U → 0 < a →
    (containerAllowed N U a).Nonempty → ∀ n center, ‖n‖ = 1 → ∀ ω,
      IsPhysicalHeat (containerFormDomain N U a) (rotating n center ω) (rotatingPair n center ω)

theorem torusHeatOperator (hcore : TorusClosedFormsStatement)
    (hspec : TorusMinmaxSpectrumStatement) (hheat : TorusHeatTraceStatement)
    (hassembly : ∀ N L, PhysicalHeatAssemblyStatement (H := TorusL2 N L) (ι := Direction N)) :
    TorusHeatOperatorStatement := by
  intro N hN L a ha hne ϑ
  exact hassembly N L _ _ _ (hcore N L a ϑ).1 (hcore N L a ϑ).2
    (hspec N hN L a ha hne ϑ) (fun t ht => (hheat N hN L a ha hne ϑ t ht).2.1)
    (fun m t ht => (hheat N hN L a ha hne ϑ t ht).2.2 m)

theorem containerHeatOperator (hcore : ContainerClosedFormsStatement)
    (hspec : ContainerMinmaxSpectrumStatement) (hheat : ContainerHeatTraceStatement)
    (hassembly : ∀ N, PhysicalHeatAssemblyStatement (H := ContainerL2 N) (ι := Direction N)) :
    ContainerHeatOperatorStatement := by
  intro N hN U a hopen hb ha hne n center hn ω
  obtain ⟨hc, hp⟩ := (hcore N U a hopen hb).2 n center hn ω
  exact hassembly N _ _ _ hc hp (hspec N hN U a hopen hb ha hne n center hn ω)
    (fun t ht => (hheat N hN U a hopen hb ha hne n center hn ω t ht).2.1)
    (fun m t ht => (hheat N hN U a hopen hb ha hne n center hn ω t ht).2.2 m)

end SFLean.Full.Operators
