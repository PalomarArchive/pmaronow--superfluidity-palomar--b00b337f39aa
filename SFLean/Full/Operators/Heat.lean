module

public import SFLean.Full.Operators.Representation

@[expose] public section

/-! Quantitative heat comparison is independent of mere compactness. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Operators

section General
variable {J H : Type*} [NormedAddCommGroup J] [NormedSpace ℂ J]
  [NormedAddCommGroup H]

def MinmaxAffineComparisonStatement : Prop :=
  ∀ (s : J → H) (D : Set J) (q p : J → ℝ) α β,
    0 < α → (∀ u ∈ D, α * p u + β * ‖s u‖ ^ 2 ≤ q u) →
      ∀ k, (α : EReal) * minmax s D p k + (β : EReal) ≤ minmax s D q k

def MinmaxDomainComparisonStatement : Prop :=
  ∀ (s : J → H) (D E : Set J) (q : J → ℝ), D ⊆ E →
    ∀ k, minmax s E q k ≤ minmax s D q k

def MinmaxLowerBoundStatement : Prop :=
  ∀ (s : J → H) (D : Set J) (q : J → ℝ) c,
    (∀ E : Submodule ℂ J, (E : Set J) ⊆ D → 0 < Module.finrank ℂ E →
      ∃ u ∈ E, ‖s u‖ = 1) →
    (∀ u ∈ D, c * ‖s u‖ ^ 2 ≤ q u) →
    ∀ k, (c : EReal) ≤ minmax s D q k

def PositiveHeatStatement : Prop :=
  ∀ (s : J → H) (D : Set J) (q : J → ℝ), finiteLevels s D q →
    ∀ t : ℝ, 0 < heatSum s D q t

def WeightedHeatFinitenessStatement : Prop :=
  ∀ (s : J → H) (D : Set J) (q : J → ℝ), finiteLevels s D q →
    (∃ c : ℝ, ∀ k, c ≤ (minmax s D q k).toReal) →
    (∀ t : ℝ, 0 < t → heatSum s D q t ≠ ⊤) →
    ∀ m : ℕ, ∀ t : ℝ, 0 < t → weightedHeatSum s D q m t ≠ ⊤
end General

def PolynomialExponentialBoundStatement : Prop :=
  ∀ m : ℕ, ∀ t : ℝ, 0 < t → ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, 0 ≤ x → x ^ m * Real.exp (-t * x) ≤ C * Real.exp (-(t / 2) * x)

def freeTorusEnergy (N : ℕ) (L : Length) (k : Direction N → ℤ) : ℝ :=
  (2 * Real.pi / L.val) ^ 2 * ∑ p, (k p : ℝ) ^ 2

def freeCubeEnergy (N : ℕ) (R : ℝ) (k : Direction N → ℕ) : ℝ :=
  (Real.pi / (2 * R)) ^ 2 * ∑ p, ((k p : ℝ) + 1) ^ 2

def freeTorusHeat (N : ℕ) (L : Length) (t : ℝ) : ℝ≥0∞ :=
  ∑' k : Direction N → ℤ, ENNReal.ofReal (Real.exp (-t * freeTorusEnergy N L k))

def freeCubeHeat (N : ℕ) (R t : ℝ) : ℝ≥0∞ :=
  ∑' k : Direction N → ℕ, ENNReal.ofReal (Real.exp (-t * freeCubeEnergy N R k))

def FreeTorusEnumerationStatement : Prop :=
  ∀ N, 0 < N → ∀ L, ∃ e : ℕ ≃ (Direction N → ℤ),
    Monotone (fun k => freeTorusEnergy N L (e k))

def FreeCubeEnumerationStatement : Prop :=
  ∀ N, 0 < N → ∀ R : ℝ, 0 < R → ∃ e : ℕ ≃ (Direction N → ℕ),
    Monotone (fun k => freeCubeEnergy N R (e k))

def TorusFreeLevelComparisonStatement : Prop :=
  ∀ N, 0 < N → ∀ L a (e : ℕ ≃ (Direction N → ℤ)),
    Monotone (fun k => freeTorusEnergy N L (e k)) →
    ∀ k, (freeTorusEnergy N L (e k) : EReal) ≤
      minmax scalar (torusFormDomain N L a) kinetic k

def CubeFreeLevelComparisonStatement : Prop :=
  ∀ N, 0 < N → ∀ R a, 0 < R → ∀ e : ℕ ≃ (Direction N → ℕ),
    Monotone (fun k => freeCubeEnergy N R (e k)) →
    ∀ k, (freeCubeEnergy N R (e k) : EReal) ≤
      minmax scalar (containerFormDomain N (cube R) a) kinetic k

def GaussianLatticeHeatStatement : Prop :=
  (∀ N L t, 0 < t → freeTorusHeat N L t ≠ ⊤) ∧
  (∀ N R t, 0 < R → 0 < t → freeCubeHeat N R t ≠ ⊤)

def TorusHeatMajorantStatement : Prop :=
  FreeTorusEnumerationStatement → TorusFreeLevelComparisonStatement →
    ∀ N, 0 < N → ∀ L a t, 0 < t →
      heatSum scalar (torusFormDomain N L a) kinetic t ≤ freeTorusHeat N L t

def ContainerHeatMajorantStatement : Prop :=
  FreeCubeEnumerationStatement → CubeFreeLevelComparisonStatement →
    ContainerDomainMonotonicityStatement →
    ∀ N, 0 < N → ∀ U a R t, 0 < R → U ⊆ cube R → 0 < t →
      heatSum scalar (containerFormDomain N U a) kinetic t ≤ freeCubeHeat N R t

def TorusTwistedHeatComparisonStatement : Prop :=
  TorusTwistComparisonStatement → ∀ N L a ϑ t, 0 < t →
    heatSum scalar (torusFormDomain N L a) (twisted ϑ) t ≤
      ENNReal.ofReal (Real.exp (t * (N : ℝ) * ‖ϑ‖ ^ 2 / L.val ^ 2)) *
        heatSum scalar (torusFormDomain N L a) kinetic (t / 2)

def ContainerRotatingHeatComparisonStatement : Prop :=
  ContainerAngularBoundStatement → ∀ N U a n center R ω t,
    0 ≤ R → ‖n‖ = 1 → (∀ x ∈ U, ‖x - center‖ ≤ R) → 0 < t →
    heatSum scalar (containerFormDomain N U a) (rotating n center ω) t ≤
      ENNReal.ofReal (Real.exp (t * ω ^ 2 * (N : ℝ) * R ^ 2 / 2)) *
        heatSum scalar (containerFormDomain N U a) kinetic (t / 2)

def TorusHeatTraceStatement : Prop :=
  ∀ N, 0 < N → ∀ L a, 0 < a → (torusAllowed N L a).Nonempty →
    ∀ ϑ t, 0 < t →
      0 < heatSum scalar (torusFormDomain N L a) (twisted ϑ) t ∧
      heatSum scalar (torusFormDomain N L a) (twisted ϑ) t ≠ ⊤ ∧
      ∀ m : ℕ, weightedHeatSum scalar (torusFormDomain N L a) (twisted ϑ) m t ≠ ⊤

def ContainerHeatTraceStatement : Prop :=
  ∀ N, 0 < N → ∀ U a, IsOpen U → Bornology.IsBounded U → 0 < a →
    (containerAllowed N U a).Nonempty → ∀ n center, ‖n‖ = 1 → ∀ ω t, 0 < t →
      0 < heatSum scalar (containerFormDomain N U a) (rotating n center ω) t ∧
      heatSum scalar (containerFormDomain N U a) (rotating n center ω) t ≠ ⊤ ∧
      ∀ m : ℕ,
        weightedHeatSum scalar (containerFormDomain N U a) (rotating n center ω) m t ≠ ⊤

section General
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

def SpectralWeightSummabilityStatement : Prop :=
  ∀ (D : Set (FormJet H ι)) q T, finiteLevels scalar D q →
    partition scalar D q T ≠ ⊤ →
    Summable (spectralWeight D q T) ∧
      (∑' k, spectralWeight D q T k) = (partition scalar D q T).toReal

def HeatRankOneSummabilityStatement : Prop :=
  ∀ (D : Set (FormJet H ι)) q b, (∃ u, IsMinmaxEigenfamily D q b u) →
    ∀ t, 0 < t → heatSum scalar D q t ≠ ⊤ →
      Summable (fun k : ℕ =>
        (Real.exp (-t * (minmax scalar D q k).toReal) : ℂ) •
          InnerProductSpace.rankOne ℂ (scalar (spectralJets D q b k))
            (scalar (spectralJets D q b k)))

def HeatSpectralActionStatement : Prop :=
  HeatRankOneSummabilityStatement (H := H) (ι := ι) →
    ∀ (D : Set (FormJet H ι)) q b, (∃ u, IsMinmaxEigenfamily D q b u) →
    ∀ t, 0 < t → heatSum scalar D q t ≠ ⊤ → ∀ k,
      heatOperator D q b t (scalar (spectralJets D q b k)) =
        (Real.exp (-t * (minmax scalar D q k).toReal) : ℂ) •
          scalar (spectralJets D q b k)

def HeatEvolutionStatement : Prop :=
  ∀ (D : Set (FormJet H ι)) q b, IsClosedForm D q → FormPairLaws D b q →
    (∃ u, IsMinmaxEigenfamily D q b u) →
    (∀ m : ℕ, ∀ t : ℝ, 0 < t → weightedHeatSum scalar D q m t ≠ ⊤) →
    ∀ f : physicalSpace D, ∀ t : ℝ, 0 < t →
      ∃ g : physicalSpace D,
        HasDerivAt (fun s => heatOperator D q b s (f : H)) (g : H) t ∧
        ∃ h : physicalSpace D, (h : H) = heatOperator D q b t (f : H) ∧
          (h, -g) ∈ weakGraph D b
end General

end SFLean.Full.Operators
