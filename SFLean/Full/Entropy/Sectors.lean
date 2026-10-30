module

public import SFLean.Full.Entropy.Isometry
public import SFLean.Full.Entropy.SSA

@[expose] public section

namespace SFLean.Full.Entropy
noncomputable section
open scoped BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {I : Type*}

def OrthogonalSectors {k : ℕ} (P : Fin k → E →L[ℂ] E) : Prop :=
  (∀ i, (P i).adjoint = P i ∧ P i * P i = P i) ∧
  (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i, P i = 1

def pinch {k : ℕ} (P : Fin k → E →L[ℂ] E) (T : E →L[ℂ] E) : E →L[ℂ] E :=
  ∑ i, P i * T * P i

def uniformWeights (k : ℕ) : Fin k → ℝ := fun _ => (k : ℝ)⁻¹

def sectorWeight {k : ℕ} (a : HilbertBasis I ℂ E) (P : Fin k → E →L[ℂ] E)
    (T : E →L[ℂ] E) (i : Fin k) : ℝ := trace a (P i * T * P i)

def sectorState {k : ℕ} (a : HilbertBasis I ℂ E) (P : Fin k → E →L[ℂ] E)
    (T : E →L[ℂ] E) (i : Fin k) : E →L[ℂ] E :=
  (sectorWeight a P T i)⁻¹ • (P i * T * P i)

/-- Finite-mixture upper entropy bound, including the output's entropy finiteness. -/
def MixtureEntropyUpperStatement (a : HilbertBasis I ℂ E) : Prop :=
  ∀ (k : ℕ) (w : Fin k → ℝ) (T : Fin k → E →L[ℂ] E), ProbabilityWeights w →
    (∀ i, Density a (T i) ∧ FiniteEntropy a (T i)) →
    Density a (mixture w T) ∧ FiniteEntropy a (mixture w T) ∧
      entropy a (mixture w T) ≤ shannon w + ∑ i, w i * entropy a (T i)

/-- Finite-mixture entropy concavity on the stated finite-entropy domain. -/
def MixtureEntropyConcavityStatement (a : HilbertBasis I ℂ E) : Prop :=
  ∀ (k : ℕ) (w : Fin k → ℝ) (T : Fin k → E →L[ℂ] E), ProbabilityWeights w →
    (∀ i, Density a (T i) ∧ FiniteEntropy a (T i)) → FiniteEntropy a (mixture w T) →
    (∑ i, w i * entropy a (T i)) ≤ entropy a (mixture w T)

/-- Finite Fourier averaging represents the actual pinching map. -/
def PinchingPhaseAverageStatement (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] : Prop :=
  ∀ (k : ℕ) (P : Fin k → E →L[ℂ] E), 0 < k → OrthogonalSectors P →
    ∃ U : Fin k → E ≃ₗᵢ[ℂ] E, ∀ T : E →L[ℂ] E,
      pinch P T = mixture (uniformWeights k) (fun i => isometricImage (U i).toLinearIsometry T)

/-- [BEC] spatial:64–71: finite sector pinching increases entropy. -/
def DephasingEntropyStatement (a : HilbertBasis I ℂ E) : Prop :=
  ∀ (k : ℕ) (P : Fin k → E →L[ℂ] E), 0 < k → OrthogonalSectors P →
    ∀ T : E →L[ℂ] E, Density a T → FiniteEntropy a T →
      Density a (pinch P T) ∧ FiniteEntropy a (pinch P T) ∧ entropy a T ≤ entropy a (pinch P T)

/-- Direct-sum entropy identity. Zero-weight conditional states are never used. -/
def SectorEntropyIdentityStatement (a : HilbertBasis I ℂ E) : Prop :=
  ∀ (k : ℕ) (P : Fin k → E →L[ℂ] E), OrthogonalSectors P →
    ∀ T : E →L[ℂ] E, Density a T → FiniteEntropy a (pinch P T) →
    ProbabilityWeights (sectorWeight a P T) ∧
    (∀ i, 0 < sectorWeight a P T i →
      Density a (sectorState a P T i) ∧ FiniteEntropy a (sectorState a P T i)) ∧
    entropy a (pinch P T) = shannon (sectorWeight a P T) +
      ∑ i, if 0 < sectorWeight a P T i then
        sectorWeight a P T i * entropy a (sectorState a P T i) else 0

/-- Quantum part of the color-localization estimate, before the IMS energy identity. -/
def SectorEntropyBoundStatement (a : HilbertBasis I ℂ E) : Prop :=
  ∀ (k : ℕ) (P : Fin k → E →L[ℂ] E), 0 < k → OrthogonalSectors P →
    ∀ T : E →L[ℂ] E, Density a T → FiniteEntropy a T →
    ProbabilityWeights (sectorWeight a P T) ∧
    (∀ i, 0 < sectorWeight a P T i →
      Density a (sectorState a P T i) ∧ FiniteEntropy a (sectorState a P T i)) ∧
    entropy a T ≤ shannon (sectorWeight a P T) +
      ∑ i, if 0 < sectorWeight a P T i then
        sectorWeight a P T i * entropy a (sectorState a P T i) else 0

/-- Ordinary bipartite subadditivity for the marginal relations of Definitions. -/
def SubadditivityStatement (A B : Type*) : Prop :=
  ∀ (T : Operator (A × B)) (L : Operator A) (R : Operator B),
    Density (coordinateBasis _) T → Density (coordinateBasis _) L → Density (coordinateBasis _) R →
    Marginal (Equiv.refl _) T L → Marginal (Equiv.prodComm A B) T R →
    FiniteEntropy (coordinateBasis _) T → FiniteEntropy (coordinateBasis _) L →
    FiniteEntropy (coordinateBasis _) R →
    entropy (coordinateBasis _) T ≤ entropy (coordinateBasis _) L + entropy (coordinateBasis _) R

/-- Reindexing with a one-dimensional middle factor, including its zero entropy. -/
def UnitMiddleTransportStatement (A B : Type*) : Prop :=
  ∀ (T : Operator (A × B)) (L : Operator A) (R : Operator B),
    Density (coordinateBasis _) T → Density (coordinateBasis _) L → Density (coordinateBasis _) R →
    Marginal (Equiv.refl _) T L → Marginal (Equiv.prodComm A B) T R →
    FiniteEntropy (coordinateBasis _) T → FiniteEntropy (coordinateBasis _) L →
    FiniteEntropy (coordinateBasis _) R →
    ∃ s : Triple A Unit B, Compatible s ∧ TripleDensity s ∧ TripleFinite s ∧
      tripleEntropy s 0 = entropy (coordinateBasis _) T ∧ tripleEntropy s 1 = 0 ∧
      tripleEntropy s 2 = entropy (coordinateBasis _) L ∧
      tripleEntropy s 3 = entropy (coordinateBasis _) R

theorem uniform_probability {k : ℕ} (hk : 0 < k) : ProbabilityWeights (uniformWeights k) := by
  refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  simp only [uniformWeights, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast hk.ne')

theorem dephasing_entropy (a : HilbertBasis I ℂ E)
    (hiso : IsometryEntropyStatement a a) (hupper : MixtureEntropyUpperStatement a)
    (hconcave : MixtureEntropyConcavityStatement a)
    (hphase : PinchingPhaseAverageStatement E) : DephasingEntropyStatement a := by
  intro k P hk hP T hT hS
  obtain ⟨U,hU⟩ := hphase k P hk hP
  let R (i : Fin k) := isometricImage (U i).toLinearIsometry T
  have hR (i : Fin k) : Density a (R i) ∧ FiniteEntropy a (R i) :=
    ⟨(hiso _ T hT hS).1, (hiso _ T hT hS).2.1⟩
  have hSE (i : Fin k) : entropy a (R i) = entropy a T := (hiso _ T hT hS).2.2
  have hw := uniform_probability hk
  obtain ⟨hD,hF,hup⟩ := hupper k (uniformWeights k) R hw hR
  have hc := hconcave k (uniformWeights k) R hw hR hF
  have heq : ∑ i, uniformWeights k i * entropy a (R i) = entropy a T := by
    simp_rw [hSE]
    rw [← Finset.sum_mul, hw.2, one_mul]
  rw [heq] at hc
  rw [hU T]
  exact ⟨hD,hF,hc⟩

theorem sector_entropy_bound (a : HilbertBasis I ℂ E)
    (hdephase : DephasingEntropyStatement a) (hsector : SectorEntropyIdentityStatement a) :
    SectorEntropyBoundStatement a := by
  intro k P hk hP T hT hS
  obtain ⟨hD,hF,hle⟩ := hdephase k P hk hP T hT hS
  obtain ⟨hw,hcond,heq⟩ := hsector k P hP T hT hF
  exact ⟨hw,hcond,heq ▸ hle⟩

theorem subadditivity {A B : Type*} (hssa : StrongSubadditivityStatement A Unit B)
    (htransport : UnitMiddleTransportStatement A B) : SubadditivityStatement A B := by
  intro T L R hT hL hR hTL hTR hST hSL hSR
  obtain ⟨s,hc,hd,hf,h0,h1,h2,h3⟩ := htransport T L R hT hL hR hTL hTR hST hSL hSR
  have h := hssa s hc hd hf
  simpa only [h0,h1,h2,h3,add_zero] using h

end
end SFLean.Full.Entropy
