module

public import SFLean.W.ENW010.Reconstruction
public import SFLean.W.ENW012.IsometryDensity
public import SFLean.W.ENW023.Upper
public import SFLean.W.ENW024.MixtureConcavity
public import SFLean.W.ENW025.Sectors
public import SFLean.W.ENW026.Pinching
public import SFLean.W.ENW026.UnitMiddle
public import SFLean.W.ENW027.PositiveSpectralResolution
public import SFLean.W.ENW028.SpectralEntropyTrace
public import SFLean.W.BHYP.SSA

@[expose] public section

noncomputable section
open scoped BigOperators Topology

namespace SFLean.Full.W.AFD29
open SFLean.Full.Entropy

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {I K : Type*}

theorem isometryEntropy (a : HilbertBasis I ℂ E) (b : HilbertBasis K ℂ F) :
    IsometryEntropyStatement a b :=
  isometry_entropy a b
    (ENW027.PositiveSpectralResolutionStatement_holds a)
    (ENW028.SpectralEntropyTraceStatement_holds a)
    (ENW012.IsometryDensityStatement_holds a b)
    (ENW010.SpectralEntropyReconstructionStatement_holds b)

/-- Finiteness can be recovered from an isometric image, including unused coordinates. -/
theorem isometryEntropy_reflect (a : HilbertBasis I ℂ E) (b : HilbertBasis K ℂ F)
    (V : E →ₗᵢ[ℂ] F) (T : E →L[ℂ] E) (hT : Density a T)
    (hF : FiniteEntropy b (isometricImage V T)) :
    FiniteEntropy a T ∧ entropy b (isometricImage V T) = entropy a T := by
  obtain ⟨v, p, hp⟩ := ENW027.PositiveSpectralResolutionStatement_holds a T hT
  have hD := ENW012.IsometryDensityStatement_holds a b V T hT
  have hs := (ENW028.SpectralEntropyTraceStatement_holds b
    (isometricImage V T) hD hF (fun i => V (v i)) p
      (isometry_resolution V T v p hp)).2
  obtain ⟨hf, he⟩ := ENW010.SpectralEntropyReconstructionStatement_holds a
    T v p hT hp hs.summable
  exact ⟨hf, hs.tsum_eq.symm.trans he.symm⟩

theorem sectorEntropyBound (a : HilbertBasis I ℂ E) : SectorEntropyBoundStatement a :=
  sector_entropy_bound a
    (dephasing_entropy a (isometryEntropy a a)
      (ENW023.MixtureEntropyUpperStatement_holds a)
      (ENW024.MixtureEntropyConcavityStatement_holds a)
      ENW026.PinchingPhaseAverageStatement_holds)
    (ENW025.SectorEntropyIdentityStatement_holds a)

theorem coordinateSubadditivity : SubadditivityStatement ℕ ℕ :=
  subadditivity (BHYP.StrongSubadditivityStatement_holds ℕ Unit ℕ)
    ENW026.UnitMiddleTransportStatement_holds

/-- A finite orthogonal register followed by actual bipartite partial traces. -/
theorem entropy_le_register_marginals
    (a : HilbertBasis I ℂ E) {k : ℕ} (hk : 0 < k)
    (P : Fin k → E →L[ℂ] E) (hP : OrthogonalSectors P)
    (T : E →L[ℂ] E) (hT : Density a T) (hS : FiniteEntropy a T)
    (w : Fin k → ℝ) (hw : ∀ i, sectorWeight a P T i = w i)
    (Q : Fin k → Operator (ℕ × ℕ)) (L R : Fin k → Operator ℕ)
    (V : Fin k → Hilbert (ℕ × ℕ) →ₗᵢ[ℂ] E)
    (hQ : ∀ i, 0 < w i → Density (coordinateBasis _) (Q i))
    (hV : ∀ i, 0 < w i → sectorState a P T i = isometricImage (V i) (Q i))
    (hL : ∀ i, 0 < w i → Density (coordinateBasis _) (L i) ∧
      FiniteEntropy (coordinateBasis _) (L i))
    (hR : ∀ i, 0 < w i → Density (coordinateBasis _) (R i) ∧
      FiniteEntropy (coordinateBasis _) (R i))
    (hML : ∀ i, 0 < w i → Marginal (Equiv.refl _) (Q i) (L i))
    (hMR : ∀ i, 0 < w i → Marginal (Equiv.prodComm ℕ ℕ) (Q i) (R i)) :
    entropy a T ≤ shannon w +
      ∑ i, w i * (entropy (coordinateBasis _) (L i) +
        entropy (coordinateBasis _) (R i)) := by
  classical
  obtain ⟨hwP, hcond, hbound⟩ := sectorEntropyBound a k P hk hP T hT hS
  have hwe : sectorWeight a P T = w := funext hw
  simp only [hwe] at hwP hcond hbound
  apply hbound.trans
  refine add_le_add le_rfl ?_
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : 0 < w i
  · rw [ite_eq_left hi]
    have him : FiniteEntropy a (isometricImage (V i) (Q i)) := by
      rw [← hV i hi]
      exact (hcond i hi).2
    obtain ⟨hfin, heq⟩ := isometryEntropy_reflect (coordinateBasis _) a
      (V i) (Q i) (hQ i hi) him
    rw [hV i hi, heq]
    exact mul_le_mul_of_nonneg_left
      (coordinateSubadditivity (Q i) (L i) (R i)
        (hQ i hi) (hL i hi).1 (hR i hi).1 (hML i hi) (hMR i hi)
        hfin (hL i hi).2 (hR i hi).2) (hwP.1 i)
  · have hz : w i = 0 := le_antisymm (le_of_not_gt hi) (hwP.1 i)
    simp [hz]

end SFLean.Full.W.AFD29
