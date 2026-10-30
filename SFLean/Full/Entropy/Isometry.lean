module

public import SFLean.Full.Entropy.Spectra
public import SFLean.Full.Entropy.Vendor.TraceSpectral

@[expose] public section

namespace SFLean.Full.Entropy
noncomputable section
open scoped BigOperators Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {I J : Type*}

def isometricImage (V : E →ₗᵢ[ℂ] F) (T : E →L[ℂ] E) : F →L[ℂ] F :=
  V.toContinuousLinearMap ∘L T ∘L V.toContinuousLinearMap.adjoint

/-- Basis independence, including finiteness, for the ordinary positive-operator entropy. -/
def EntropyBasisIndependenceStatement (a : HilbertBasis I ℂ E) (b : HilbertBasis J ℂ E) : Prop :=
  ∀ T : E →L[ℂ] E, Density a T → FiniteEntropy a T →
    Density b T ∧ FiniteEntropy b T ∧ entropy b T = entropy a T

theorem entropy_basis_independence (a : HilbertBasis I ℂ E) (b : HilbertBasis J ℂ E) :
    EntropyBasisIndependenceStatement a b := by
  intro T hT hS
  have ht := Vendor.QuantumTrace.hasSum_trace_basis a b hT.1 hT.2
  have hp := Vendor.QuantumTrace.entropyOperator_positive hT.1
    (Vendor.QuantumTrace.norm_le_trace a hT.1 hT.2)
  have hs : HasSum (diagonal b (entropyOp T)) (entropy a T) :=
    Vendor.QuantumTrace.hasSum_trace_basis a b hp hS.hasSum
  exact ⟨⟨hT.1,ht⟩,hs.summable,hs.tsum_eq⟩

/-- The converse direction needed to establish entropy finiteness after an embedding. -/
def SpectralEntropyReconstructionStatement (a : HilbertBasis I ℂ E) : Prop :=
  ∀ (T : E →L[ℂ] E) (v : ℕ → E) (p : ℕ → ℝ), Density a T →
    SpectralResolution T v p → Summable (fun i => Real.negMulLog (p i)) →
    FiniteEntropy a T ∧ entropy a T = ∑' i, Real.negMulLog (p i)

/-- A genuine isometry preserves positivity and the finite trace one normalization. -/
def IsometryDensityStatement (a : HilbertBasis I ℂ E) (b : HilbertBasis J ℂ F) : Prop :=
  ∀ (V : E →ₗᵢ[ℂ] F) (T : E →L[ℂ] E), Density a T → Density b (isometricImage V T)

/-- [BEC] spatial:50–55 and :312–343: entropy under a non-surjective isometry. -/
def IsometryEntropyStatement (a : HilbertBasis I ℂ E) (b : HilbertBasis J ℂ F) : Prop :=
  ∀ (V : E →ₗᵢ[ℂ] F) (T : E →L[ℂ] E), Density a T → FiniteEntropy a T →
    Density b (isometricImage V T) ∧ FiniteEntropy b (isometricImage V T) ∧
      entropy b (isometricImage V T) = entropy a T

/-- Nonzero spectra of the two positive products, with zero vectors in unused slots. -/
def BBStarResolutionStatement : Prop :=
  ∀ (B : E →L[ℂ] F) (v : ℕ → E) (p : ℕ → ℝ),
    SpectralResolution (B.adjoint ∘L B) v p →
      ∃ w, SpectralResolution (B ∘L B.adjoint) w p

/-- [BEC] spatial:97–102: equality of the two entropies in diagonal tilting. -/
def BBStarEntropyStatement (a : HilbertBasis I ℂ E) (b : HilbertBasis J ℂ F) : Prop :=
  ∀ B : E →L[ℂ] F, Density a (B.adjoint ∘L B) → Density b (B ∘L B.adjoint) →
    FiniteEntropy a (B.adjoint ∘L B) →
      FiniteEntropy b (B ∘L B.adjoint) ∧
        entropy b (B ∘L B.adjoint) = entropy a (B.adjoint ∘L B)

theorem isometry_resolution (V : E →ₗᵢ[ℂ] F) (T : E →L[ℂ] E)
    (v : ℕ → E) (p : ℕ → ℝ) (h : SpectralResolution T v p) :
    SpectralResolution (isometricImage V T) (fun i => V (v i)) p := by
  refine ⟨h.1, h.2.1, ?_, ?_, ?_⟩
  · intro i
    simpa only [V.norm_map] using h.2.2.1 i
  · intro i j hij
    simpa only [V.inner_map_map] using h.2.2.2.1 i j hij
  · intro x
    have hh := V.toContinuousLinearMap.hasSum (h.2.2.2.2 (V.toContinuousLinearMap.adjoint x))
    convert hh using 1
    · funext i
      simp only [map_smul, ContinuousLinearMap.adjoint_inner_right,
        LinearIsometry.coe_toContinuousLinearMap]
    · rfl

theorem isometry_entropy (a : HilbertBasis I ℂ E) (b : HilbertBasis J ℂ F)
    (hres : PositiveSpectralResolutionStatement a) (htrace : SpectralEntropyTraceStatement a)
    (hstate : IsometryDensityStatement a b) (hrecon : SpectralEntropyReconstructionStatement b) :
    IsometryEntropyStatement a b := by
  intro V T hT hS
  obtain ⟨v,p,hp⟩ := hres T hT
  have hs := (htrace T hT hS v p hp).2
  have hV := hstate V T hT
  obtain ⟨hfin,heq⟩ := hrecon _ _ _ hV (isometry_resolution V T v p hp) hs.summable
  exact ⟨hV, hfin, heq.trans hs.tsum_eq⟩

theorem bbStar_entropy (a : HilbertBasis I ℂ E) (b : HilbertBasis J ℂ F)
    (hres : PositiveSpectralResolutionStatement a) (htrace : SpectralEntropyTraceStatement a)
    (htransfer : BBStarResolutionStatement (E := E) (F := F))
    (hrecon : SpectralEntropyReconstructionStatement b) : BBStarEntropyStatement a b := by
  intro B hB hB' hS
  obtain ⟨v,p,hp⟩ := hres _ hB
  obtain ⟨w,hw⟩ := htransfer B v p hp
  have hs := (htrace _ hB hS v p hp).2
  obtain ⟨hfin,heq⟩ := hrecon _ w p hB' hw hs.summable
  exact ⟨hfin, heq.trans hs.tsum_eq⟩

end
end SFLean.Full.Entropy
