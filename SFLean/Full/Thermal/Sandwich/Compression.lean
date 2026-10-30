module

public import SFLean.Full.Thermal.Sandwich.Definitions
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

/-! Positive compact compressions, including real powers below one. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace SFLean.Full.Thermal.Sandwich

variable {H F I J : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def compression (U : H →ₗᵢ[ℂ] F) (T : F →L[ℂ] F) : H →L[ℂ] H :=
  U.toContinuousLinearMap.adjoint.comp (T.comp U.toContinuousLinearMap)

def ResolutionExistenceStatement (_a : HilbertBasis I ℂ H) : Prop :=
  ∀ T : H →L[ℂ] H, T.IsPositive → IsCompactOperator T →
    ∃ (v : ℕ → H) (x : ℕ → ℝ), Resolution T v x

def CompactDiagonalizationStatement (_a : HilbertBasis I ℂ H) : Prop :=
  ∀ T : H →L[ℂ] H, T.IsPositive → IsCompactOperator T →
    ∃ (b : HilbertBasis I ℂ H) (x : I → ℝ), Spectral b T x ∧
      ∀ r : ℝ, 0 < r → {i | r ≤ x i}.Finite

def OrderedResolutionStatement (_a : HilbertBasis I ℂ H) : Prop :=
  ∀ (T : H →L[ℂ] H) (b : HilbertBasis I ℂ H) (x : I → ℝ),
    Spectral b T x → (∀ r : ℝ, 0 < r → {i | r ≤ x i}.Finite) →
      ∃ (v : ℕ → H) (y : ℕ → ℝ), Resolution T v y

def ResolutionPowerTraceStatement (a : HilbertBasis I ℂ H) : Prop :=
  ∀ (T : H →L[ℂ] H) (v : ℕ → H) (x : ℕ → ℝ),
    T.IsPositive → Resolution T v x → ∀ q : ℝ, 0 < q →
      (FinitePowerTrace a T q ↔ Summable (fun i => (x i) ^ q)) ∧
      (FinitePowerTrace a T q → powerTrace a T q = ∑' i, (x i) ^ q)

def CompressionPositiveCompactStatement (H F : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] : Prop :=
  ∀ (T : F →L[ℂ] F) (U : H →ₗᵢ[ℂ] F), T.IsPositive → IsCompactOperator T →
    (compression U T).IsPositive ∧ IsCompactOperator (compression U T)

def CompressionMinmaxStatement (H F : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] : Prop :=
  ∀ (T : F →L[ℂ] F) (U : H →ₗᵢ[ℂ] F), T.IsPositive → IsCompactOperator T →
    ∀ (v : ℕ → F) (x : ℕ → ℝ) (w : ℕ → H) (y : ℕ → ℝ),
      Resolution T v x → Resolution (compression U T) w y → ∀ i, y i ≤ x i

def CompressionPowerTraceStatement (a : HilbertBasis I ℂ H) (b : HilbertBasis J ℂ F) : Prop :=
  ∀ (T : F →L[ℂ] F) (U : H →ₗᵢ[ℂ] F), T.IsPositive → IsCompactOperator T →
    ∀ q : ℝ, 0 < q → FinitePowerTrace b T q →
      FinitePowerTrace a (compression U T) q ∧
        powerTrace a (compression U T) q ≤ powerTrace b T q

def NormalizedCompressionIdentityStatement (H F : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] : Prop :=
  ∀ (A B : F →L[ℂ] F) (V : H →L[ℂ] F) (U : H →ₗᵢ[ℂ] F),
    (multiplier A 1).IsSymmetric → V = (multiplier A 1).comp U.toContinuousLinearMap →
      V.adjoint.comp (B.comp V) = compression U (multiplier A 1 * B * multiplier A 1)

omit [CompleteSpace H] in
theorem resolutionExistence (a : HilbertBasis I ℂ H)
    (hdiagonal : CompactDiagonalizationStatement a) (horder : OrderedResolutionStatement a) :
    ResolutionExistenceStatement a := by
  intro T hT hK
  obtain ⟨b, x, hspectral, hfinite⟩ := hdiagonal T hT hK
  exact horder T b x hspectral hfinite

theorem compressionPowerTrace (a : HilbertBasis I ℂ H) (b : HilbertBasis J ℂ F)
    (hresH : ResolutionExistenceStatement a) (hresF : ResolutionExistenceStatement b)
    (hpowerH : ResolutionPowerTraceStatement a) (hpowerF : ResolutionPowerTraceStatement b)
    (hpositive : CompressionPositiveCompactStatement H F)
    (hminmax : CompressionMinmaxStatement H F) : CompressionPowerTraceStatement a b := by
  intro T U hT hK q hq hfinite
  obtain ⟨hC, hCK⟩ := hpositive T U hT hK
  obtain ⟨v, x, hx⟩ := hresF T hT hK
  obtain ⟨w, y, hy⟩ := hresH (compression U T) hC hCK
  have hpF := hpowerF T v x hT hx q hq
  have hpH := hpowerH (compression U T) w y hC hy q hq
  have hsx := hpF.1.mp hfinite
  have hle : ∀ i, (y i) ^ q ≤ (x i) ^ q := fun i =>
    Real.rpow_le_rpow (hy.2.1 i) (hminmax T U hT hK v x w y hx hy i) hq.le
  have hsy : Summable (fun i => (y i) ^ q) :=
    Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (hy.2.1 i) q) hle hsx
  have hfC := hpH.1.mpr hsy
  refine ⟨hfC, ?_⟩
  rw [hpH.2 hfC, hpF.2 hfinite]
  exact Summable.tsum_le_tsum hle hsy hsx

end SFLean.Full.Thermal.Sandwich
