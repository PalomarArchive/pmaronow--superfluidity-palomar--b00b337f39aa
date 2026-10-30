module

public import SFLean.Statements.Normal.FixesV2
public import SFLean.Proofs.Normal.Final
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-!
# Theorem 4.5 with an ordinary cycle-count expectation

Theorem 4.5 (`thm:normal-finite`) in the manuscript. The numerical proof is reused
with explicit cycle-count measurability to obtain an ordinary expectation.

The thermodynamic winding consequence requires N,L → ∞ and a separate
`h11 : Thm11Statement G c0 c1 κT α0`; Theorem 1.1 is not a field of `NormalImports`.
Its consistency witness realizes the four Chapter 3 inputs `basic`, `mgf`, `sym`,
and `pc`, the stiffness hypothesis, and an active scaling regime with nonzero
covariance. That witness alone does not realize the full normal-import bundle.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace SFLean.Normal

/-- Theorem 4.5 (`thm:normal-finite`), V2, from the existing finite proof and explicit
cycle-count regularity. The finite expectation is also its real Bochner integral. -/
theorem thm_normal_finite_v2_final (G : TorusGas) (hI : NormalImports G)
    (hCount : CycleCountMeasurableStatement G) : ThmNormalFiniteStatementV2 G := by
  have hOld := thm_normal_finite_final G hI
  refine ⟨?_, hOld.2⟩
  intro N L a β hStd he hz hγ
  have hBounds := hOld.1 N L a β hStd he hz hγ
  have hm := hCount N L a β hStd
  have hFinite : (∫⁻ ω, (windingCount G N L a β ω : ℝ≥0∞) ∂(G.μ N L a β)) ≠ ⊤ :=
    (lt_of_le_of_lt hBounds.2 ENNReal.ofReal_lt_top).ne
  have hi : Integrable (fun ω => (windingCount G N L a β ω : ℝ)) (G.μ N L a β) := by
    simpa only [ENNReal.toReal_natCast] using integrable_toReal_of_lintegral_ne_top hm hFinite
  have hEq : (∫⁻ ω, (windingCount G N L a β ω : ℝ≥0∞) ∂(G.μ N L a β)) =
      ENNReal.ofReal (∫ ω, (windingCount G N L a β ω : ℝ) ∂(G.μ N L a β)) := by
    simpa only [ENNReal.ofReal_natCast] using
      (ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun ω => Nat.cast_nonneg (windingCount G N L a β ω))).symm
  exact ⟨hm, hi, hEq, hBounds⟩

/-- Theorem 4.5 (`thm:normal-finite`): V2 retains every inequality of the frozen contract. -/
theorem ThmNormalFiniteStatementV2.toV1 {G : TorusGas} (h : ThmNormalFiniteStatementV2 G) :
    ThmNormalFiniteStatement G := by
  refine ⟨?_, h.2⟩
  intro N L a β hStd he hz hγ
  exact (h.1 N L a β hStd he hz hγ).2.2.2

end SFLean.Normal
