module

public import SFLean.Statements.Normal.Ch04

@[expose] public section

/-!
# Measurable cycle-count expectation for Theorem 4.5

Source: Aronow–Lopatto, commit `edaf382`, `03b-normal.tex:133–157`
(`thm:normal-finite`). Target: L4. Layer: Statements.
The separate regularity hypothesis records a property supplied by the paper's path model;
the nine frozen normal imports do not imply it. The finite numerical bounds are unchanged.

In `NormalDomainStatement` and `normal_domain_final`, this unused binder is a positive
natural number. The domain conclusion is independent of it; setting β = 1 removes it.
This discrepancy does not restrict the real β binder of the finite theorem below.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace SFLean.Normal

/-- Theorem 4.5(a) (`thm:normal-finite`): explicit regularity of the paper's cycle count.
Reading: require almost-everywhere measurability under each law at every standard point,
without assuming a measurable cycle map or adding a field to the frozen import bundle.
The audit, item 14, requests "that regularity must be supplied by a new explicit import or
the physical cycle construction." This is that separate, transparent hypothesis. -/
def CycleCountMeasurableStatement (G : TorusGas) : Prop :=
  ∀ (N : ℕ) (L a β : ℝ), Std G N L a β →
    AEMeasurable (fun ω => (windingCount G N L a β ω : ℝ≥0∞)) (G.μ N L a β)

/-- Theorem 4.5(a) (`thm:normal-finite`), V2: ordinary expected count and the same bounds.
Reading: measurability makes the nonnegative integral an expectation, and the finite
majorant gives integrability of the real count. Its Bochner integral is identified by
`ENNReal.ofReal`, so the displayed nonnegative expectation has ordinary real semantics. -/
def ThmNormalFinitePartAStatementV2 (G : TorusGas) : Prop :=
  ∀ (N : ℕ) (L a β : ℝ), Std G N L a β → epsEx N L a < 1 → fug N L a β < 1 →
    1 ≤ gammaStar N L a β * L →
    AEMeasurable (fun ω => (windingCount G N L a β ω : ℝ≥0∞)) (G.μ N L a β) ∧
    Integrable (fun ω => (windingCount G N L a β ω : ℝ)) (G.μ N L a β) ∧
    (∫⁻ ω, (windingCount G N L a β ω : ℝ≥0∞) ∂(G.μ N L a β)) =
      ENNReal.ofReal (∫ ω, (windingCount G N L a β ω : ℝ) ∂(G.μ N L a β)) ∧
    G.μ N L a β {ω | G.W N L a β ω ≠ 0} ≤
      ∫⁻ ω, (windingCount G N L a β ω : ℝ≥0∞) ∂(G.μ N L a β) ∧
    ∫⁻ ω, (windingCount G N L a β ω : ℝ≥0∞) ∂(G.μ N L a β) ≤
      ENNReal.ofReal (pStar N L a β)

/-- Theorem 4.5 (`thm:normal-finite`), V2: measurable-count part (a) and printed part (b).
Reading: the final proof takes `CycleCountMeasurableStatement G` as a separate hypothesis;
part (a) records the resulting regularity and Bochner equality, and part (b) is unchanged. -/
def ThmNormalFiniteStatementV2 (G : TorusGas) : Prop :=
  ThmNormalFinitePartAStatementV2 G ∧ ThmNormalFinitePartBStatement G

end SFLean.Normal
