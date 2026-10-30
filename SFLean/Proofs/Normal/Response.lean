module

public import SFLean.Statements.Normal.Nodes
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Normal response bound

Source: Aronow–Lopatto, edaf382, `03b-normal.tex:118–131`,
Lemma 4.4 (`lem:normal-response`).
The first winding coordinate is coordinate 0. All estimates use the named Bose law.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SFLean.Normal
namespace Response

/-- Cauchy–Schwarz for the second moment supported on the nonzero event. -/
theorem second_moment_le {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (hfourth : Integrable (fun ω => X ω ^ 4) μ) :
    ∫ ω, X ω ^ 2 ∂μ ≤
      Real.sqrt (∫ ω, X ω ^ 4 ∂μ) * Real.sqrt (μ.real {ω | X ω ≠ 0}) := by
  classical
  let s := {ω | X ω ≠ 0}
  have hs : MeasurableSet s := (hX (measurableSet_singleton 0)).compl
  have hsq : MemLp (fun ω => X ω ^ 2) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hX.pow_const 2).aestronglyMeasurable).2
    simpa only [← pow_mul] using hfourth
  have hI : MemLp (s.indicator (fun _ : Ω => (1 : ℝ))) 2 μ :=
    (memLp_const (1 : ℝ)).indicator hs
  have hprod : (fun ω => X ω ^ 2 * s.indicator (fun _ => (1 : ℝ)) ω) =
      (fun ω => X ω ^ 2) := by
    funext ω
    by_cases h : X ω = 0 <;> simp [s, h]
  have hIpow : (fun ω => (s.indicator (fun _ : Ω => (1 : ℝ)) ω) ^ (2 : ℝ)) =
      s.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases h : ω ∈ s <;> simp [h]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (g := s.indicator (fun _ : Ω => (1 : ℝ)))
    Real.HolderConjugate.two_two
    (ae_of_all μ (fun ω => sq_nonneg (X ω)))
    (ae_of_all μ (fun ω => by simp only [indicator_apply]; split <;> positivity))
    (by simpa using hsq) (by simpa using hI)
  rw [hprod, hIpow, integral_indicator_const 1 hs] at h
  simpa only [Real.rpow_two, ← pow_mul, smul_eq_mul, mul_one,
    ← Real.sqrt_eq_rpow] using h

end Response

/-- Node N4 proves Lemma 4.4 (`lem:normal-response`) from its exact frozen premises. -/
theorem node_n4 (G : TorusGas) : NodeN4Statement G := by
  intro hB hPC hI hS hM N L a β hstd
  let μ := G.μ N L a β
  let X := W1 G N L a β
  let u : R3 := WithLp.toLp 2 (Pi.single (0 : Fin 3) (1 : ℝ))
  have hu : sqNorm u = 1 := by
    simp [sqNorm, u, Fin.sum_univ_three]
  have hd : (fun ω => dot u (G.W N L a β ω)) = X := by
    funext ω
    simp [dot, u, X, W1, Fin.sum_univ_three]
  have hdx (ω : G.Ω) : dot u (G.W N L a β ω) = X ω := congrFun hd ω
  haveI : IsProbabilityMeasure μ := (hB.1 N L a β hstd).2
  have hmeas : Measurable X := by
    simpa only [hd] using (hI N L a β hstd u).1
  have hL2 : MemLp X 2 μ := by
    simpa only [hd] using (hI N L a β hstd u).2.1
  have hvar : ∫ ω, X ω ^ 2 ∂μ = variance X μ := by
    simpa only [hdx, hu, mul_one] using (hS N L a β hstd).2.2 u |>.2
  have hfourth : ∫⁻ ω, ENNReal.ofReal (X ω ^ 4) ∂μ ≤
      ENNReal.ofReal (16 * sigmaSq N L β ^ 2) := by
    simpa only [hdx] using (hM N L a β hstd u hu).2.2
  have hfourth_int : Integrable (fun ω => X ω ^ 4) μ := by
    refine ⟨(hmeas.pow_const 4).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all μ (fun ω => by positivity))]
    exact lt_of_le_of_lt hfourth ENNReal.ofReal_lt_top
  have hfourth_real : ∫ ω, X ω ^ 4 ∂μ ≤ 16 * sigmaSq N L β ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all μ (fun ω => by positivity)) hfourth_int.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hfourth
  have hN : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hstd.1)
  have hβ : 0 < β := hstd.2.2.2.1
  have hL : 0 < L := hstd.2.1
  have hσ : 0 < sigmaSq N L β := by unfold sigmaSq; positivity
  have hsqrt : Real.sqrt (∫ ω, X ω ^ 4 ∂μ) ≤ 4 * sigmaSq N L β := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith [hfourth_real]
  have hbound : variance X μ ≤
      4 * sigmaSq N L β * Real.sqrt (μ.real {ω | X ω ≠ 0}) := by
    rw [← hvar]
    exact (Response.second_moment_le μ X hmeas hfourth_int).trans
      (mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _))
  have hbound' : variance X μ ≤
      8 * β * N / L ^ 2 * Real.sqrt (μ.real {ω | X ω ≠ 0}) := by
    convert hbound using 1 <;> unfold sigmaSq <;> ring
  refine ⟨hL2, hbound', ?_⟩
  rw [hPC N L a β hstd]
  calc
    β⁻¹ * L ^ 2 / (2 * N) * variance X μ ≤
        β⁻¹ * L ^ 2 / (2 * N) *
          (8 * β * N / L ^ 2 * Real.sqrt (μ.real {ω | X ω ≠ 0})) :=
      mul_le_mul_of_nonneg_left hbound' (by positivity)
    _ = 4 * Real.sqrt (μ.real {ω | X ω ≠ 0}) := by
      field_simp [hβ.ne', hL.ne', hN.ne'] <;> ring

end SFLean.Normal
