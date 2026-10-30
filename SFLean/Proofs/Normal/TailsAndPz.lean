module

public import SFLean.Statements.Normal.Nodes
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-!
Corollary 3.11 (`cor:id-tails`), manuscript edaf382, Chapter 3.
Directional scalar bounds, the fourth moment, and the positive lower tail.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SFLean.Normal
namespace TailsAndPz

/-- The variance proxy is positive at every standard parameter point. -/
theorem sigmaSq_pos {G : TorusGas} {N : ℕ} {L a β : ℝ}
    (h : Std G N L a β) : 0 < sigmaSq N L β := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one h.1)
  unfold sigmaSq
  exact div_pos (mul_pos (mul_pos (by norm_num) h.2.2.2.1) hN) (sq_pos_of_pos h.2.1)

/-- A unit direction has the scalar MGF bound with proxy sigmaSq. -/
theorem directional_subgaussian (G : TorusGas) (hscalar : NodeScalarStatement)
    (hbasic : BasicStatement G) (hmgf : Thm310MGFStatement G)
    (hint : ThmIdIntegrabilityStatement G) {N : ℕ} {L a β : ℝ}
    (hstd : Std G N L a β) (u : R3) (hu : sqNorm u = 1) :
    HasSubgaussianMGF (fun ω => dot u (G.W N L a β ω))
      ⟨sigmaSq N L β, (sigmaSq_pos hstd).le⟩ (G.μ N L a β) := by
  have := (hbasic.1 N L a β hstd).2
  apply (hscalar (G.μ N L a β) _).1 _ (hint N L a β hstd u).1
  intro t
  change (∫⁻ ω, ENNReal.ofReal (Real.exp (t * dot u (G.W N L a β ω))) ∂(G.μ N L a β)) ≤
    ENNReal.ofReal (Real.exp (sigmaSq N L β * t ^ 2 / 2))
  have hm := (hmgf N L a β hstd).2 (t • u)
  have hd : ∀ w : Z3, dot (t • u) w = t * dot u w := by
    intro w
    simp [dot, Finset.mul_sum, mul_assoc]
  have hn : sqNorm (t • u) = t ^ 2 := by
    simp only [sqNorm, PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [← sqNorm, hu, mul_one]
  simpa only [hd, hn, sigmaSq, NNReal.coe_mk,
    show β * (N : ℝ) * t ^ 2 / L ^ 2 = (2 * β * N / L ^ 2) * t ^ 2 / 2 by ring] using hm

/-- Scalar tail and Gamma-moment conclusions lifted to every unit direction. -/
theorem tail_moments (G : TorusGas) (hscalar : NodeScalarStatement)
    (hbasic : BasicStatement G) (hmgf : Thm310MGFStatement G)
    (hint : ThmIdIntegrabilityStatement G) : CorIdTailMomentsStatement G := by
  intro N L a β hstd u hu
  have := (hbasic.1 N L a β hstd).2
  let c : ℝ≥0 := ⟨sigmaSq N L β, (sigmaSq_pos hstd).le⟩
  have hX := (hint N L a β hstd u).1
  have hsub := directional_subgaussian G hscalar hbasic hmgf hint hstd u hu
  have hs := hscalar (G.μ N L a β) (fun ω => dot u (G.W N L a β ω))
  have hm := hs.2.2.2 c hX hsub (sigmaSq_pos hstd)
  refine ⟨?_, ?_, ?_⟩
  · exact hs.2.2.1 c hsub
  · intro p hp
    refine ⟨⟨((continuous_abs.measurable.comp hX).pow_const p).aestronglyMeasurable, ?_⟩,
      hm p hp⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun ω => Real.rpow_nonneg (abs_nonneg _) _))]
    exact (hm p hp).trans_lt ENNReal.ofReal_lt_top
  · have h4 := hm 4 (by norm_num)
    change (∫⁻ ω, ENNReal.ofReal (|dot u (G.W N L a β ω)| ^ (4 : ℝ)) ∂(G.μ N L a β)) ≤
      ENNReal.ofReal (4 * (2 * sigmaSq N L β) ^ ((4 : ℝ) / 2) * Real.Gamma (4 / 2)) at h4
    have hg : Real.Gamma 2 = 1 := by
      have h := Real.Gamma_add_one (s := 1) (by norm_num)
      simpa only [one_add_one_eq_two, Real.Gamma_one, mul_one] using h
    have habs : ∀ x : ℝ, |x| ^ (4 : ℝ) = x ^ (4 : ℕ) := by
      intro x
      calc
        |x| ^ (4 : ℝ) = (|x| ^ 2) ^ 2 := by rw [Real.rpow_ofNat]; ring
        _ = (x ^ 2) ^ 2 := by rw [sq_abs]
        _ = x ^ 4 := by ring
    simpa only [habs, show (4 : ℝ) / 2 = 2 by norm_num, Real.rpow_two, hg,
      show ∀ x : ℝ, 4 * (2 * x) ^ 2 * 1 = 16 * x ^ 2 by intro x; ring]
      using h4

/-- Cauchy--Schwarz for a nonnegative observable restricted to an event. -/
theorem sq_setIntegral_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) (h0 : ∀ ω, 0 ≤ Y ω)
    (hY2 : Integrable (fun ω => Y ω ^ 2) μ) (A : Set Ω) :
    (∫ ω in A, Y ω ∂μ) ^ 2 ≤ (∫ ω, Y ω ^ 2 ∂μ) * μ.real A := by
  have hmem : MemLp Y 2 μ := (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).2 hY2
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict A)
    (p := 2) (q := 2) Real.HolderConjugate.two_two
    (ae_of_all _ h0) (ae_of_all _ (fun _ => by norm_num : ∀ ω : Ω, 0 ≤ (1 : ℝ)))
    (by simpa using hmem.restrict A)
    (by simpa using (memLp_const (μ := μ.restrict A) (p := 2) (1 : ℝ)))
  simp only [mul_one, Real.rpow_two, one_pow, integral_const, smul_eq_mul,
    Measure.real, Measure.restrict_apply_univ, ← Real.sqrt_eq_rpow] at hcs
  have hsq := mul_self_le_mul_self (integral_nonneg h0) hcs
  simp only [← pow_two] at hsq
  rw [mul_pow, Real.sq_sqrt (integral_nonneg (fun ω => sq_nonneg _)),
    Real.sq_sqrt ENNReal.toReal_nonneg] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_right
    (setIntegral_le_integral hY2 (ae_of_all _ (fun ω => sq_nonneg _))) measureReal_nonneg)

/-- The positive lower-tail estimate from second and fourth moments. -/
theorem lower_tail {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hX2 : Integrable (fun ω => X ω ^ 2) μ) {c v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (hsecond : v ≤ ∫ ω, X ω ^ 2 ∂μ)
    (hfourth : ∫⁻ ω, ENNReal.ofReal (X ω ^ 4) ∂μ ≤ ENNReal.ofReal (16 * c ^ 2)) :
    v ^ 2 / (64 * c ^ 2) ≤ μ.real {ω | Real.sqrt (v / 2) ≤ |X ω|} := by
  let A := {ω | Real.sqrt (v / 2) ≤ |X ω|}
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hX)
  have h4int : Integrable (fun ω => X ω ^ 4) μ := by
    refine ⟨(hX.pow_const 4).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun ω => by positivity))]
    exact hfourth.trans_lt ENNReal.ofReal_lt_top
  have h4 : ∫ ω, X ω ^ 4 ∂μ ≤ 16 * c ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun ω => by positivity))
      (hX.pow_const 4).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hfourth
  have hsmall : ∫ ω in Aᶜ, X ω ^ 2 ∂μ ≤ v / 2 := by
    calc
      _ ≤ ∫ _ in Aᶜ, v / 2 ∂μ := by
        apply setIntegral_mono_on hX2.integrableOn (integrable_const _) hA.compl
        intro ω hω
        have hx : |X ω| < Real.sqrt (v / 2) := lt_of_not_ge hω
        have hs := Real.sq_sqrt (by positivity : 0 ≤ v / 2)
        have ha := abs_nonneg (X ω)
        nlinarith [sq_abs (X ω)]
      _ = μ.real Aᶜ * (v / 2) := by simp
      _ ≤ v / 2 := by
        have hp : μ.real Aᶜ ≤ 1 := measureReal_le_one
        nlinarith
  have hlarge : v / 2 ≤ ∫ ω in A, X ω ^ 2 ∂μ := by
    have hsplit := integral_add_compl hA hX2
    linarith
  have hcs := sq_setIntegral_le (hX.pow_const 2) (fun ω => sq_nonneg (X ω))
    (by simpa only [← pow_mul] using h4int) A
  have hcs' : (∫ ω in A, X ω ^ 2 ∂μ) ^ 2 ≤ 16 * c ^ 2 * μ.real A :=
    hcs.trans (mul_le_mul_of_nonneg_right (by simpa only [← pow_mul] using h4)
      measureReal_nonneg)
  apply (div_le_iff₀ (by positivity : 0 < 64 * c ^ 2)).2
  have hi : 0 ≤ ∫ ω in A, X ω ^ 2 ∂μ := integral_nonneg (fun ω => sq_nonneg _)
  nlinarith

end TailsAndPz

/-- N3b proves Corollary 3.11 from exactly the frozen node's hypotheses. -/
theorem node_n3 (G : TorusGas) : NodeN3Statement G := by
  intro hscalar hbasic hmgf hint hiso
  have htail := TailsAndPz.tail_moments G hscalar hbasic hmgf hint
  refine ⟨htail, ?_⟩
  intro N L a β hstd u hu v hv hvar
  have := (hbasic.1 N L a β hstd).2
  have hsecond := (hiso N L a β hstd).2.2 u
  apply TailsAndPz.lower_tail (hint N L a β hstd u).1 hsecond.1
    (TailsAndPz.sigmaSq_pos hstd) hv
  · simpa only [hsecond.2, hu, mul_one] using hvar
  · exact (htail N L a β hstd u hu).2.2

end SFLean.Normal
