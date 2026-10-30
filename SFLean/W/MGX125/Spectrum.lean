module

public import SFLean.Full.Magnetic.WeightedTraceNodes
public import SFLean.W.OPW026.GibbsMultiplier
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX125

open SFLean.Full.Defs SFLean.Full.Magnetic

theorem spectralTerms_summable (hs : N19ContainerSpectrumStatement)
    (g : Gas) (hg : ValidGas g) (b : Operators.Ambient g.N → ℝ)
    (hb : Measurable b) (hbound : ∃ C : ℝ, ∀ X, |b X| ≤ C) :
    Summable (spectralTerms g b) := by
  obtain ⟨C, hC⟩ := hbound
  have hspec := hs g hg
  exact (SFLean.Full.W.OPW026.GibbsMultiplierExpectationStatement_holds
    (Operators.ambientLaw g.N) (gasDomain g) Operators.kinetic Operators.kineticPair
    g.temperature b C ⟨_, hspec.1⟩ (bot_lt_iff_ne_bot.mpr hspec.2.1.1)
      hspec.2.1.2 hb hC).1

theorem spectral_weights_summable (hs : N19ContainerSpectrumStatement)
    (g : Gas) (hg : ValidGas g) :
    Summable (Operators.spectralWeight (gasDomain g) Operators.kinetic g.temperature) :=
  (SFLean.Full.W.OPW026.spectralWeightSummability
    (gasDomain g) Operators.kinetic g.temperature (hs g hg).1.1 (hs g hg).2.1.2).1

theorem weighted_eigenfunction_integrable (g : Gas)
    (b : Operators.Ambient g.N → ℝ) (hb : Measurable b)
    (hbound : ∃ C : ℝ, ∀ X, |b X| ≤ C) (k : ℕ) :
    Integrable (fun X => b X *
      ‖Operators.scalar (Operators.spectralJets (gasDomain g)
        Operators.kinetic Operators.kineticPair k) X‖ ^ 2) (Operators.ambientLaw g.N) := by
  obtain ⟨C, hC⟩ := hbound
  exact (SFLean.Full.W.OPW026.multiplierIntegrability
    (Operators.ambientLaw g.N) b C hb hC _).1

def spectralDensity (g : Gas) (X : Operators.Ambient g.N) : ℝ :=
  ∑' k, Operators.spectralWeight (gasDomain g) Operators.kinetic g.temperature k *
    ‖Operators.scalar (Operators.spectralJets (gasDomain g)
      Operators.kinetic Operators.kineticPair k) X‖ ^ 2

theorem series_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : ℕ → X → ℝ) (hi : ∀ k, Integrable (F k) μ)
    (hs : Summable (fun k => ∫ X, ‖F k X‖ ∂μ)) :
    Integrable (fun X => ∑' k, F k X) μ := by
  refine ⟨AEStronglyMeasurable.tsum fun k => (hi k).1, ?_⟩
  have hf : (∑' k, ∫⁻ X, ‖F k X‖ₑ ∂μ) < ⊤ := by
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hi _)]
    exact hs.tsum_ofReal_lt_top
  calc
    (∫⁻ X, ‖∑' k, F k X‖ₑ ∂μ) ≤ ∫⁻ X, ∑' k, ‖F k X‖ₑ ∂μ :=
      lintegral_mono fun X => enorm_tsum_le_tsum_enorm
    _ = ∑' k, ∫⁻ X, ‖F k X‖ₑ ∂μ := lintegral_tsum fun k => (hi k).1.enorm
    _ < ⊤ := hf

theorem weighted_spectral_density (hs : N19ContainerSpectrumStatement)
    (g : Gas) (hg : ValidGas g) (b : Operators.Ambient g.N → ℝ)
    (hb : Measurable b) (hbound : ∃ C : ℝ, ∀ X, |b X| ≤ C) :
    Integrable (fun X => b X * spectralDensity g X) (Operators.ambientLaw g.N) ∧
      (∫ X, b X * spectralDensity g X ∂Operators.ambientLaw g.N) =
        ∑' k, spectralTerms g b k := by
  obtain ⟨C, hC⟩ := hbound
  let w := Operators.spectralWeight (gasDomain g) Operators.kinetic g.temperature
  let u := fun k => Operators.scalar (Operators.spectralJets (gasDomain g)
    Operators.kinetic Operators.kineticPair k)
  let F := fun k X => w k * (b X * ‖u k X‖ ^ 2)
  have hw (k : ℕ) : 0 ≤ w k := Real.exp_nonneg _
  have hnorm (k : ℕ) : ‖u k‖ = 1 := (hs g hg).1.2.2.1.norm_eq_one k
  have hi (k : ℕ) : Integrable (F k) (Operators.ambientLaw g.N) :=
    (weighted_eigenfunction_integrable g b hb ⟨C, hC⟩ k).const_mul (w k)
  have hboundint (k : ℕ) : (∫ X, ‖F k X‖ ∂Operators.ambientLaw g.N) ≤ C * w k := by
    have hsq := (Lp.memLp (u k)).norm.integrable_sq
    calc
      _ ≤ ∫ X, (C * w k) * ‖u k X‖ ^ 2 ∂Operators.ambientLaw g.N := by
        apply integral_mono (hi k).norm (hsq.const_mul _)
        intro X
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw k),
          abs_of_nonneg (sq_nonneg ‖u k X‖)]
        calc
          _ ≤ w k * (C * ‖u k X‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hC X) (sq_nonneg _)) (hw k)
          _ = _ := by ring
      _ = C * w k := by
        rw [integral_const_mul, SFLean.Full.W.OPW026.integral_sq_norm, hnorm,
          one_pow, mul_one]
  have hsum : Summable (fun k => ∫ X, ‖F k X‖ ∂Operators.ambientLaw g.N) :=
    ((spectral_weights_summable hs g hg).mul_left C).of_norm_bounded fun k => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hboundint k
  have heq : (fun X => b X * spectralDensity g X) = fun X => ∑' k, F k X := by
    funext X
    rw [spectralDensity, ← tsum_mul_left]
    apply tsum_congr
    intro k
    dsimp [F, u, w]
    ring
  rw [heq]
  refine ⟨series_integrable _ F hi hsum, ?_⟩
  rw [← integral_tsum_of_summable_integral_norm hi hsum]
  apply tsum_congr
  intro k
  rw [show (∫ X, F k X ∂Operators.ambientLaw g.N) = w k *
    (∫ X, b X * ‖u k X‖ ^ 2 ∂Operators.ambientLaw g.N) from integral_const_mul _ _]
  simp only [spectralTerms, Operators.multiplicationMoment,
    if_pos (weighted_eigenfunction_integrable g b hb ⟨C, hC⟩ k), w, u]

end SFLean.Full.W.MGX125
