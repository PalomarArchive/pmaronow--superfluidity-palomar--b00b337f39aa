module

public import SFLean.Full.Operators.GibbsNodes
public import SFLean.Full.Operators.Easy

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.OPW028

open SFLean.Full.Operators

theorem integral_sq_norm {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (ψ : Lp ℂ 2 μ) : (∫ x, ‖ψ x‖ ^ 2 ∂μ) = ‖ψ‖ ^ 2 := by
  calc
    (∫ x, ‖ψ x‖ ^ 2 ∂μ) = ∫ x, (inner ℂ (ψ x) (ψ x)).re ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => norm_sq_eq_re_inner (𝕜 := ℂ) (ψ x)
    _ = (inner ℂ ψ ψ).re := by
      rw [L2.inner_def]
      exact integral_re (L2.integrable_inner (𝕜 := ℂ) ψ ψ)
    _ = ‖ψ‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) ψ).symm

theorem spectralWeight_summable {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype ι]
    (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ) (T : Temperature)
    (hfinite : finiteLevels scalar D q) (hZ : partition scalar D q T ≠ ⊤) :
    Summable (spectralWeight D q T) := by
  have heq (k : ℕ) : (heatWeight T.val⁻¹ (minmax scalar D q k)).toReal =
      spectralWeight D q T k := by
    simp only [heatWeight, ite_eq_right (hfinite k).2, ite_eq_right (hfinite k).1,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), spectralWeight]
    congr 1
    simp only [div_eq_mul_inv]
    ring
  exact (ENNReal.summable_toReal hZ).congr heq

theorem multiplier_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (observable : X → ℝ) (C : ℝ)
    (hmeas : Measurable observable)
    (hbound : ∀ x, 0 ≤ observable x ∧ observable x ≤ C) (ψ : Lp ℂ 2 μ) :
    Integrable (fun x => observable x * ‖ψ x‖ ^ 2) μ := by
  have hsq : Integrable (fun x => ‖ψ x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).mp (Lp.memLp ψ)
  apply hsq.bdd_mul hmeas.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hbound x).1] using (hbound x).2

theorem multiplicationMoment_bounds {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (observable : X → ℝ) (C : ℝ)
    (hmeas : Measurable observable)
    (hbound : ∀ x, 0 ≤ observable x ∧ observable x ≤ C) (ψ : Lp ℂ 2 μ) :
    0 ≤ multiplicationMoment μ observable ψ ∧
      multiplicationMoment μ observable ψ ≤ C * ‖ψ‖ ^ 2 := by
  have hsq : Integrable (fun x => ‖ψ x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).mp (Lp.memLp ψ)
  have hint := multiplier_integrable μ observable C hmeas hbound ψ
  rw [multiplicationMoment, ite_eq_left hint]
  constructor
  · exact integral_nonneg fun x => mul_nonneg (hbound x).1 (sq_nonneg _)
  · calc
      (∫ x, observable x * ‖ψ x‖ ^ 2 ∂μ) ≤ ∫ x, C * ‖ψ x‖ ^ 2 ∂μ :=
        integral_mono hint (hsq.const_mul C) fun x =>
          mul_le_mul_of_nonneg_right (hbound x).2 (sq_nonneg _)
      _ = C * ‖ψ‖ ^ 2 := by rw [integral_const_mul, integral_sq_norm]

theorem multiplicationMoment_pos {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (observable : X → ℝ) (C : ℝ)
    (hmeas : Measurable observable)
    (hbound : ∀ x, 0 ≤ observable x ∧ observable x ≤ C)
    (ψ : Lp ℂ 2 μ) (S : Set X) (hψ : ψ ≠ 0)
    (hsupport : ∀ᵐ x ∂μ, x ∉ S → ψ x = 0)
    (hpos : ∀ᵐ x ∂μ, x ∈ S → 0 < observable x) :
    0 < multiplicationMoment μ observable ψ := by
  have hint := multiplier_integrable μ observable C hmeas hbound ψ
  have hnonneg : ∀ x, 0 ≤ observable x * ‖ψ x‖ ^ 2 :=
    fun x => mul_nonneg (hbound x).1 (sq_nonneg _)
  rw [multiplicationMoment, ite_eq_left hint]
  by_contra h
  have hzero : (∫ x, observable x * ‖ψ x‖ ^ 2 ∂μ) = 0 :=
    le_antisymm (le_of_not_gt h) (integral_nonneg hnonneg)
  have hae := (integral_eq_zero_iff_of_nonneg hnonneg hint).mp hzero
  apply hψ
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [hae, hsupport, hpos] with x hx hs hp
  by_cases hxS : x ∈ S
  · have hpow : ‖ψ x‖ ^ 2 = 0 := (mul_eq_zero.mp hx).resolve_left (ne_of_gt (hp hxS))
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hpow)
  · exact hs hxS

theorem weighted_moments_summable {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (D : Set (FormJet (Lp ℂ 2 μ) ι))
    (q : FormJet (Lp ℂ 2 μ) ι → ℝ)
    (b : FormJet (Lp ℂ 2 μ) ι → FormJet (Lp ℂ 2 μ) ι → ℂ)
    (T : Temperature) (observable : X → ℝ) (C : ℝ)
    (hfamily : ∃ u, IsMinmaxEigenfamily D q b u)
    (hZ : partition scalar D q T ≠ ⊤) (hmeas : Measurable observable)
    (hbound : ∀ x, 0 ≤ observable x ∧ observable x ≤ C) :
    Summable (fun k => spectralWeight D q T k *
      multiplicationMoment μ observable (scalar (spectralJets D q b k))) := by
  have hspec := spectralJets_spec D q b hfamily
  have hweight := spectralWeight_summable D q T hspec.1 hZ
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (Real.exp_nonneg _)
    (multiplicationMoment_bounds μ observable C hmeas hbound _).1) _ (hweight.mul_right C)
  intro k
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  have hmoment := (multiplicationMoment_bounds μ observable C hmeas hbound
    (scalar (spectralJets D q b k))).2
  simpa only [hspec.2.2.1.norm_eq_one k, one_pow, mul_one] using hmoment

theorem GibbsMultiplierStrictPositiveStatement_holds {X ι : Type*}
    [MeasurableSpace X] [Fintype ι] :
    SFLean.Full.Operators.GibbsMultiplierStrictPositiveStatement (X := X) (ι := ι) := by
  intro μ D q b T S observable C hfamily hZpos hZfinite hsupport hmeas hbound hpos
  have hspec := spectralJets_spec D q b hfamily
  have hsum := weighted_moments_summable μ D q b T observable C
    hfamily hZfinite hmeas hbound
  have hmomentpos := multiplicationMoment_pos μ observable C hmeas hbound
    (scalar (spectralJets D q b 0)) S (hspec.2.2.1.ne_zero 0)
    (hsupport _ (hspec.2.1 0)) hpos
  have hterms_nonneg (k : ℕ) : 0 ≤ spectralWeight D q T k *
      multiplicationMoment μ observable (scalar (spectralJets D q b k)) :=
    mul_nonneg (Real.exp_nonneg _)
      (multiplicationMoment_bounds μ observable C hmeas hbound _).1
  have hsumpos := hsum.tsum_pos hterms_nonneg 0 (mul_pos (Real.exp_pos _) hmomentpos)
  rw [gibbsExpectation, ite_eq_left ⟨ne_of_gt hZpos, hZfinite, hsum⟩]
  exact div_pos hsumpos (ENNReal.toReal_pos (ne_of_gt hZpos) hZfinite)

end SFLean.Full.W.OPW028
