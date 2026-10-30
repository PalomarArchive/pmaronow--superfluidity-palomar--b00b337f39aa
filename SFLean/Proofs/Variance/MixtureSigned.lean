module

public import SFLean.Statements.Variance.Nodes
public import SFLean.Proofs.Variance.MixtureSigned_Integrability
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# The finite signed independent-copy mixture formula
Source: Lemma 5.3, `eq:var-mixture-signed`.
The proof uses Fubini on the product of the parameter-pair law and the state law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SFLean.Variance

variable {X : Type} [MeasurableSpace X]

/-- Centering two normalized densities subtracts one from their integrated product. -/
lemma mixture_centered_integral (μ : Measure X) [IsProbabilityMeasure μ]
    (f g : X → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    (hnf : (∫ x, f x ∂μ) = 1) (hng : (∫ x, g x ∂μ) = 1) :
    (∫ x, (f x - 1) * (g x - 1) ∂μ) = (∫ x, f x * g x ∂μ) - 1 := by
  have hfgf : Integrable (fun x => f x * g x - f x) μ := hfg.sub hf
  have hfgfg : Integrable (fun x => f x * g x - f x - g x) μ := hfgf.sub hg
  calc
    _ = ∫ x, ((f x * g x - f x) - g x) + 1 ∂μ := by
      congr 1
      funext x
      ring
    _ = (∫ x, f x * g x ∂μ) - 1 := by
      rw [integral_add hfgfg (integrable_const 1),
        integral_sub hfgf hg, integral_sub hfg hf, hnf, hng]
      simp

/-- N6: finite divergence and the signed mixture identity with inner and outer integrability. -/
theorem node_mixture_signed : NodeMixtureSignedStatement := by
  intro hUnsigned hCS _hApi X G _ _ μ _ p _ Q _ L hm hL h2
  let ρ := (p.prod p).prod μ
  let f : (G × G) × X → ℝ := fun y => (L y.1.1 y.2).toReal
  let g : (G × G) × X → ℝ := fun y => (L y.1.2 y.2).toReal
  let R : (G × G) × X → ℝ≥0∞ := fun y => L y.1.1 y.2 * L y.1.2 y.2
  have hm1 : Measurable (fun y : (G × G) × X => L y.1.1 y.2) :=
    hm.comp (measurable_fst.fst.prodMk measurable_snd)
  have hm2 : Measurable (fun y : (G × G) × X => L y.1.2 y.2) :=
    hm.comp (measurable_fst.snd.prodMk measurable_snd)
  have hfm : Measurable f := hm1.ennreal_toReal
  have hgm : Measurable g := hm2.ennreal_toReal
  have hRm : Measurable R := hm1.mul hm2
  have hsq := mixture_density_square_integrable μ p L hm h2
  obtain ⟨hfsq, hgsq⟩ := mixture_pair_integrable μ p
    ((hm.ennreal_toReal).pow_const 2) hsq
  have hf : MemLp f 2 ρ :=
    (memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).2 hfsq
  have hg : MemLp g 2 ρ :=
    (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).2 hgsq
  have hfg : Integrable (fun y => f y * g y) ρ := (hCS ρ f g hf hg).1
  have hcenter : Integrable (fun y => (f y - 1) * (g y - 1)) ρ :=
    (hCS ρ (fun y => f y - 1) (fun y => g y - 1)
      (hf.sub (memLp_const (1 : ℝ))) (hg.sub (memLp_const (1 : ℝ)))).1
  have hn := mixture_density_normalized μ p Q L hm hL
  have hn1 : ∀ᵐ z : G × G ∂(p.prod p),
      (∀ᵐ x ∂μ, L z.1 x < ∞) ∧ Integrable (fun x => (L z.1 x).toReal) μ ∧
        (∫ x, (L z.1 x).toReal ∂μ) = 1 :=
    Measure.quasiMeasurePreserving_fst.ae hn
  have hn2 : ∀ᵐ z : G × G ∂(p.prod p),
      (∀ᵐ x ∂μ, L z.2 x < ∞) ∧ Integrable (fun x => (L z.2 x).toReal) μ ∧
        (∫ x, (L z.2 x).toReal ∂μ) = 1 :=
    Measure.quasiMeasurePreserving_snd.ae hn
  have hRt : ∀ᵐ y ∂ρ, R y < ∞ := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt hRm measurable_const)).2
    filter_upwards [hn1, hn2] with z hz1 hz2
    filter_upwards [hz1.1, hz2.1] with x hx1 hx2
    exact ENNReal.mul_lt_top hx1 hx2
  have hRi : Integrable (fun y => (R y).toReal) ρ := by
    simpa only [R, ENNReal.toReal_mul] using hfg
  have hRfin : (∫⁻ y, R y ∂ρ) < ∞ :=
    lt_top_iff_ne_top.2 ((integrable_toReal_iff hRm.aemeasurable
      (hRt.mono fun _ h => h.ne)).1 hRi)
  have hu := hUnsigned μ p Q L hm hL
  have huR : 1 + chiSq (mixture p Q ∘ₘ μ) μ = ∫⁻ y, R y ∂ρ := by
    rw [hu.2.2, lintegral_prod _ hRm.aemeasurable,
      lintegral_prod _ hRm.lintegral_prod_right'.aemeasurable]
  have hc : chiSq (mixture p Q ∘ₘ μ) μ < ∞ := by
    have hsum : 1 + chiSq (mixture p Q ∘ₘ μ) μ < ∞ := huR ▸ hRfin
    exact lt_of_le_of_lt (le_add_left le_rfl) hsum
  have hexp : ∀ᵐ z : G × G ∂(p.prod p),
      (∫ x, ((L z.1 x).toReal - 1) * ((L z.2 x).toReal - 1) ∂μ) =
        (∫ x, (L z.1 x).toReal * (L z.2 x).toReal ∂μ) - 1 := by
    filter_upwards [hn1, hn2, hfg.prod_right_ae] with z hz1 hz2 hz
    exact mixture_centered_integral μ _ _ hz1.2.1 hz2.2.1 hz hz1.2.2 hz2.2.2
  refine ⟨hc, hcenter.prod_right_ae, hcenter.integral_prod_left, ?_⟩
  have hsigned :
      (∫ z : G × G, ∫ x, ((L z.1 x).toReal - 1) * ((L z.2 x).toReal - 1)
        ∂μ ∂(p.prod p)) = (1 + chiSq (mixture p Q ∘ₘ μ) μ).toReal - 1 := by
    calc
      _ = ∫ z : G × G, (∫ x, (L z.1 x).toReal * (L z.2 x).toReal ∂μ) - 1
          ∂(p.prod p) := integral_congr_ae hexp
      _ = (∫ y, f y * g y ∂ρ) - 1 := by
        rw [integral_sub hfg.integral_prod_left (integrable_const 1), integral_prod _ hfg]
        simp only [integral_const, probReal_univ, one_smul]
      _ = (∫⁻ y, R y ∂ρ).toReal - 1 := by
        rw [← integral_toReal hRm.aemeasurable hRt]
        simp only [f, g, R, ENNReal.toReal_mul]
      _ = (1 + chiSq (mixture p Q ∘ₘ μ) μ).toReal - 1 := by rw [huR]
  rw [ENNReal.toReal_add ENNReal.one_ne_top hc.ne, ENNReal.toReal_one] at hsigned
  linarith

end SFLean.Variance
