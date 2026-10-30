module

public import SFLean.Full.Contrib.RESID318.Representatives

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID318

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.RESID318

theorem scalarSeries_measurable {g : Geometry} {j : ℕ}
    (u : ℕ → Scalar g j) (c : ℕ → Config j → ℂ)
    (hc : ∀ k, Measurable (c k)) :
    Measurable (fun ZX : Config j × Config j =>
      ∑' k, c k ZX.1 * u k ZX.2) := by
  apply Measurable.tsum
  intro k
  exact ((hc k).comp measurable_fst).mul
    ((Lp.stronglyMeasurable (u k)).measurable.comp measurable_snd)

theorem scalarSeries_fibre_ae {g : Geometry} {j : ℕ}
    (u : ℕ → Scalar g j) (c : ℕ → Config j → ℂ) (Z : Config j)
    (hs : Summable (fun k => ‖c k Z • u k‖)) :
    (∑' k, c k Z • u k) =ᵐ[configLaw g j]
      fun X => ∑' k, c k Z * u k X := by
  have hfin : (∑' k, ‖c k Z • u k‖ₑ) ≠ ⊤ :=
    tsum_enorm_ne_top_iff_summable_norm.mpr hs
  filter_upwards [Lp.coeFn_tsum hfin,
    ae_all_iff.mpr (fun k => Lp.coeFn_smul (c k Z) (u k))] with X hX hterms
  exact hX.trans (tsum_congr hterms)

theorem ae_eq_prod_of_nullMeasurable_disagreement
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite ν] {f g : A × B → ℂ}
    (hm : NullMeasurableSet {z | f z ≠ g z} (μ.prod ν))
    (he : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, f (a, b) = g (a, b)) :
    f =ᵐ[μ.prod ν] g := by
  change (μ.prod ν) {z | ¬f z = g z} = 0
  rw [Measure.prod_apply₀ hm]
  have hz : (fun a => ν (Prod.mk a ⁻¹' {z | f z ≠ g z})) =ᵐ[μ] 0 := he
  rw [lintegral_congr_ae hz]
  simp

theorem scalarSeries_product_ae_of_disagreement
    (hm : ScalarSeriesDisagreementMeasurabilityStatement)
    {g : Geometry} {j : ℕ} (u : ℕ → Scalar g j)
    (c : ℕ → Config j → ℂ) (hc : ∀ k, Measurable (c k))
    (hs : ∀ᵐ Z ∂configLaw g j, Summable (fun k => ‖c k Z • u k‖)) :
    (fun ZX : Config j × Config j => (∑' k, c k ZX.1 • u k) ZX.2)
      =ᵐ[(configLaw g j).prod (configLaw g j)]
        fun ZX => ∑' k, c k ZX.1 * u k ZX.2 := by
  let : SigmaFinite (configLaw g j) := SFLean.Full.W.THW008.configLaw_sigmaFinite _ _
  exact ae_eq_prod_of_nullMeasurable_disagreement (hm g j u c hc hs)
    (hs.mono fun Z hZ => scalarSeries_fibre_ae u c Z hZ)

theorem scalarSeries_aestronglyMeasurable_of_disagreement
    (hm : ScalarSeriesDisagreementMeasurabilityStatement)
    {g : Geometry} {j : ℕ} (u : ℕ → Scalar g j)
    (c : ℕ → Config j → ℂ) (hc : ∀ k, Measurable (c k))
    (hs : ∀ᵐ Z ∂configLaw g j, Summable (fun k => ‖c k Z • u k‖)) :
    AEStronglyMeasurable
      (fun ZX : Config j × Config j => (∑' k, c k ZX.1 • u k) ZX.2)
      ((configLaw g j).prod (configLaw g j)) :=
  (scalarSeries_measurable u c hc).aestronglyMeasurable.congr
    (scalarSeries_product_ae_of_disagreement hm u c hc hs).symm

end SFLean.Full.W.RESID318
