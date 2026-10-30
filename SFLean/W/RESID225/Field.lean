module

public import SFLean.W.AFD3301.StateField
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID225

open SFLean.Full.Thermal.Energy
open SFLean.Full.W.AFD3301

def coordinateField {J a b : ℕ} (F : Config a × Config b → Config J)
    (ψ : Config J × ℕ → ℂ) (z : Config a × (ℕ × Config b)) : ℂ :=
  ψ (F (z.1,z.2.2),z.2.1)

theorem coordinateField_measurePreserving {g : Geometry} {J a b : ℕ}
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J)) :
    MeasurePreserving (fun z : Config a × (ℕ × Config b) => (F (z.1,z.2.2),z.2.1))
      ((configLaw g a).prod (Measure.count.prod (configLaw g b)))
      ((configLaw g J).prod Measure.count) := by
  have := THX002.configLaw_sigmaFinite g a
  have := THX002.configLaw_sigmaFinite g b
  have ha := (measurePreserving_prodAssoc (configLaw g a) (configLaw g b)
    (Measure.count : Measure ℕ)).symm MeasurableEquiv.prodAssoc
  have hb := (MeasurePreserving.id (configLaw g a)).prod
    (Measure.measurePreserving_swap (μ := (Measure.count : Measure ℕ)) (ν := configLaw g b))
  exact (hF.prod (MeasurePreserving.id (Measure.count : Measure ℕ))).comp (ha.comp hb)

theorem coordinateField_measurable {J a b : ℕ}
    {F : Config a × Config b → Config J} (hF : Measurable F)
    {ψ : Config J × ℕ → ℂ} (hψ : StronglyMeasurable ψ) :
    StronglyMeasurable (coordinateField F ψ) :=
  hψ.comp_measurable ((hF.comp (measurable_fst.prodMk
    (measurable_snd.comp measurable_snd))).prodMk (measurable_fst.comp measurable_snd))

theorem coordinateField_memLp {g : Geometry} {J a b : ℕ}
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    {ψ : Config J × ℕ → ℂ} (h₂ : MemLp ψ 2 ((configLaw g J).prod Measure.count)) :
    MemLp (coordinateField F ψ) 2
      ((configLaw g a).prod (Measure.count.prod (configLaw g b))) :=
  h₂.comp_measurePreserving (coordinateField_measurePreserving hF)

theorem coordinateStateField_kernel {g : Geometry} {J a b : ℕ}
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    {σ : State g J} (hσ : spectralStateValid σ) {c : ℝ} (hc : 0 ≤ c)
    {B : Config J → ℝ} (hB : Measurable B) (hB₁ : ∀ X, B X ^ 2 ≤ 1) :
    ∀ᵐ X ∂configLaw g a, ∀ᵐ Y ∂configLaw g a,
      fieldKernel (ν := Measure.count.prod (configLaw g b))
        (coordinateField F (stateField σ c B)) (X,Y) =
      ∫ Z, (c : ℂ) * (B (F (X,Z)) : ℂ) *
        stateKernel σ (F (X,Z)) (F (Y,Z)) * (B (F (Y,Z)) : ℂ) ∂configLaw g b := by
  have := THX002.configLaw_sigmaFinite g a
  have := THX002.configLaw_sigmaFinite g b
  have hm := coordinateField_measurable hF.measurable (stateField_measurable σ c hB)
  have h₂ := coordinateField_memLp hF (stateField_memLp hσ hc hB hB₁)
  have hr := field_rows_memLp hm h₂
  filter_upwards [hr] with X hX
  filter_upwards [hr] with Y hY
  have hint : Integrable (fun z => coordinateField F (stateField σ c B) (X,z) *
      star (coordinateField F (stateField σ c B) (Y,z)))
      (Measure.count.prod (configLaw g b)) :=
    memLp_one_iff_integrable.mp (hX.mul hY.star)
  unfold fieldKernel
  rw [integral_prod_symm _ hint]
  apply integral_congr_ae
  filter_upwards [hint.prod_left_ae] with Z hZ
  rw [integral_countable hZ]
  simp only [count_real_singleton, one_smul, coordinateField]
  exact stateField_pair_tsum hσ.1 hc B _ _

theorem statePair_of_fieldKernel {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [SigmaFinite ν] {g : Geometry} {a : ℕ}
    {ρ : State g a} (hρ : spectralStateValid ρ) {ψ : Config a × Ω → ℂ}
    (hm : StronglyMeasurable ψ) (h₂ : MemLp ψ 2 ((configLaw g a).prod ν))
    (he : ∀ᵐ X ∂configLaw g a, ∀ᵐ Y ∂configLaw g a,
      stateKernel ρ X Y = fieldKernel (ν := ν) ψ (X,Y)) (u v : Scalar g a) :
    statePair ρ u v = ∫ z,
      inner ℂ u (THW008.sliceL2 (configLaw g a) ψ z) *
        inner ℂ (THW008.sliceL2 (configLaw g a) ψ z) v ∂ν := by
  have := THX002.configLaw_sigmaFinite g a
  have hp : (fun XY : Config a × Config a => stateKernel ρ XY.1 XY.2) =ᵐ[
      (configLaw g a).prod (configLaw g a)] fieldKernel (ν := ν) ψ :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (THX002.stateKernel_measurable ρ)
      (fieldKernel_measurable hm))).mpr he
  have hsm := (THW008.sliceL2_stronglyMeasurable (configLaw g a) hm).aestronglyMeasurable
    (μ := ν)
  have hi := THW008.sliceL2_integrable_norm_sq (configLaw g a) ν hm h₂
  have hd (x : Scalar g a) : inner ℂ x (THX002.stateOperator ρ x) =
      inner ℂ x (THX006.covariance ν (THW008.sliceL2 (configLaw g a) ψ) x) := by
    rw [THX002.stateOperator_pair hρ, THX006.covariance_diagonal hsm hi,
      THX002.statePair_kernel_integral hρ, field_quadratic hm h₂]
    exact integral_congr_ae (hp.mono (fun XY hXY => by dsimp only at hXY ⊢; rw [hXY]))
  have hop := (ext_inner_map (THX002.stateOperator ρ).toLinearMap
      (THX006.covariance ν (THW008.sliceL2 (configLaw g a) ψ)).toLinearMap).mp
    (fun x => by
      change inner ℂ (THX002.stateOperator ρ x) x =
        inner ℂ (THX006.covariance ν (THW008.sliceL2 (configLaw g a) ψ) x) x
      rw [← inner_conj_symm (𝕜 := ℂ) (THX002.stateOperator ρ x) x,
        ← inner_conj_symm (𝕜 := ℂ)
          (THX006.covariance ν (THW008.sliceL2 (configLaw g a) ψ) x) x]
      exact congrArg (starRingEnd ℂ) (hd x))
  rw [← THX002.stateOperator_pair hρ]
  change inner ℂ u ((THX002.stateOperator ρ).toLinearMap v) = _
  rw [hop]
  exact THX006.covariance_pair hsm hi u v

end SFLean.Full.W.RESID225
