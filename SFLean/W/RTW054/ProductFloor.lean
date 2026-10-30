module

public import SFLean.W.RTW054.ConditionalTests
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTW054

open SFLean.Full.Routes

theorem setLIntegral_le_of_condExp
    {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : MeasurableSpace Ω} (hF : F ≤ m) {f : Ω → ℝ} (hf : Integrable f μ)
    (hfpos : ∀ z, 0 ≤ f z) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ᵐ z ∂μ, condExp F μ f z ≤ c)
    {A : Set Ω} (hA : MeasurableSet[F] A) :
    (∫⁻ z in A, ENNReal.ofReal (f z) ∂μ) ≤ ENNReal.ofReal c * μ A := by
  let : MeasurableSpace Ω := m
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (.of_forall hfpos)]
  have hi : (∫ z in A, f z ∂μ) ≤ μ.real A * c := by
    rw [← setIntegral_condExp hF hf hA]
    calc
      _ ≤ ∫ _ in A, c ∂μ := integral_mono_ae integrable_condExp.integrableOn
        (integrable_const c) (ae_restrict_of_ae hb)
      _ = μ.real A * c := by rw [setIntegral_const, smul_eq_mul]
  calc
    _ ≤ ENNReal.ofReal (μ.real A * c) := ENNReal.ofReal_le_ofReal hi
    _ = ENNReal.ofReal c * μ A := by
      rw [mul_comm, ENNReal.ofReal_mul hc, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top μ A)]

abbrev productPast {Ω : Type} (m : MeasurableSpace Ω) (u : ℕ) : MeasurableSpace (Ω × Noise) :=
  MeasurableSpace.comap Prod.fst m ⊔ MeasurableSpace.comap Prod.snd (revealed u)

theorem productPast_le {Ω : Type} [m : MeasurableSpace Ω] (u : ℕ) :
    productPast m u ≤ (inferInstance : MeasurableSpace (Ω × Noise)) := by
  apply sup_le measurable_fst.comap_le
  exact le_trans (MeasurableSpace.comap_mono (revealed_le u)) measurable_snd.comap_le

theorem productPast_slice {Ω : Type} [m : MeasurableSpace Ω] (u : ℕ) (a : Ω) :
    @Measurable Noise (Ω × Noise) (revealed u) (productPast m u) (Prod.mk a) := by
  apply Measurable.of_comap_le
  rw [productPast, MeasurableSpace.comap_sup]
  apply sup_le
  · rw [MeasurableSpace.comap_comp]
    exact measurable_const.comap_le
  · rw [MeasurableSpace.comap_comp]
    exact (@measurable_id Noise (revealed u)).comap_le

theorem conditional_prod_extension
    {Ω : Type} [m : MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    (u : ℕ) {f : Noise → ℝ} (hf : Measurable f) (hpos : ∀ ω, 0 ≤ f ω)
    (hone : ∀ ω, f ω ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ᵐ ω ∂noiseLaw, condExp (revealed u) noiseLaw f ω ≤ c) :
    ∀ᵐ z ∂ν.prod noiseLaw,
      condExp (productPast m u) (ν.prod noiseLaw) (fun y => f y.2) z ≤ c := by
  let : IsProbabilityMeasure noiseLaw := by
    change IsProbabilityMeasure OAI.HardSphere.DyadicSkeleton.law
    infer_instance
  have hint : Integrable f noiseLaw := by
    apply (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    exact .of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hpos ω)]; exact hone ω
  have hintp : Integrable (fun z : Ω × Noise => f z.2) (ν.prod noiseLaw) := by
    apply (integrable_const (1 : ℝ)).mono' (hf.comp measurable_snd).aestronglyMeasurable
    exact .of_forall fun z => by
      change ‖f z.2‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (hpos z.2)]
      exact hone z.2
  apply condExp_le_const_of_setLIntegral (productPast_le u) hintp (fun z => hpos z.2) c hc
  intro A hA
  have hAm := productPast_le u A hA
  have hmfun : Measurable
      (A.indicator fun z : Ω × Noise => ENNReal.ofReal (f z.2)) :=
    ((hf.comp measurable_snd).ennreal_ofReal).indicator hAm
  rw [← lintegral_indicator hAm, lintegral_prod (μ := ν) (ν := noiseLaw) _ hmfun.aemeasurable]
  calc
    _ ≤ ∫⁻ a, ENNReal.ofReal c * noiseLaw (Prod.mk a ⁻¹' A) ∂ν := by
      apply lintegral_mono
      intro a
      have hslice : MeasurableSet[revealed u] (Prod.mk a ⁻¹' A) := productPast_slice u a hA
      change (∫⁻ ω, (Prod.mk a ⁻¹' A).indicator (fun ω => ENNReal.ofReal (f ω)) ω
        ∂noiseLaw) ≤ _
      rw [lintegral_indicator (revealed_le u _ hslice)]
      exact setLIntegral_le_of_condExp (revealed_le u) hint hpos hc hb hslice
    _ = ENNReal.ofReal c * (ν.prod noiseLaw) A := by
      rw [lintegral_const_mul _ (measurable_measure_prodMk_left hAm), Measure.prod_apply hAm]

theorem conditional_prod_floor
    {Ω : Type} [m : MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    (u k : ℕ) (hk : 0 < k) (w : Fin 2 → ℤ) :
    ∀ᵐ z ∂ν.prod noiseLaw, condExp (productPast m u) (ν.prod noiseLaw)
      (fun y => if (fun j => ⌊position y.2 j (u+k) / 8⌋) = w then (1 : ℝ) else 0) z ≤
        (1024 / cvel^2) * (k : ℝ)^(-(3 : ℝ)/2) := by
  apply conditional_prod_extension ν u
    (Measurable.ite
      ((floor_position_measurable (u+k)) (measurableSet_singleton w))
      (measurable_const (a := (1 : ℝ))) (measurable_const (a := (0 : ℝ))))
    (fun ω => by split_ifs <;> norm_num) (fun ω => by split_ifs <;> norm_num)
    (by positivity) (conditional_floor u k hk w)

theorem conditional_map_bound
    {Ω Ψ : Type} [mΩ : MeasurableSpace Ω] [mΨ : MeasurableSpace Ψ]
    {μ : Measure Ω} {ν : Measure Ψ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {e : Ω → Ψ} (he : MeasurePreserving e μ ν)
    {F : MeasurableSpace Ω} {G : MeasurableSpace Ψ}
    (hF : F ≤ MeasurableSpace.comap e G) (hG : G ≤ mΨ)
    {f : Ψ → ℝ} (hf : @Measurable Ψ ℝ mΨ inferInstance f)
    (hpos : ∀ z, 0 ≤ f z) (hone : ∀ z, f z ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ᵐ z ∂ν, condExp G ν f z ≤ c) :
    ∀ᵐ z ∂μ, condExp F μ (fun y => f (e y)) z ≤ c := by
  let : MeasurableSpace Ω := mΩ
  let : MeasurableSpace Ψ := mΨ
  have hF' : F ≤ mΩ := hF.trans
    ((MeasurableSpace.comap_mono hG).trans he.measurable.comap_le)
  have hint : Integrable f ν := by
    apply (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    exact .of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hpos z)]; exact hone z
  have hint' : Integrable (fun y => f (e y)) μ := by
    apply (integrable_const (1 : ℝ)).mono' (hf.comp he.measurable).aestronglyMeasurable
    exact .of_forall fun z => by
      change ‖f (e z)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (hpos (e z))]
      exact hone (e z)
  apply condExp_le_const_of_setLIntegral hF' hint' (fun z => hpos (e z)) c hc
  intro A hA
  obtain ⟨B, hB, rfl⟩ := hF A hA
  have hBm := hG B hB
  calc
    (∫⁻ z in e ⁻¹' B, ENNReal.ofReal (f (e z)) ∂μ) =
        ∫⁻ z in B, ENNReal.ofReal (f z) ∂ν := by
      rw [← lintegral_indicator (he.measurable hBm), ← lintegral_indicator hBm]
      exact he.lintegral_comp ((hf.ennreal_ofReal).indicator hBm)
    _ ≤ ENNReal.ofReal c * ν B := setLIntegral_le_of_condExp hG hint hpos hc hb hB
    _ = ENNReal.ofReal c * μ (e ⁻¹' B) := by rw [he.measure_preimage hBm.nullMeasurableSet]

end SFLean.Full.W.RTW054
