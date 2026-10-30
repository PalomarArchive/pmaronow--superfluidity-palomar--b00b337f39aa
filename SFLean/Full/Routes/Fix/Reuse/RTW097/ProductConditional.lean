module

-- Reused proof work from RTW097.
public import SFLean.Full.Routes.Splits
public import SFLean.Full.Routes.DonorProofs
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW097

theorem condExp_snd_product {Ω Λ : Type*} (F : MeasurableSpace Λ) [mΩ : MeasurableSpace Ω]
    [mΛ : MeasurableSpace Λ] (ν : Measure Ω) (μ : Measure Λ)
    [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hF : F ≤ mΛ) (f : Λ → ℝ) (hf : Integrable f μ) :
    condExp (m₀ := mΩ.prod mΛ) (mΩ.prod F) (ν.prod μ)
      (fun z => f z.2) =ᵐ[ν.prod μ] fun z => condExp F μ f z.2 := by
  have hP : mΩ.prod F ≤ mΩ.prod mΛ := by
    exact sup_le measurable_fst.comap_le
      ((MeasurableSpace.comap_mono hF).trans measurable_snd.comap_le)
  have hg : Integrable (fun z : Ω × Λ => condExp F μ f z.2) (ν.prod μ) :=
    integrable_condExp.comp_snd ν
  apply (ae_eq_condExp_of_forall_setIntegral_eq hP (hf.comp_snd ν)
    (fun _ _ _ => hg.integrableOn) ?_ ?_).symm
  · intro A hA _
    have hA' : MeasurableSet A := hP A hA
    rw [← integral_indicator hA', ← integral_indicator hA',
      integral_prod _ (hg.indicator hA'),
      integral_prod _ ((hf.comp_snd ν).indicator hA')]
    apply integral_congr_ae
    filter_upwards with x
    have hs : MeasurableSet[F] (Prod.mk x ⁻¹' A) :=
      @measurable_prodMk_left Ω Λ mΩ F x A hA
    simpa only [← Set.indicator_comp_right, integral_indicator (hF _ hs),
      Function.comp_def] using setIntegral_condExp hF hf hs
  · exact (stronglyMeasurable_condExp.comp_measurable
      (@measurable_snd Ω Λ mΩ F)).aestronglyMeasurable

theorem revealed_le (u : ℕ) : SFLean.Full.Routes.revealed u ≤
    (inferInstance : MeasurableSpace SFLean.Full.Routes.Noise) := by
  unfold SFLean.Full.Routes.revealed
  exact iSup_le fun q => iSup_le fun _ => (measurable_pi_apply q).comap_le

theorem periodic_atom_integrable (n K : ℕ) (w : Fin 2 → ZMod K) :
    Integrable (fun z : SFLean.Full.Routes.Noise =>
      if (fun j => (⌊SFLean.Full.Routes.position z j n⌋ : ZMod K)) = w then
        (1 : ℝ) else 0) SFLean.Full.Routes.noiseLaw := by
  have : IsProbabilityMeasure SFLean.Full.Routes.noiseLaw :=
    SFLean.Full.Routes.noiseLaw_proved.1
  have hp : Measurable (fun z : SFLean.Full.Routes.Noise =>
      fun j => ⌊SFLean.Full.Routes.position z j n⌋) := by
    apply Measurable.of_eval
    intro j
    exact (OAI.HardSphere.DyadicSkeleton.measurable_position j n).floor
  have hs : MeasurableSet {z : SFLean.Full.Routes.Noise |
      (fun j => (⌊SFLean.Full.Routes.position z j n⌋ : ZMod K)) = w} :=
    (Set.to_countable {a : Fin 2 → ℤ | (fun j => (a j : ZMod K)) = w}).measurableSet.preimage hp
  convert (integrable_const (μ := SFLean.Full.Routes.noiseLaw) (1 : ℝ)).indicator hs using 1
  funext z
  simp [Set.indicator]

theorem periodicIndependentPast_of_dyadicPeriodic
    (h : SFLean.Full.Routes.DyadicPeriodicStatement) :
    SFLean.Full.Routes.PeriodicIndependentPastStatement := by
  intro Ω m ν hν u k K hk hkK w
  have : IsProbabilityMeasure ν := hν
  have : IsProbabilityMeasure SFLean.Full.Routes.noiseLaw :=
    SFLean.Full.Routes.noiseLaw_proved.1
  let f : SFLean.Full.Routes.Noise → ℝ := fun z =>
    if (fun j => (⌊SFLean.Full.Routes.position z j (u+k)⌋ : ZMod K)) = w then 1 else 0
  have hf : Integrable f SFLean.Full.Routes.noiseLaw := periodic_atom_integrable (u+k) K w
  have hc := condExp_snd_product (SFLean.Full.Routes.revealed u) ν
    SFLean.Full.Routes.noiseLaw (revealed_le u) f hf
  have hb : ∀ᵐ z ∂ν.prod SFLean.Full.Routes.noiseLaw,
      condExp (SFLean.Full.Routes.revealed u) SFLean.Full.Routes.noiseLaw f z.2 ≤
        4 * SFLean.Full.Routes.cdensity ^ 2 * (k : ℝ) ^ (-(3 : ℝ) / 2) :=
    Measure.quasiMeasurePreserving_snd.ae (h u k K hk hkK w)
  filter_upwards [hc, hb] with z hz hz'
  exact hz.trans_le hz'

theorem dyadicPeriodic_of_periodicIndependentPast
    (h : SFLean.Full.Routes.PeriodicIndependentPastStatement) :
    SFLean.Full.Routes.DyadicPeriodicStatement := by
  intro u k K hk hkK w
  let ν : Measure Unit := Measure.dirac ()
  have : IsProbabilityMeasure ν := by
    dsimp [ν]
    infer_instance
  have : IsProbabilityMeasure SFLean.Full.Routes.noiseLaw :=
    SFLean.Full.Routes.noiseLaw_proved.1
  let f : SFLean.Full.Routes.Noise → ℝ := fun z =>
    if (fun j => (⌊SFLean.Full.Routes.position z j (u+k)⌋ : ZMod K)) = w then 1 else 0
  have hf : Integrable f SFLean.Full.Routes.noiseLaw := periodic_atom_integrable (u+k) K w
  have hc := condExp_snd_product (SFLean.Full.Routes.revealed u) ν
    SFLean.Full.Routes.noiseLaw (revealed_le u) f hf
  have hb := h Unit ν inferInstance u k K hk hkK w
  have hp : ∀ᵐ z ∂ν.prod SFLean.Full.Routes.noiseLaw,
      condExp (SFLean.Full.Routes.revealed u) SFLean.Full.Routes.noiseLaw f z.2 ≤
        4 * SFLean.Full.Routes.cdensity ^ 2 * (k : ℝ) ^ (-(3 : ℝ) / 2) := by
    filter_upwards [hc, hb] with z hz hz'
    exact hz.symm.trans_le hz'
  obtain ⟨_, hx⟩ := (Measure.ae_ae_of_ae_prod hp).exists
  exact hx

theorem periodicIndependentPast_iff_dyadicPeriodic :
    SFLean.Full.Routes.PeriodicIndependentPastStatement ↔
      SFLean.Full.Routes.DyadicPeriodicStatement :=
  ⟨dyadicPeriodic_of_periodicIndependentPast, periodicIndependentPast_of_dyadicPeriodic⟩

end SFLean.Full.Routes.Fix.Reuse.RTW097
