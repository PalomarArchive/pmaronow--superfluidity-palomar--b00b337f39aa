module

public import SFLean.W.RTW018.PastPeriodic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.RTW018

open SFLean.Full.Routes

lemma joint_noise_law {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → Noise) (G : MeasurableSpace Ω) (hcontext : @noiseContext Ω m μ N G) :
    @Measure.map Ω (Ω × Noise) m (MeasurableSpace.prod G inferInstance)
        (fun ω => (ω, N ω)) μ =
      (μ.trim hcontext.2.2.2.1).prod noiseLaw := by
  rcases hcontext with ⟨hμ,hN,hlaw,hG,hind⟩
  haveI : IsProbabilityMeasure μ := hμ
  haveI : IsProbabilityMeasure noiseLaw := by
    change IsProbabilityMeasure OAI.HardSphere.DyadicSkeleton.law
    infer_instance
  have hid : @Measurable Ω Ω m G id := measurable_id'' hG
  have hpair : @Measurable Ω (Ω × Noise) m (MeasurableSpace.prod G inferInstance)
      (fun ω => (ω,N ω)) := hid.prodMk hN
  apply (Measure.prod_eq fun A E hA hE => ?_).symm
  rw [Measure.map_apply hpair (hA.prod hE), trim_measurableSet_eq hG hA]
  change μ (A ∩ N ⁻¹' E) = μ A * noiseLaw E
  exact hind A hA E hE

lemma product_event_domination {α : Type} [M : MeasurableSpace α]
    (ν : Measure α) (u : ℕ) (E : Set Noise) (hE : MeasurableSet E) (c : ℝ≥0∞)
    (hcanonical : ∀ A, MeasurableSet[revealed u] A →
      noiseLaw (A ∩ E) ≤ c * noiseLaw A)
    (B : Set (α × Noise)) (hB : MeasurableSet[MeasurableSpace.prod M (revealed u)] B) :
    ν.prod noiseLaw (B ∩ Prod.snd ⁻¹' E) ≤ c * ν.prod noiseLaw B := by
  haveI : IsProbabilityMeasure noiseLaw := by
    change IsProbabilityMeasure OAI.HardSphere.DyadicSkeleton.law
    infer_instance
  have hBfull : MeasurableSet B :=
    (show MeasurableSpace.prod M (revealed u) ≤
      MeasurableSpace.prod M inferInstance from
        sup_le_sup le_rfl (MeasurableSpace.comap_mono (revealed_le u))) B hB
  rw [Measure.prod_apply (hBfull.inter (measurable_snd hE)), Measure.prod_apply hBfull]
  calc
    _ ≤ ∫⁻ a, c * noiseLaw (Prod.mk a ⁻¹' B) ∂ν := by
      apply lintegral_mono
      intro a
      have hsec : MeasurableSet[revealed u] (Prod.mk a ⁻¹' B) :=
        @measurable_prodMk_left α Noise M (revealed u) a B hB
      exact hcanonical (Prod.mk a ⁻¹' B) hsec
    _ = _ := lintegral_const_mul c (measurable_measure_prodMk_left hBfull)

lemma independent_extension_domination {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) (N : Ω → Noise) (G : MeasurableSpace Ω)
    (hcontext : @noiseContext Ω m μ N G) (u : ℕ)
    (E : Set Noise) (hE : MeasurableSet E) (c : ℝ≥0∞)
    (hcanonical : ∀ B, MeasurableSet[revealed u] B →
      noiseLaw (B ∩ E) ≤ c * noiseLaw B)
    (A : Set Ω) (hA : MeasurableSet[dyadicPast G N u] A) :
    μ (A ∩ N ⁻¹' E) ≤ c * μ A := by
  have hG : G ≤ m := hcontext.2.2.2.1
  have hN : @Measurable Ω Noise m inferInstance N := hcontext.2.1
  let T : Ω → Ω × Noise := fun ω => (ω,N ω)
  have hT : @Measurable Ω (Ω × Noise) m (MeasurableSpace.prod G inferInstance) T :=
    (measurable_id'' hG).prodMk hN
  have he : MeasurableSpace.comap T (MeasurableSpace.prod G (revealed u)) =
      dyadicPast G N u := by
    simp only [MeasurableSpace.prod, MeasurableSpace.comap_sup,
      MeasurableSpace.comap_comp, T, Function.comp_def, dyadicPast]
    change MeasurableSpace.comap id G ⊔ MeasurableSpace.comap N (revealed u) = _
    rw [MeasurableSpace.comap_id]
  have hAc : MeasurableSet[MeasurableSpace.comap T
      (MeasurableSpace.prod G (revealed u))] A := by rwa [he]
  obtain ⟨B,hB,hBA⟩ := hAc
  have hBfull : MeasurableSet[MeasurableSpace.prod G inferInstance] B :=
    (show MeasurableSpace.prod G (revealed u) ≤
      MeasurableSpace.prod G inferInstance from
        sup_le_sup le_rfl (MeasurableSpace.comap_mono (revealed_le u))) B hB
  have hmap := @joint_noise_law Ω m μ N G hcontext
  have hb := @product_event_domination Ω G (μ.trim hG) u E hE c hcanonical B hB
  rw [← hmap, Measure.map_apply hT (hBfull.inter
    (@measurable_snd Ω Noise G inferInstance E hE)), Measure.map_apply hT hBfull] at hb
  have hpre : T ⁻¹' (B ∩ Prod.snd ⁻¹' E) = A ∩ N ⁻¹' E := by
    rw [Set.preimage_inter, hBA]
    rfl
  simpa only [hpre, hBA] using hb

end SFLean.Full.W.RTW018
