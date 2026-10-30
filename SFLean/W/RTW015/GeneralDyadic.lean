module

public import SFLean.W.RTW015.Canonical

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW015

lemma independent_joint_map {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → Noise) (G : MeasurableSpace Ω) (hG : G ≤ m)
    (hp : IsProbabilityMeasure μ) (hN : @Measurable Ω Noise m inferInstance N)
    (hind : ∀ A : Set Ω, MeasurableSet[G] A → ∀ E : Set Noise, MeasurableSet E →
      μ (A ∩ N ⁻¹' E) = μ A * noiseLaw E) :
    @Measure.map Ω (Ω × Noise) m (@MeasurableSpace.prod Ω Noise G inferInstance)
      (fun ω => (ω,N ω)) μ =
    @Measure.prod Ω Noise G inferInstance (μ.trim hG) noiseLaw := by
  let _ : IsProbabilityMeasure μ := hp
  let _ : IsProbabilityMeasure noiseLaw := by
    change IsProbabilityMeasure OAI.HardSphere.DyadicSkeleton.law
    infer_instance
  have hJ : @Measurable Ω (Ω × Noise) m
      (@MeasurableSpace.prod Ω Noise G inferInstance) (fun ω => (ω,N ω)) :=
    (measurable_id'' hG).prodMk hN
  symm
  apply Measure.prod_eq
  intro A E hA hE
  rw [Measure.map_apply hJ (hA.prod hE), trim_measurableSet_eq hG hA]
  exact hind A hA E hE

lemma past_event_factor {Ω : Type} (G : MeasurableSpace Ω) (N : Ω → Noise) (u : ℕ)
    (A : Set Ω) (hA : MeasurableSet[dyadicPast G N u] A) :
    ∃ B : Set (Ω × Noise),
      @MeasurableSet (Ω × Noise) (@MeasurableSpace.prod Ω Noise G (revealed u)) B ∧
      (fun ω => (ω,N ω)) ⁻¹' B = A := by
  have hm : MeasurableSpace.comap (fun ω => (ω,N ω))
      (@MeasurableSpace.prod Ω Noise G (revealed u)) = dyadicPast G N u := by
    change MeasurableSpace.comap (fun ω => (ω,N ω))
      (MeasurableSpace.comap Prod.fst G ⊔ MeasurableSpace.comap Prod.snd (revealed u)) = _
    simp only [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, Function.comp_def]
    rw [show (fun x : Ω => x) = id from rfl, MeasurableSpace.comap_id]
    rfl
  rw [← hm] at hA
  exact hA

lemma product_domination {Ω : Type} [m : MeasurableSpace Ω] (ν : Measure Ω)
    (u k : ℕ) (hk : 1 ≤ k) (B : Set (Ω × Noise))
    (hB : @MeasurableSet (Ω × Noise) (@MeasurableSpace.prod Ω Noise m (revealed u)) B)
    (E : Set (Fin 2 → ℝ)) (hE : MeasurableSet E) :
    (ν.prod noiseLaw) (B ∩ (fun z => transverse (u+k) z.2) ⁻¹' E) ≤
      ENNReal.ofReal (cdensity^2 * (k : ℝ)^(-(3 : ℝ)/2)) * (ν.prod noiseLaw) B * planeLaw E := by
  let _ : IsProbabilityMeasure noiseLaw := by
    change IsProbabilityMeasure OAI.HardSphere.DyadicSkeleton.law
    infer_instance
  have hfull : @MeasurableSpace.prod Ω Noise m (revealed u) ≤
      (inferInstance : MeasurableSpace (Ω × Noise)) :=
    sup_le le_sup_left ((MeasurableSpace.comap_mono (revealed_le u)).trans le_sup_right)
  have hBm : MeasurableSet B := hfull B hB
  have hZ : Measurable (fun z : Ω × Noise => transverse (u+k) z.2) := by
    exact (measurable_pi_iff.mpr fun j =>
      OAI.HardSphere.DyadicSkeleton.measurable_position j (u+k)).comp measurable_snd
  rw [Measure.prod_apply (hBm.inter (hE.preimage hZ)), Measure.prod_apply hBm]
  have hsec : Measurable (fun x : Ω => noiseLaw (Prod.mk x ⁻¹' B)) :=
    measurable_measure_prodMk_left hBm
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (cdensity^2 * (k : ℝ)^(-(3 : ℝ)/2)) *
        noiseLaw (Prod.mk x ⁻¹' B) * planeLaw E ∂ν := by
      apply lintegral_mono
      intro x
      exact canonical_domination u k hk (Prod.mk x ⁻¹' B)
        (hB.preimage measurable_prodMk_left) E hE
    _ = ∫⁻ x, noiseLaw (Prod.mk x ⁻¹' B) *
        (ENNReal.ofReal (cdensity^2 * (k : ℝ)^(-(3 : ℝ)/2)) * planeLaw E) ∂ν := by
      apply lintegral_congr
      intro x
      ring
    _ = _ := by rw [lintegral_mul_const _ hsec]; ring

theorem GeneralDyadicDominationStatement_holds :
    SFLean.Full.Routes.GeneralDyadicDominationStatement := by
  intro Ω m μ N G hctx u k hk A hA E hE
  rcases hctx with ⟨hp,hN,_hmap,hG,hind⟩
  let P : @Measure (Ω × Noise) (@MeasurableSpace.prod Ω Noise G inferInstance) :=
    @Measure.prod Ω Noise G inferInstance (μ.trim hG) noiseLaw
  have hJ : @Measurable Ω (Ω × Noise) m
      (@MeasurableSpace.prod Ω Noise G inferInstance) (fun ω => (ω,N ω)) :=
    (measurable_id'' hG).prodMk hN
  have hmap := @independent_joint_map Ω m μ N G hG hp hN hind
  obtain ⟨B,hB,hBA⟩ := past_event_factor G N u A hA
  have hfull : @MeasurableSpace.prod Ω Noise G (revealed u) ≤
      @MeasurableSpace.prod Ω Noise G inferInstance :=
    sup_le le_sup_left ((MeasurableSpace.comap_mono (revealed_le u)).trans le_sup_right)
  have hBm := hfull B hB
  have hZ : @Measurable (Ω × Noise) (Fin 2 → ℝ)
      (@MeasurableSpace.prod Ω Noise G inferInstance) inferInstance
      (fun z => transverse (u+k) z.2) :=
    (measurable_pi_iff.mpr fun j =>
      OAI.HardSphere.DyadicSkeleton.measurable_position j (u+k)).comp measurable_snd
  have hPB : P B = μ A := by
    change (@Measure.prod Ω Noise G inferInstance (μ.trim hG) noiseLaw) B = _
    rw [← hmap, Measure.map_apply hJ hBm, hBA]
  have hPBE : P (B ∩ (fun z => transverse (u+k) z.2) ⁻¹' E) =
      μ (A ∩ (fun ω => transverse (u+k) (N ω)) ⁻¹' E) := by
    change (@Measure.prod Ω Noise G inferInstance (μ.trim hG) noiseLaw) _ = _
    rw [← hmap, Measure.map_apply hJ (hBm.inter (hE.preimage hZ)), Set.preimage_inter, hBA]
    rfl
  have h := @product_domination Ω G (μ.trim hG) u k hk B hB E hE
  change P (B ∩ (fun z => transverse (u+k) z.2) ⁻¹' E) ≤
    ENNReal.ofReal (cdensity^2 * (k : ℝ)^(-(3 : ℝ)/2)) * P B * planeLaw E at h
  rwa [hPBE, hPB] at h

end SFLean.Full.W.RTW015
