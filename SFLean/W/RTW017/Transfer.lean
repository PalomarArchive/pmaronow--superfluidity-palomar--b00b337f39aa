module

public import SFLean.W.RTW017.Floor
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.RTW017

open SFLean.Full.Routes

theorem conditional_atom_bound {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : MeasurableSpace Ω) (hF : F ≤ m)
    (S : Set Ω) (hS : MeasurableSet[m] S) (c : ℝ) (hc : 0 ≤ c)
    (hb : ∀ A, MeasurableSet[F] A → μ (A ∩ S) ≤ ENNReal.ofReal c * μ A) :
    ∀ᵐ ω ∂μ, condExp F μ (S.indicator (fun _ => (1:ℝ))) ω ≤ c := by
  have hf : Integrable (S.indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const 1).indicator hS
  have hg : StronglyMeasurable[F] (condExp F μ (S.indicator (fun _ => (1:ℝ)))) :=
    stronglyMeasurable_condExp
  have hgi : Integrable (condExp F μ (S.indicator (fun _ => (1:ℝ)))) μ :=
    integrable_condExp
  apply ae_le_of_ae_le_trim (hm := hF)
  apply ae_le_of_forall_setIntegral_le (Integrable.trim hF hgi hg) (integrable_const c)
  intro A hA _
  rw [← setIntegral_trim hF hg hA, setIntegral_condExp hF hf hA,
    ← setIntegral_trim hF stronglyMeasurable_const hA,
    setIntegral_indicator hS, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  have he := ENNReal.toReal_mono (by finiteness) (hb A hA)
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, measureReal_def, mul_comm] using he

theorem noise_joint_law {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) (N : Ω → Noise) (G : MeasurableSpace Ω)
    (hctx : @noiseContext Ω m μ N G) :
    @Measure.map Ω (Ω × Noise) m (G.prod inferInstance) (fun ω => (ω,N ω)) μ =
      @Measure.prod Ω Noise G inferInstance (μ.trim hctx.2.2.2.1) noiseLaw := by
  have : @IsProbabilityMeasure Ω m μ := hctx.1
  have : IsProbabilityMeasure noiseLaw := by
    change IsProbabilityMeasure OAI.HardSphere.DyadicSkeleton.law
    infer_instance
  have hT : Measurable[m, G.prod inferInstance] (fun ω => (ω,N ω)) :=
    (measurable_id.mono le_rfl hctx.2.2.2.1).prodMk hctx.2.1
  refine (@Measure.prod_eq Ω Noise G inferInstance (μ.trim hctx.2.2.2.1)
    inferInstance noiseLaw inferInstance _ ?_).symm
  intro A E hA hE
  rw [Measure.map_apply hT (hA.prod hE), trim_measurableSet_eq _ hA]
  exact hctx.2.2.2.2 A hA E hE

theorem independent_past_bound {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) (N : Ω → Noise) (G : MeasurableSpace Ω)
    (hctx : @noiseContext Ω m μ N G) (u : ℕ)
    (S : Set Noise) (hS : MeasurableSet S) (c : ℝ≥0∞)
    (hb : ∀ B, MeasurableSet[revealed u] B → noiseLaw (B ∩ S) ≤ c * noiseLaw B)
    (A : Set Ω) (hA : MeasurableSet[dyadicPast G N u] A) :
    μ (A ∩ N ⁻¹' S) ≤ c * μ A := by
  have : @IsProbabilityMeasure Ω m μ := hctx.1
  have : IsProbabilityMeasure noiseLaw := by
    change IsProbabilityMeasure OAI.HardSphere.DyadicSkeleton.law
    infer_instance
  let T : Ω → Ω × Noise := fun ω => (ω,N ω)
  let ν : @Measure Ω G := μ.trim hctx.2.2.2.1
  have hT : Measurable[m, G.prod inferInstance] T :=
    (measurable_id.mono le_rfl hctx.2.2.2.1).prodMk hctx.2.1
  have he : MeasurableSpace.comap T (G.prod (revealed u)) = dyadicPast G N u := by
    simp only [MeasurableSpace.prod, MeasurableSpace.comap_sup,
      MeasurableSpace.comap_comp, Function.comp_def, T, dyadicPast]
    change MeasurableSpace.comap id G ⊔ MeasurableSpace.comap N (revealed u) = _
    rw [MeasurableSpace.comap_id]
  obtain ⟨B,hB,hBA⟩ := (show MeasurableSet[MeasurableSpace.comap T
    (G.prod (revealed u))] A by rw [he]; exact hA)
  have hp : G.prod (revealed u) ≤ G.prod inferInstance :=
    sup_le_sup le_rfl (MeasurableSpace.comap_mono (revealed_le u))
  have hBm : MeasurableSet[G.prod inferInstance] B := hp B hB
  have hm (D : Set (Ω × Noise)) (hD : MeasurableSet[G.prod inferInstance] D) :
      μ (T ⁻¹' D) = ν.prod noiseLaw D := by
    rw [← Measure.map_apply hT hD, @noise_joint_law Ω m μ N G hctx]
  rw [← hBA]
  change μ (T ⁻¹' (B ∩ Prod.snd ⁻¹' S)) ≤ c * μ (T ⁻¹' B)
  rw [hm _ (hBm.inter (hS.preimage measurable_snd)), hm _ hBm,
    Measure.prod_apply (hBm.inter (hS.preimage measurable_snd)), Measure.prod_apply hBm]
  calc
    _ ≤ ∫⁻ ω, c * noiseLaw (Prod.mk ω ⁻¹' B) ∂ν := by
      apply lintegral_mono
      intro ω
      exact hb _ (hB.preimage (@measurable_prodMk_left Ω Noise G (revealed u) ω))
    _ = _ := lintegral_const_mul c (measurable_measure_prodMk_left hBm)

theorem GeneralDyadicFloorStatement_holds :
    SFLean.Full.Routes.GeneralDyadicFloorStatement := by
  intro Ω m μ N G hctx u k hk w
  have : @IsProbabilityMeasure Ω m μ := hctx.1
  have hF : dyadicPast G N u ≤ m :=
    sup_le hctx.2.2.2.1
      ((MeasurableSpace.comap_mono (revealed_le u)).trans hctx.2.1.comap_le)
  have hS : MeasurableSet[m] (N ⁻¹' floorAtom (u+k) w) :=
    hctx.2.1 (measurable_floorAtom (u+k) w)
  have hc : 0 ≤ 64*cdensity^2*(k:ℝ)^(-(3:ℝ)/2) := by positivity
  have h := @conditional_atom_bound Ω m μ inferInstance (dyadicPast G N u) hF
    (N ⁻¹' floorAtom (u+k) w) hS (64*cdensity^2*(k:ℝ)^(-(3:ℝ)/2)) hc
    (fun A hA => @independent_past_bound Ω m μ N G hctx u
      (floorAtom (u+k) w) (measurable_floorAtom (u+k) w)
      (ENNReal.ofReal (64*cdensity^2*(k:ℝ)^(-(3:ℝ)/2)))
      (canonical_atom_bound u k hk w) A hA)
  have he : (N ⁻¹' floorAtom (u+k) w).indicator (fun _ => (1:ℝ)) =
      (fun a => if (fun j => ⌊position (N a) j (u+k)/8⌋) = w then (1:ℝ) else 0) := by
    funext a
    simp only [Set.indicator_apply, Set.mem_preimage, floorAtom, Set.mem_ofPred_eq]
  rw [he] at h
  exact h

end SFLean.Full.W.RTW017
