module

public import SFLean.W.RTW092.FreshPair

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTW092
open SFLean.Full.Routes

lemma measurable_transverse (n : ℕ) : Measurable (transverse n) := by
  apply measurable_pi_iff.mpr
  intro j
  exact OAI.HardSphere.DyadicSkeleton.measurable_position j n

lemma fresh_pair_bound (l b n : ℕ) (hn : (b+1)*2^l ≤ n)
    (ω : Noise) (E : Set (Fin 2 → ℝ)) (hE : MeasurableSet E) :
    (Measure.pi fun _ : Fin 2 => (volume : Measure unitInterval))
      {t | transverse n (replacePair l b ω t) ∈ E} ≤
    ENNReal.ofReal ((2*cvel*(2:ℝ)^((3:ℝ)*l/4))⁻¹)^2 *
      (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) E := by
  simp_rw [transverse_replacePair l b n hn]
  have ha : 0 < cvel * (2:ℝ)^((3:ℝ)*l/4) :=
    mul_pos OAI.HardSphere.DyadicSkeleton.cvel_pos (Real.rpow_pos_of_pos (by norm_num) _)
  simpa only [mul_assoc] using AffineRectangleStatement_holds _ ha
    (fun j => position ω j n - (cvel * (2:ℝ)^((3:ℝ)*l/4))*uniform ω j l b) E hE

theorem ResampledRectangleStatement_holds : SFLean.Full.Routes.ResampledRectangleStatement := by
  intro u k l b _ hu hn A hA E hE
  have hAm : MeasurableSet A := revealed_le u A hA
  have hB : MeasurableSet (transverse (u+k) ⁻¹' E) :=
    hE.preimage (measurable_transverse (u+k))
  let f : Noise → ℝ≥0∞ := (A ∩ transverse (u+k) ⁻¹' E).indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator (hAm.inter hB)
  let C := ENNReal.ofReal ((2*cvel*(2:ℝ)^((3:ℝ)*l/4))⁻¹)^2 *
    (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) E
  have hmem (ω : Noise) (t : Fin 2 → unitInterval) :
      replacePair l b ω t ∈ A ↔ ω ∈ A := by
    unfold replacePair
    rw [revealed_event_update u 1 l b hu A hA,
      revealed_event_update u 0 l b hu A hA]
  have hinner (ω : Noise) :
      (∫⁻ t, f (replacePair l b ω t)
        ∂(Measure.pi fun _ : Fin 2 => (volume : Measure unitInterval))) ≤
      A.indicator (fun _ => C) ω := by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      have he : (fun t => f (replacePair l b ω t)) =
          {t | transverse (u+k) (replacePair l b ω t) ∈ E}.indicator
            (fun _ => (1:ℝ≥0∞)) := by
        funext t
        simp only [f, Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage,
          hmem, hω, true_and, Set.mem_ofPred_eq]
      rw [he]
      have hm : MeasurableSet {t | transverse (u+k) (replacePair l b ω t) ∈ E} :=
        hE.preimage ((measurable_transverse (u+k)).comp
          ((measurable_replacePair l b).comp (measurable_const.prodMk measurable_id)))
      exact (lintegral_indicator_one hm).le.trans (fresh_pair_bound l b (u+k) hn ω E hE)
    · have he : (fun t => f (replacePair l b ω t)) = fun _ => 0 := by
        funext t
        simp only [f, Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage,
          hmem, hω, false_and, ite_false]
      rw [he, lintegral_zero, Set.indicator_of_notMem hω]
  calc
    noiseLaw (A ∩ transverse (u+k) ⁻¹' E) = ∫⁻ ω, f ω ∂noiseLaw :=
      (lintegral_indicator_one (hAm.inter hB)).symm
    _ = ∫⁻ ω, ∫⁻ t, f (replacePair l b ω t)
        ∂(Measure.pi fun _ : Fin 2 => (volume : Measure unitInterval)) ∂noiseLaw :=
      lintegral_replacePair l b f hf
    _ ≤ ∫⁻ ω, A.indicator (fun _ => C) ω ∂noiseLaw := lintegral_mono hinner
    _ = C * noiseLaw A := lintegral_indicator_const hAm C
    _ = _ := by dsimp [C]; ring

end SFLean.Full.W.RTW092
