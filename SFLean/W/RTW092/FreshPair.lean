module

public import SFLean.W.RTW092.Affine
public import OAI.Analysis.HardSphere.Paths.Index

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTW092
open SFLean.Full.Routes

lemma fresh_scale (l : ℕ) :
    OAI.HardSphere.DyadicSkeleton.freshScale l =
      cvel * (2:ℝ)^((3:ℝ)*l/4) := by
  rw [OAI.HardSphere.DyadicSkeleton.freshScale_eq_rpow,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 2
  ring

lemma revealed_le (u : ℕ) : revealed u ≤ (inferInstance : MeasurableSpace Noise) := by
  apply iSup_le
  intro q
  apply iSup_le
  intro _
  exact (measurable_pi_apply q).comap_le

lemma revealed_le_reset (u : ℕ) (j : Fin 2) (l b : ℕ) (hu : u ≤ b*2^l) :
    revealed u ≤ MeasurableSpace.comap
      (fun ω : Noise => Function.update ω (j,l,b) 0) inferInstance := by
  apply iSup_le
  intro q
  apply iSup_le
  intro hq
  refine MeasurableSpace.comap_le_comap_of_eq_comp
    (fun ω : Noise => ω q) (measurable_pi_apply q) ?_
  funext ω
  dsimp only [Function.comp_def]
  symm
  apply Function.update_of_ne
  intro he
  subst q
  exact (not_lt_of_ge hu) hq

lemma revealed_event_update (u : ℕ) (j : Fin 2) (l b : ℕ) (hu : u ≤ b*2^l)
    (A : Set Noise) (hA : MeasurableSet[revealed u] A) (ω : Noise) (t : unitInterval) :
    Function.update ω (j,l,b) t ∈ A ↔ ω ∈ A := by
  obtain ⟨B, _, hB⟩ := (revealed_le_reset u j l b hu) A hA
  rw [← hB]
  change Function.update (Function.update ω (j,l,b) t) (j,l,b) 0 ∈ B ↔
    Function.update ω (j,l,b) 0 ∈ B
  rw [Function.update_idem]

def replacePair (l b : ℕ) (ω : Noise) (t : Fin 2 → unitInterval) : Noise :=
  Function.update (Function.update ω (0,l,b) (t 0)) (1,l,b) (t 1)

lemma measurable_replacePair (l b : ℕ) :
    Measurable (fun z : Noise × (Fin 2 → unitInterval) => replacePair l b z.1 z.2) := by
  unfold replacePair
  fun_prop

lemma position_update_other (ω : Noise) (j j' : Fin 2) (hne : j' ≠ j)
    (l b n : ℕ) (t : unitInterval) :
    position (Function.update ω (j,l,b) t) j' n = position ω j' n :=
  OAI.HardSphere.DyadicSkeleton.position_update_other ω j j' hne l b n t

lemma transverse_replacePair (l b n : ℕ) (hn : (b+1)*2^l ≤ n)
    (ω : Noise) (t : Fin 2 → unitInterval) :
    transverse n (replacePair l b ω t) = fun j =>
      (cvel * (2:ℝ)^((3:ℝ)*l/4)) * (2*(t j : ℝ)-1) +
        (position ω j n - (cvel * (2:ℝ)^((3:ℝ)*l/4))*uniform ω j l b) := by
  have hs := fresh_scale l
  funext j
  fin_cases j
  · change position (Function.update (Function.update ω (0,l,b) (t 0))
      (1,l,b) (t 1)) 0 n = _
    rw [position_update_other _ 1 0 (by decide)]
    have h := OAI.HardSphere.DyadicSkeleton.position_update_future ω 0 l b n hn (t 0)
    change position (Function.update ω (0,l,b) (t 0)) 0 n - position ω 0 n =
      OAI.HardSphere.DyadicSkeleton.freshScale l *
      (2*((t 0:ℝ)-(ω (0,l,b):ℝ))) at h
    rw [hs] at h
    change _ = _ + (_ - _ * (2*(ω (0,l,b):ℝ)-1))
    norm_num at *
    linear_combination h
  · change position (Function.update (Function.update ω (0,l,b) (t 0))
      (1,l,b) (t 1)) 1 n = _
    have h := OAI.HardSphere.DyadicSkeleton.position_update_future
      (Function.update ω (0,l,b) (t 0)) 1 l b n hn (t 1)
    change position (Function.update (Function.update ω (0,l,b) (t 0))
      (1,l,b) (t 1)) 1 n - position (Function.update ω (0,l,b) (t 0)) 1 n =
      OAI.HardSphere.DyadicSkeleton.freshScale l *
      (2*((t 1:ℝ)-(Function.update ω (0,l,b) (t 0) (1,l,b):ℝ))) at h
    rw [position_update_other _ 0 1 (by decide), hs,
      Function.update_of_ne (by simp : ((1:Fin 2),l,b) ≠ (0,l,b))] at h
    change _ = _ + (_ - _ * (2*(ω (1,l,b):ℝ)-1))
    norm_num at *
    linear_combination h

lemma lintegral_pi_two (f : (Fin 2 → unitInterval) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t, f t ∂(Measure.pi fun _ : Fin 2 => (volume : Measure unitInterval))) =
      ∫⁻ x : unitInterval, ∫⁻ y : unitInterval, f ![x,y]
        ∂(volume : Measure unitInterval) ∂(volume : Measure unitInterval) := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => unitInterval)
  have h := (MeasurePreserving.symm e (measurePreserving_piFinTwo
    (fun _ : Fin 2 => (volume : Measure unitInterval)))).lintegral_comp hf
  calc
    _ = ∫⁻ z : unitInterval × unitInterval, f (e.symm z)
        ∂((volume : Measure unitInterval).prod (volume : Measure unitInterval)) := h.symm
    _ = _ := lintegral_prod _ (hf.comp e.symm.measurable).aemeasurable

lemma lintegral_replacePair (l b : ℕ) (f : Noise → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, f ω ∂noiseLaw) =
      ∫⁻ ω, ∫⁻ t, f (replacePair l b ω t)
        ∂(Measure.pi fun _ : Fin 2 => (volume : Measure unitInterval)) ∂noiseLaw := by
  have hG : Measurable (fun ω : Noise =>
      ∫⁻ y : unitInterval, f (Function.update ω (1,l,b) y)
        ∂(volume : Measure unitInterval)) := by
    apply Measurable.lintegral_prod_right
    exact hf.comp measurable_update'
  calc
    _ = ∫⁻ ω, ∫⁻ y : unitInterval, f (Function.update ω (1,l,b) y)
        ∂(volume : Measure unitInterval) ∂noiseLaw :=
      OAI.HardSphere.DyadicSkeleton.lintegral_resample (1,l,b) f hf
    _ = ∫⁻ ω, ∫⁻ x : unitInterval, ∫⁻ y : unitInterval,
        f (Function.update (Function.update ω (0,l,b) x) (1,l,b) y)
          ∂(volume : Measure unitInterval) ∂(volume : Measure unitInterval) ∂noiseLaw :=
      OAI.HardSphere.DyadicSkeleton.lintegral_resample (0,l,b) _ hG
    _ = _ := by
      apply lintegral_congr
      intro ω
      exact (lintegral_pi_two (fun t => f (replacePair l b ω t))
        (hf.comp ((measurable_replacePair l b).comp
          (measurable_const.prodMk measurable_id)))).symm

end SFLean.Full.W.RTW092
