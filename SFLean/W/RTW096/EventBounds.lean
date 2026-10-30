module

public import SFLean.Full.Routes.ProbabilityNodes
public import OAI.Analysis.HardSphere.Paths.Index
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.RTW096

open SFLean.Full.Routes

lemma revealed_le (u : ℕ) : revealed u ≤ (inferInstance : MeasurableSpace Noise) := by
  refine iSup_le fun q => iSup_le fun _ => ?_
  exact (measurable_pi_apply q).comap_le

lemma revealed_event_update (u l b : ℕ) (hb : u ≤ b * 2^l)
    {A : Set Noise} (hA : MeasurableSet[revealed u] A)
    (j : Fin 2) (ω : Noise) (t : unitInterval) :
    Function.update ω (j,l,b) t ∈ A ↔ ω ∈ A := by
  let erase : Noise → Noise := fun z => Function.update z (j,l,b) 0
  have hm : revealed u ≤ MeasurableSpace.comap erase inferInstance := by
    refine iSup_le fun q => iSup_le fun hq => ?_
    have hne : q ≠ (j,l,b) := by
      rintro rfl
      exact (not_lt_of_ge hb) hq
    have he : (fun z : Noise => z q) = (fun z : Noise => erase z q) := by
      funext z
      simp [erase, Function.update_of_ne hne]
    rw [← measurable_iff_comap_le]
    rw [he]
    exact (measurable_pi_apply q).comp (comap_measurable erase)
  obtain ⟨B, _, hB⟩ := hm A hA
  rw [← hB]
  change erase (Function.update ω (j,l,b) t) ∈ B ↔ erase ω ∈ B
  simp [erase, Function.update_idem]

lemma condExp_event_le {Ω : Type} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    {E : Set Ω} (hE : MeasurableSet[m₀] E) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ A, MeasurableSet[m] A → μ (A ∩ E) ≤ ENNReal.ofReal C * μ A) :
    ∀ᵐ ω ∂μ, condExp m μ (fun z => if z ∈ E then (1 : ℝ) else 0) ω ≤ C := by
  have hf : Integrable (fun z => if z ∈ E then (1 : ℝ) else 0) μ := by
    exact (integrable_const (μ := μ) (1 : ℝ)).indicator hE
  apply ae_le_of_ae_le_trim (hm := hm)
  refine ae_le_of_forall_setIntegral_le
    (integrable_condExp.trim hm stronglyMeasurable_condExp)
    (integrable_const C) ?_
  intro A hA _
  rw [← setIntegral_trim hm stronglyMeasurable_condExp hA,
    ← setIntegral_trim hm stronglyMeasurable_const hA,
    setIntegral_condExp hm hf hA]
  have heq : (fun z => if z ∈ E then (1 : ℝ) else 0) = E.indicator (fun _ => 1) := by
    rfl
  rw [heq, integral_indicator (μ := μ.restrict A) (f := fun _ : Ω => (1 : ℝ)) hE,
    Measure.restrict_restrict hE, integral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one]
  have h := ENNReal.toReal_mono (by finiteness) (hbound A hA)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, measureReal_def,
    Measure.restrict_apply_univ, Set.inter_comm, mul_comm] using h

lemma dyadic_floor_of_density (hd : DyadicDensityStatement) : DyadicFloorStatement := by
  letI : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  intro u k hk w
  let B : Set (Fin 2 → ℝ) := Set.univ.pi
    (fun j => Set.Ico (8 * (w j : ℝ)) (8 * ((w j : ℝ) + 1)))
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hpos : Measurable (transverse (u+k)) :=
    measurable_pi_lambda fun j =>
      OAI.HardSphere.DyadicSkeleton.measurable_position j (u+k)
  have he : {z : Noise | (fun j => ⌊position z j (u+k)/8⌋) = w} =
      transverse (u+k) ⁻¹' B := by
    ext z
    simp [B, transverse, funext_iff, Int.floor_eq_iff,
      le_div_iff₀ (by norm_num : (0 : ℝ) < 8),
      div_lt_iff₀ (by norm_num : (0 : ℝ) < 8), mul_comm]
  have hE : MeasurableSet {z : Noise | (fun j => ⌊position z j (u+k)/8⌋) = w} :=
    he ▸ hB.preimage hpos
  have hvol : (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) B = 64 := by
    rw [Measure.pi_pi]
    simp only [Real.volume_Ico, show ∀ j : Fin 2,
      8 * ((w j : ℝ) + 1) - 8 * (w j : ℝ) = 8 from fun _ => by ring]
    norm_num
  have hbound (A : Set Noise) (hA : MeasurableSet[revealed u] A) :
      noiseLaw (A ∩ {z : Noise | (fun j => ⌊position z j (u+k)/8⌋) = w}) ≤
        ENNReal.ofReal (64 * cdensity^2 * (k:ℝ)^(-(3:ℝ)/2)) * noiseLaw A := by
    rw [he]
    have h := hd u k hk A hA B hB
    rw [hvol] at h
    convert h using 1
    rw [mul_assoc (64 : ℝ), ENNReal.ofReal_mul (by norm_num)]
    norm_num
    ring
  simpa only [Set.mem_setOf_eq] using
    condExp_event_le noiseLaw (revealed u) (revealed_le u) hE
      (64 * cdensity^2 * (k:ℝ)^(-(3:ℝ)/2)) (by positivity) hbound

end SFLean.Full.W.RTW096
