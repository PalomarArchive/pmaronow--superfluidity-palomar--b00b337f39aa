module

public import SFLean.W.LNX008.Bridges
public import SFLean.W.ARW040.Rotation

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.LNX008

open SFLean.Full.NCRI
open SFLean.Full.Defs.Paths (Start euclideanBridge containerSectorLaw rawContainerBose
  containerPartition containerBose containerSurvives)

theorem map_bind {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (κ : A → Measure B) (hκ : Measurable κ)
    (f : B → C) (hf : Measurable f) :
    (μ.bind κ).map f = μ.bind (fun x => (κ x).map f) := by
  unfold Measure.bind
  rw [← Measure.join_map_map hf, Measure.map_map (Measure.measurable_map f hf) hκ]
  rfl

theorem bind_map {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (f : A → B) (hf : Measurable f)
    (κ : B → Measure C) (hκ : Measurable κ) :
    (μ.map f).bind κ = μ.bind (fun x => κ (f x)) := by
  unfold Measure.bind
  rw [Measure.map_map hκ hf]
  rfl

theorem bind_right_smul {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (κ : A → Measure B) (hκ : Measurable κ) (c : ℝ≥0∞) :
    μ.bind (fun x => c • κ x) = c • μ.bind κ := by
  have hc : Measurable (fun x => c • κ x) := by
    apply Measure.measurable_of_measurable_coe
    intro E hE
    simpa only [Measure.smul_apply, smul_eq_mul, Function.comp_def] using
      ((Measure.measurable_coe hE).comp hκ).const_mul c
  ext E hE
  rw [Measure.bind_apply hE hc.aemeasurable, Measure.smul_apply,
    Measure.bind_apply hE hκ.aemeasurable]
  simp only [Measure.smul_apply, smul_eq_mul]
  exact lintegral_const_mul c ((Measure.measurable_coe hE).comp hκ)

def tag (N : ℕ) (π : Equiv.Perm (Fin N)) : ConfigurationPath N → Sample N :=
  fun x => (⟨π, π.bijective⟩, x)

theorem measurable_tag (N : ℕ) (π : Equiv.Perm (Fin N)) : Measurable (tag N π) :=
  measurable_const.prodMk measurable_id

def sectorKernel (N : ℕ) (t : Duration) (π : Equiv.Perm (Fin N))
    (X : Start N) : Measure (Sample N) :=
  (euclideanBridge N t X (fun i => X (π i))).map (tag N π)

theorem measurable_sectorKernel (N : ℕ) (t : Duration) (π : Equiv.Perm (Fin N)) :
    Measurable (sectorKernel N t π) := by
  exact SFLean.Full.W.ARW040.measurable_sector_kernel
    SFLean.Full.W.PATH008.EuclideanKernelMeasurableStatement_holds N t π

theorem sectorKernel_scale (N : ℕ) (s : ℝ) (hs : 0 < s) (t u : Duration)
    (htu : t.val = s^2*u.val) (π : Equiv.Perm (Fin N)) (X : Start N) :
    (sectorKernel N u π X).map (scaledSample s) =
      jacobian N s • sectorKernel N t π (scaleConfiguration N s X) := by
  unfold sectorKernel
  rw [Measure.map_map (measurable_scaledSample N s) (measurable_tag N π)]
  change (euclideanBridge N u X (fun i => X (π i))).map
    (tag N π ∘ scalePath N s) = _
  rw [← Measure.map_map (measurable_tag N π) (measurable_scalePath N s),
    euclideanBridge_scale N s hs t u htu X (fun i => X (π i)),
    Measure.map_smul _ (measurable_tag N π).aemeasurable]
  rfl

theorem containerSectorLaw_scale (Ω : Set R3) (N : ℕ) (L : Length)
    (a s : ℝ) (hs : 0 < s) (hΩ : IsOpen Ω) (t u : Duration)
    (htu : t.val = s^2*u.val) (π : Equiv.Perm (Fin N)) :
    (containerSectorLaw N (scaleLength s hs L) (a/s) Ω u π).map (scaledSample s) =
      containerSectorLaw N L a Ω t π := by
  change (((SFLean.Full.Defs.Paths.configurationLebesgue N).restrict
      (configuration Ω N (scaleLength s hs L) (a/s))).bind (sectorKernel N u π)).map
        (scaledSample s) =
      ((SFLean.Full.Defs.Paths.configurationLebesgue N).restrict
        (configuration Ω N L a)).bind (sectorKernel N t π)
  rw [map_bind _ _ (measurable_sectorKernel N u π) _ (measurable_scaledSample N s)]
  simp_rw [sectorKernel_scale N s hs t u htu π]
  rw [bind_right_smul _ (fun X => sectorKernel N t π (scaleConfiguration N s X))
      (by exact (measurable_sectorKernel N t π).comp (measurable_scaleConfiguration N s))
      (jacobian N s),
    ← bind_map _ _ (measurable_scaleConfiguration N s) _ (measurable_sectorKernel N t π),
    configuration_restrict_scale Ω N L a s hs hΩ,
    Measure.bind_smul _ _ (measurable_sectorKernel N t π).aemeasurable,
    smul_smul, ENNReal.mul_inv_cancel (jacobian_ne_zero N hs) (jacobian_ne_top N s), one_smul]

theorem rawContainerBose_scale (Ω : Set R3) (N : ℕ) (L : Length)
    (a s : ℝ) (hs : 0 < s) (hΩ : IsOpen Ω) (t u : Duration)
    (htu : t.val = s^2*u.val) :
    (rawContainerBose N (scaleLength s hs L) (a/s) Ω u).map (scaledSample s) =
      rawContainerBose N L a Ω t := by
  have hevent : (scaledSample s : Sample N → Sample N) ⁻¹'
      {x | x.2 ∈ containerSurvives N L a Ω} =
      {x | x.2 ∈ containerSurvives N (scaleLength s hs L) (a/s) Ω} := by
    ext x
    exact survival_scale Ω N L a s hs x.2
  have hm : MeasurableSet {x : Sample N | x.2 ∈ containerSurvives N L a Ω} :=
    ((SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hΩ).2.measurableSet).preimage
      measurable_snd
  unfold rawContainerBose
  rw [Measure.map_smul _ (measurable_scaledSample N s).aemeasurable,
    ← hevent, ← Measure.restrict_map (measurable_scaledSample N s) hm,
    Measure.map_sum (measurable_scaledSample N s).aemeasurable]
  simp_rw [containerSectorLaw_scale Ω N L a s hs hΩ t u htu]

theorem containerBose_scale (Ω : Set R3) (N : ℕ) (L : Length)
    (a s : ℝ) (hs : 0 < s) (hΩ : IsOpen Ω) (t u : Duration)
    (htu : t.val = s^2*u.val) :
    (containerBose N (scaleLength s hs L) (a/s) Ω u).map (scaledSample s) =
      containerBose N L a Ω t := by
  have hmass : containerPartition N (scaleLength s hs L) (a/s) Ω u =
      containerPartition N L a Ω t := by
    have h := congrArg (fun μ : Measure (Sample N) => μ univ)
      (rawContainerBose_scale Ω N L a s hs hΩ t u htu)
    simpa only [containerPartition, Measure.map_apply (measurable_scaledSample N s)
      MeasurableSet.univ, preimage_univ] using h
  rw [containerBose, Measure.map_smul _ (measurable_scaledSample N s).aemeasurable,
    hmass, rawContainerBose_scale Ω N L a s hs hΩ t u htu]
  rfl

theorem dilation_law : DilationLawStatement := by
  intro Ω N L a T hΩ _ _ _ s hs
  apply (containerBose_scale Ω N L a s hs hΩ.1 (beta T)
    (beta (scaleTemperature s hs T)) ?_).symm
  change T.val⁻¹ = s^2 * (s^2*T.val)⁻¹
  field_simp [hs.ne']

end SFLean.Full.W.LNX008
