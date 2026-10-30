module

public import SFLean.Full.NCRI.AreaInputs
public import SFLean.W.PATH013.Domains
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.LNX008

open SFLean.Full.NCRI

def scaleConfiguration (N : ℕ) (s : ℝ) (X : Fin N → R3) : Fin N → R3 := s • X

def scalePath (N : ℕ) (s : ℝ) (x : ConfigurationPath N) : ConfigurationPath N := s • x

theorem measurable_scaleConfiguration (N : ℕ) (s : ℝ) :
    Measurable (scaleConfiguration N s) := (continuous_const_smul s).measurable

theorem measurable_scalePath (N : ℕ) (s : ℝ) :
    Measurable (scalePath N s) := (continuous_const_smul s).measurable

theorem measurable_scaledSample (N : ℕ) (s : ℝ) :
    Measurable (scaledSample s : Sample N → Sample N) :=
  measurable_fst.prodMk ((measurable_scalePath N s).comp measurable_snd)

def jacobian (N : ℕ) (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (s ^ (3 * N))

theorem jacobian_ne_zero (N : ℕ) {s : ℝ} (hs : 0 < s) : jacobian N s ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (pow_pos hs _)).ne'

theorem jacobian_ne_top (N : ℕ) (s : ℝ) : jacobian N s ≠ ⊤ := ENNReal.ofReal_ne_top

theorem configurationLebesgue_scale (N : ℕ) (s : ℝ) (hs : 0 < s) :
    (SFLean.Full.Defs.Paths.configurationLebesgue N).map (scaleConfiguration N s) =
      (jacobian N s)⁻¹ • SFLean.Full.Defs.Paths.configurationLebesgue N := by
  letI : (SFLean.Full.Defs.Paths.configurationLebesgue N).IsAddHaarMeasure := by
    unfold SFLean.Full.Defs.Paths.configurationLebesgue SFLean.Full.Defs.Paths.euclideanLebesgue
    infer_instance
  have hdim : Module.finrank ℝ (SFLean.Full.Defs.Paths.Start N) = 3 * N := by
    simp [SFLean.Full.Defs.Paths.Start, SFLean.Full.Defs.Paths.R3,
      Module.finrank_pi_fintype, mul_comm]
  change Measure.map (s • ·) _ = _
  simpa [jacobian, hdim,
    abs_of_pos (inv_pos.mpr (pow_pos hs _)), ENNReal.ofReal_inv_of_pos (pow_pos hs _)] using
    Measure.map_addHaar_smul (SFLean.Full.Defs.Paths.configurationLebesgue N) hs.ne'

theorem mem_dilate_scale (Ω : Set R3) (L : Length) (s : ℝ) (hs : 0 < s) (x : R3) :
    s • x ∈ dilate L Ω ↔ x ∈ dilate (scaleLength s hs L) Ω := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    refine ⟨y, hy, ?_⟩
    apply (smul_right_injective (M := R3) hs.ne')
    change s • ((L.val / s) • y) = s • x
    rw [smul_smul, mul_div_cancel₀ _ hs.ne']
    exact hxy
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, hy, ?_⟩
    change L.val • y = s • ((L.val / s) • y)
    rw [smul_smul, mul_div_cancel₀ _ hs.ne']

theorem mem_configuration_scale (Ω : Set R3) (N : ℕ) (L : Length)
    (a s : ℝ) (hs : 0 < s) (X : Fin N → R3) :
    scaleConfiguration N s X ∈ configuration Ω N L a ↔
      X ∈ configuration Ω N (scaleLength s hs L) (a/s) := by
  change ((∀ i, s • X i ∈ dilate L Ω) ∧
    ∀ i j, i ≠ j → a < ‖s • X i - s • X j‖) ↔ _
  simp only [mem_dilate_scale Ω L s hs, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos hs, ← div_lt_iff₀ hs, mul_comm s]
  rfl

theorem configuration_restrict_scale (Ω : Set R3) (N : ℕ) (L : Length)
    (a s : ℝ) (hs : 0 < s) (hΩ : IsOpen Ω) :
    ((SFLean.Full.Defs.Paths.configurationLebesgue N).restrict
      (configuration Ω N (scaleLength s hs L) (a/s))).map (scaleConfiguration N s) =
      (jacobian N s)⁻¹ • (SFLean.Full.Defs.Paths.configurationLebesgue N).restrict
        (configuration Ω N L a) := by
  have hp : scaleConfiguration N s ⁻¹' configuration Ω N L a =
      configuration Ω N (scaleLength s hs L) (a/s) := by
    ext X
    exact mem_configuration_scale Ω N L a s hs X
  have hm : MeasurableSet (configuration Ω N L a) :=
    (SFLean.Full.W.PATH013.isOpen_containerAllowed N L a Ω hΩ).measurableSet
  rw [← hp, ← Measure.restrict_map (measurable_scaleConfiguration N s) hm,
    configurationLebesgue_scale N s hs, Measure.restrict_smul]

theorem survival_scale (Ω : Set R3) (N : ℕ) (L : Length)
    (a s : ℝ) (hs : 0 < s) (x : ConfigurationPath N) :
    scalePath N s x ∈ SFLean.Full.Defs.Paths.containerSurvives N L a Ω ↔
      x ∈ SFLean.Full.Defs.Paths.containerSurvives N (scaleLength s hs L) (a/s) Ω := by
  change (∀ t, scaleConfiguration N s (x t) ∈ configuration Ω N L a) ↔
    ∀ t, x t ∈ configuration Ω N (scaleLength s hs L) (a/s)
  exact forall_congr' (fun t => mem_configuration_scale Ω N L a s hs (x t))

end SFLean.Full.W.LNX008
