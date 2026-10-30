module

public import SFLean.Full.Torus.DilationNodes
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

/-! Spatial dilation of the named torus measures and its normalized L² pullback. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.LTX003

open SFLean.Full.Operators SFLean.Full.Torus

def scaleCircle (L s : Length) (x : AddCircle L.val) : AddCircle (scaledSide L s).val :=
  (((AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0 x).val / s.val : ℝ) :
    AddCircle (scaledSide L s).val)

theorem scaleCircle_measurable (L s : Length) : Measurable (scaleCircle L s) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  exact AddCircle.measurable_mk'.comp
    ((measurable_subtype_coe.comp (AddCircle.measurableEquivIco L.val 0).measurable).div_const s.val)

theorem circleLaw_finite (L : Length) : IsFiniteMeasure (circleLaw L) := by
  let : IsFiniteMeasureOnCompacts realLebesgue := by dsimp [realLebesgue]; infer_instance
  let : IsFiniteMeasure (realLebesgue.restrict (Ico 0 L.val)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono Ico_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
  dsimp [circleLaw]
  infer_instance

theorem realLaw_map_div (L s : Length) :
    (realLebesgue.restrict (Ico 0 L.val)).map (fun x : ℝ => x / s.val) =
      ENNReal.ofReal s.val • realLebesgue.restrict (Ico 0 (L.val / s.val)) := by
  let : realLebesgue.IsAddHaarMeasure := by dsimp [realLebesgue]; infer_instance
  have hpre : (fun x : ℝ => x / s.val) ⁻¹' Ico 0 (L.val / s.val) = Ico 0 L.val := by
    ext x
    simp only [mem_preimage, mem_Ico, div_nonneg_iff, s.property.le,
      not_le_of_gt s.property, and_true, and_false, or_false,
      div_lt_div_iff_of_pos_right s.property]
  have hmap : realLebesgue.map (fun x : ℝ => x / s.val) =
      ENNReal.ofReal s.val • realLebesgue := by
    simpa only [smul_eq_mul, mul_comm, div_eq_mul_inv, Module.finrank_self, pow_one,
      inv_inv, abs_of_pos s.property] using
      (Measure.map_addHaar_smul realLebesgue (inv_ne_zero s.property.ne'))
  calc
    _ = (realLebesgue.map (fun x : ℝ => x / s.val)).restrict
        (Ico 0 (L.val / s.val)) := by
      rw [Measure.restrict_map (show Measurable (fun x : ℝ => x / s.val) from
        measurable_id.div_const s.val) measurableSet_Ico, hpre]
    _ = _ := by rw [hmap, Measure.restrict_smul]

theorem scaleCircle_map (L s : Length) :
    (circleLaw L).map (scaleCircle L s) = ENNReal.ofReal s.val • circleLaw (scaledSide L s) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  have hcomp : (scaleCircle L s ∘ fun x : ℝ => (x : AddCircle L.val))
      =ᵐ[realLebesgue.restrict (Ico 0 L.val)]
      (fun x : ℝ => ((x / s.val : ℝ) : AddCircle (scaledSide L s).val)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    dsimp [Function.comp, scaleCircle]
    rw [AddCircle.equivIco_coe_eq (p := L.val) (a := 0) (by simpa using hx)]
  rw [circleLaw, Measure.map_map (scaleCircle_measurable L s) AddCircle.measurable_mk',
    Measure.map_congr hcomp]
  change (realLebesgue.restrict (Ico 0 L.val)).map
      ((fun x : ℝ => (x : AddCircle (scaledSide L s).val)) ∘ (fun x : ℝ => x / s.val)) = _
  rw [← Measure.map_map (show Measurable (fun x : ℝ =>
      (x : AddCircle (scaledSide L s).val)) from AddCircle.measurable_mk')
    (show Measurable (fun x : ℝ => x / s.val) from measurable_id.div_const s.val),
    realLaw_map_div, Measure.map_smul]
  · rfl
  · exact AddCircle.measurable_mk'.aemeasurable

theorem pi_const_smul {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)]
    (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    Measure.pi (fun i => c • μ i) = c ^ Fintype.card ι • Measure.pi μ := by
  let : ∀ i, IsFiniteMeasure (c • μ i) := fun i => Measure.smul_finite (μ i) hc
  apply Measure.pi_eq
  intro t _
  simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem scaleConfig_measurable (N : ℕ) (L s : Length) :
    Measurable (scaleConfig N L s) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro c
  exact (scaleCircle_measurable L s).comp
    ((measurable_pi_apply c).comp (measurable_pi_apply i))

theorem scaleConfig_map (N : ℕ) (L s : Length) :
    (torusLaw N L).map (scaleConfig N L s) =
      ENNReal.ofReal s.val ^ (3 * N) • torusLaw N (scaledSide L s) := by
  let : IsFiniteMeasure (circleLaw L) := circleLaw_finite L
  let : IsFiniteMeasure (circleLaw (scaledSide L s)) := circleLaw_finite (scaledSide L s)
  have hpoint : Measurable (fun X : Torus L => fun c => scaleCircle L s (X c)) :=
    Measurable.of_eval fun c => (scaleCircle_measurable L s).comp (measurable_pi_apply c)
  have hmap : (Measure.pi (fun _ : Fin 3 => circleLaw L)).map
      (fun X : Torus L => fun c => scaleCircle L s (X c)) =
      ENNReal.ofReal s.val ^ 3 • Measure.pi (fun _ : Fin 3 => circleLaw (scaledSide L s)) := by
    rw [Measure.pi_map_pi (fun _ => (scaleCircle_measurable L s).aemeasurable)]
    simp_rw [scaleCircle_map]
    simpa only [Fintype.card_fin] using
      pi_const_smul (fun _ : Fin 3 => circleLaw (scaledSide L s))
        (ENNReal.ofReal s.val) ENNReal.ofReal_ne_top
  change (Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin 3 => circleLaw L))).map
      (fun X : Configuration N L => fun i c => scaleCircle L s (X i c)) = _
  rw [Measure.pi_map_pi (fun _ => hpoint.aemeasurable)]
  simp_rw [hmap]
  rw [pi_const_smul _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  simp only [Fintype.card_fin, ← pow_mul, torusLaw]

theorem dilationAmplitude_enorm (N : ℕ) (s : Length) :
    ‖(dilationAmplitude N s : ℂ)‖ₑ = ENNReal.ofReal (dilationAmplitude N s) := by
  have ha : 0 < dilationAmplitude N s := Real.rpow_pos_of_pos s.property _
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]

theorem dilationAmplitude_jacobian (N : ℕ) (s : Length) :
    ENNReal.ofReal (dilationAmplitude N s) *
      (ENNReal.ofReal s.val ^ (3 * N)) ^ (1 / 2 : ℝ) = 1 := by
  rw [dilationAmplitude, ← ENNReal.ofReal_rpow_of_pos s.property,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_add _ _ (ENNReal.ofReal_ne_zero_iff.mpr s.property)
      ENNReal.ofReal_ne_top]
  norm_num
  ring_nf
  simp

theorem L2DilationStatement_holds : SFLean.Full.Torus.L2DilationStatement := by
  intro N L s f _ hLp
  have hLp' : MemLp f 2 ((torusLaw N L).map (scaleConfig N L s)) := by
    rw [scaleConfig_map]
    exact hLp.smul_measure (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hcomp := hLp'.comp_of_map (scaleConfig_measurable N L s).aemeasurable
  refine ⟨hcomp.const_mul (dilationAmplitude N s : ℂ), ?_⟩
  change eLpNorm ((dilationAmplitude N s : ℂ) • (f ∘ scaleConfig N L s)) 2
    (torusLaw N L) = _
  rw [eLpNorm_const_smul, ← eLpNorm_map_measure hLp'.aestronglyMeasurable
      (scaleConfig_measurable N L s).aemeasurable, scaleConfig_map,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num),
    dilationAmplitude_enorm]
  have hp : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
  rw [hp, smul_eq_mul, ← mul_assoc, dilationAmplitude_jacobian, one_mul]

end SFLean.Full.W.LTX003
