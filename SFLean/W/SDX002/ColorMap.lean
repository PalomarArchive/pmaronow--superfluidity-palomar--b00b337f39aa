module

public import SFLean.Full.Thermal.Sandwich.Colors
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SDX002

variable {α : Type*} [MeasurableSpace α]

/-- Extension by zero from a measurable restricted law. -/
def zeroExtendL2 (μ : Measure α) (s : Set α) (hs : MeasurableSet s) :
    Lp ℂ 2 (μ.restrict s) →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => ((memLp_indicator_iff_restrict hs).2 (Lp.memLp f)).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        have h := (ae_eq_restrict_iff_indicator_ae_eq hs).1 (Lp.coeFn_add f g)
        filter_upwards [h] with x hx
        by_cases hxs : x ∈ s
        · simpa [hxs] using hx
        · simp [hxs]
      map_smul' := fun c f => by
        rw [← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        have h := (ae_eq_restrict_iff_indicator_ae_eq hs).1 (Lp.coeFn_smul c f)
        filter_upwards [h] with x hx
        by_cases hxs : x ∈ s
        · simpa [hxs] using hx
        · simp [hxs] }
    1 (fun f => by
      change ‖((memLp_indicator_iff_restrict hs).2 (Lp.memLp f)).toLp _‖ ≤ _
      rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hs, one_mul]
      exact le_rfl)

theorem zeroExtendL2_coe (μ : Measure α) (s : Set α) (hs : MeasurableSet s)
    (f : Lp ℂ 2 (μ.restrict s)) : zeroExtendL2 μ s hs f =ᵐ[μ] s.indicator f :=
  ((memLp_indicator_iff_restrict hs).2 (Lp.memLp f)).coeFn_toLp

/-- Restriction to a sector, as a complex continuous linear map. -/
def restrictL2 (μ : Measure α) (s : Set α) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (μ.restrict s) :=
  LinearMap.mkContinuous
    { toFun := fun f => ((Lp.memLp f).mono_measure Measure.restrict_le_self).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        exact ae_restrict_of_ae (Lp.coeFn_add f g)
      map_smul' := fun c f => by
        rw [← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        exact ae_restrict_of_ae (Lp.coeFn_smul c f) }
    1 (fun f => by
      change ‖((Lp.memLp f).mono_measure Measure.restrict_le_self).toLp _‖ ≤ _
      rw [Lp.norm_toLp, one_mul, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_mono_measure f Measure.restrict_le_self))

theorem restrictL2_coe (μ : Measure α) (s : Set α) (f : Lp ℂ 2 μ) :
    restrictL2 μ s f =ᵐ[μ.restrict s] f :=
  ((Lp.memLp f).mono_measure Measure.restrict_le_self).coeFn_toLp

/-- Multiplication by a bounded measurable complex function on L2. -/
def boundedMulL2 (μ : Measure α) (g : α → ℂ) (hg : Measurable g)
    (M : ℝ) (hM : ∀ x, ‖g x‖ ≤ M) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2
    ((memLp_top_of_bound hg.aestronglyMeasurable M (.of_forall hM)).toLp g)

theorem boundedMulL2_coe (μ : Measure α) (g : α → ℂ) (hg : Measurable g)
    (M : ℝ) (hM : ∀ x, ‖g x‖ ≤ M) (f : Lp ℂ 2 μ) :
    boundedMulL2 μ g hg M hM f =ᵐ[μ] fun x => g x * f x := by
  let v : Lp ℂ ∞ μ := (memLp_top_of_bound hg.aestronglyMeasurable M (.of_forall hM)).toLp g
  have hv : v =ᵐ[μ] g :=
    (memLp_top_of_bound hg.aestronglyMeasurable M (.of_forall hM)).coeFn_toLp
  have hh := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) v f
  filter_upwards [hh, hv] with x hx hvx
  change ((ContinuousLinearMap.mul ℂ ℂ).holder 2 v f) x = _
  simpa only [ContinuousLinearMap.mul_apply', hvx] using hx

/-- A bounded multiplier between two restricted L2 spaces, with zero extension first. -/
def sectorL2Map (μ : Measure α) (s : Set α) (hs : MeasurableSet s) (t : Set α)
    (g : α → ℂ) (hg : Measurable g) (M : ℝ) (hM : ∀ x, ‖g x‖ ≤ M) :
    Lp ℂ 2 (μ.restrict s) →L[ℂ] Lp ℂ 2 (μ.restrict t) :=
  ((restrictL2 μ t).comp (boundedMulL2 μ g hg M hM)).comp (zeroExtendL2 μ s hs)

theorem sectorL2Map_coe (μ : Measure α) (s : Set α) (hs : MeasurableSet s)
    (t : Set α) (g : α → ℂ) (hg : Measurable g) (M : ℝ) (hM : ∀ x, ‖g x‖ ≤ M)
    (f : Lp ℂ 2 (μ.restrict s)) :
    sectorL2Map μ s hs t g hg M hM f =ᵐ[μ.restrict t]
      fun x => g x * s.indicator f x := by
  filter_upwards [restrictL2_coe μ t (boundedMulL2 μ g hg M hM (zeroExtendL2 μ s hs f)),
    (boundedMulL2_coe μ g hg M hM (zeroExtendL2 μ s hs f)).restrict,
    (zeroExtendL2_coe μ s hs f).restrict] with x hr hm hz
  exact hr.trans (hm.trans (congrArg (g x * ·) hz))

open SFLean.Full.Thermal.Sandwich

variable {X : Type*} [MeasurableSpace X] {N C : ℕ}

/-- Every finite color amplitude is measurable. -/
theorem colorAmplitude_measurable (B : ColorGeometry X N C)
    (hm : ∀ n, Measurable (B.cutoff n)) (σ : Assignment N C) :
    Measurable (colorAmplitude B σ) := by
  classical
  unfold colorAmplitude
  apply Finset.measurable_prod
  intro i _
  cases σ i with
  | none => exact measurable_const
  | some n => exact measurable_const.mul ((hm n).comp (measurable_pi_apply i))

/-- Finite products of bounded cutoff factors have a uniform bound. -/
theorem colorAmplitude_bounded (B : ColorGeometry X N C)
    (hb : ∀ n, ∃ R : ℝ, ∀ x, |B.cutoff n x| ≤ R) (σ : Assignment N C) :
    ∃ M : ℝ, ∀ x, |colorAmplitude B σ x| ≤ M := by
  classical
  choose R hR using hb
  refine ⟨∏ i, match σ i with
    | none => 1
    | some n => |Real.sqrt (B.weight n)| * R n, ?_⟩
  intro x
  rw [colorAmplitude, Finset.abs_prod]
  apply Finset.prod_le_prod₀
  · intro i _
    exact abs_nonneg _
  · intro i _
    cases hσ : σ i with
    | none => simp
    | some n =>
      simpa only [abs_mul] using
        mul_le_mul_of_nonneg_left (hR n (x i)) (abs_nonneg (Real.sqrt (B.weight n)))

/-- The bounded labelled color map with the frozen sectorwise formula. -/
theorem LabelledColorMapStatement_holds (B : ColorGeometry X N C) :
    SFLean.Full.Thermal.Sandwich.LabelledColorMapStatement B := by
  classical
  intro hB
  obtain ⟨_, hm, hb, _, hs, _⟩ := hB
  have hb' : ∀ σ : Assignment N C, ∃ M : ℝ, ∀ x, |colorAmplitude B σ x| ≤ M :=
    fun σ => colorAmplitude_bounded B hb σ
  choose M hM using hb'
  have hM' (σ : Assignment N C) (x : Configuration X N) :
      ‖(colorAmplitude B σ x : ℂ)‖ ≤ M σ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hM σ x
  let T (σ : Assignment N C) : OriginalLabelled B →L[ℂ]
      Lp ℂ 2 (B.law.restrict (colorAllowed B σ)) :=
    sectorL2Map B.law (originalAllowed B) hs (colorAllowed B σ)
      (fun x => (colorAmplitude B σ x : ℂ))
      (colorAmplitude_measurable B hm σ).complex_ofReal (M σ) (hM' σ)
  let V : OriginalLabelled B →L[ℂ] ColoredLabelled B :=
    (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi T)
  refine ⟨V, ?_⟩
  intro f σ
  change T σ f =ᵐ[B.law.restrict (colorAllowed B σ)]
    fun x => (colorAmplitude B σ x : ℂ) * (originalAllowed B).indicator f x
  exact sectorL2Map_coe B.law (originalAllowed B) hs (colorAllowed B σ)
    (fun x => (colorAmplitude B σ x : ℂ))
    (colorAmplitude_measurable B hm σ).complex_ofReal (M σ) (hM' σ) f

end SFLean.Full.W.SDX002
