module

public import SFLean.W.UFK16S.Evolution
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace SFLean.Full.W.UFK16S
open Contrib.HFKA05

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def evolutionProduct (P₀ P : ℝ → H →L[ℂ] H) (g : H) (t r : ℝ) : H :=
  P₀ (max 0 (t-r)) (P (max 0 r) g)

def insertionProduct (P₀ P : ℝ → H →L[ℂ] H) (B : H →L[ℂ] H)
    (g : H) (t r : ℝ) : H :=
  P₀ (max 0 (t-r)) (B (P (max 0 r) g))

theorem evolutionProduct_continuous {P₀ P : ℝ → H →L[ℂ] H} {M : ℝ}
    (hP₀ : HeatEvolutionStatement P₀ 0) (hP : HeatEvolutionStatement P M)
    (g : H) (t : ℝ) : Continuous (evolutionProduct P₀ P g t) :=
  UFK.contraction_varying_continuous hP₀ (fun r : ℝ => max 0 (t-r))
    (by fun_prop) (fun _ => le_max_left _ _) _ (hP.2.2.1 g)

theorem insertionProduct_continuous {P₀ P : ℝ → H →L[ℂ] H} {M : ℝ}
    (hP₀ : HeatEvolutionStatement P₀ 0) (hP : HeatEvolutionStatement P M)
    (B : H →L[ℂ] H) (g : H) (t : ℝ) : Continuous (insertionProduct P₀ P B g t) :=
  UFK.contraction_varying_continuous hP₀ (fun r : ℝ => max 0 (t-r))
    (by fun_prop) (fun _ => le_max_left _ _) _ (B.continuous.comp (hP.2.2.1 g))

theorem evolutionProduct_hasDeriv_right {P₀ P : ℝ → H →L[ℂ] H} {M : ℝ}
    (hP₀ : HeatEvolutionStatement P₀ 0) (hP : HeatEvolutionStatement P M)
    (B : H →L[ℂ] H)
    (hd : ∀ u : H, Tendsto (fun h : ℝ => h⁻¹ • (P₀ h u - P h u))
      (𝓝[>] 0) (𝓝 (B u)))
    (g : H) (t s : ℝ) (hs : s ∈ Ioo 0 t) :
    HasDerivWithinAt (evolutionProduct P₀ P g t)
      (-insertionProduct P₀ P B g t s) (Ioi s) s := by
  have hshift : Tendsto (fun y : ℝ => y-s) (𝓝[>] s) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [sub_self] using
        (((by fun_prop : Continuous (fun y : ℝ => y-s)).continuousAt (x := s)).tendsto.mono_left
          nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact sub_pos.mpr (show s < y from hy)
  have htime : Tendsto (fun y : ℝ => t-y) (𝓝[>] s) (𝓝 (t-s)) :=
    (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hylt : ∀ᶠ y : ℝ in 𝓝[>] s, y < t :=
    (eventually_lt_nhds hs.2).filter_mono nhdsWithin_le_nhds
  have hn : ∀ᶠ y : ℝ in 𝓝[>] s, 0 ≤ t-y :=
    hylt.mono fun _ hy => sub_nonneg.mpr hy.le
  have hlim := (contraction_apply_tendsto hP₀ htime (sub_nonneg.mpr hs.2.le)
    hn ((hd (P s g)).comp hshift)).neg
  simp only [insertionProduct, max_eq_right hs.1.le,
    max_eq_right (sub_nonneg.mpr hs.2.le)]
  apply (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl s)).mpr
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin, hylt] with y hy hyt
  have hys : 0 ≤ y-s := (sub_pos.mpr hy).le
  have hty : 0 ≤ t-y := (sub_pos.mpr hyt).le
  have hy₀ : 0 ≤ y := hs.1.le.trans hy.le
  have heP : P y g = P (y-s) (P s g) := by
    have he := hP.2.1 (y-s) s hys hs.1.le
    simpa only [sub_add_cancel, ContinuousLinearMap.comp_apply] using
      congrArg (fun A : H →L[ℂ] H => A g) he
  have heP₀ : P₀ (t-s) (P s g) = P₀ (t-y) (P₀ (y-s) (P s g)) := by
    have he := hP₀.2.1 (t-y) (y-s) hty hys
    rw [show t-y+(y-s) = t-s by ring] at he
    exact congrArg (fun A : H →L[ℂ] H => A (P s g)) he
  simp only [slope_def_module, evolutionProduct, max_eq_right hy₀,
    max_eq_right hty, max_eq_right hs.1.le,
    max_eq_right (sub_nonneg.mpr hs.2.le), heP, heP₀,
    Function.comp_def, ContinuousLinearMap.map_smul_of_tower, map_sub, smul_sub, neg_sub]

theorem duhamel_interval_of_local {P₀ P : ℝ → H →L[ℂ] H} {M : ℝ}
    (hP₀ : HeatEvolutionStatement P₀ 0) (hP : HeatEvolutionStatement P M)
    (B : H →L[ℂ] H)
    (hd : ∀ u : H, Tendsto (fun h : ℝ => h⁻¹ • (P₀ h u - P h u))
      (𝓝[>] 0) (𝓝 (B u)))
    (g : H) (t : ℝ) (ht : 0 < t) :
    P₀ t g - P t g =
      ∫ r in (0 : ℝ)..t, insertionProduct P₀ P B g t r
        ∂Operators.realLebesgue := by
  have hi : IntervalIntegrable (fun r => -insertionProduct P₀ P B g t r)
      (MeasureSpace.volume : Measure ℝ) 0 t :=
    (insertionProduct_continuous hP₀ hP B g t).neg.intervalIntegrable 0 t
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.le
    (evolutionProduct_continuous hP₀ hP g t).continuousOn
    (fun s hs => evolutionProduct_hasDeriv_right hP₀ hP B hd g t s hs) hi
  simp only [evolutionProduct, sub_self, max_self, max_eq_right ht.le, hP₀.1,
    hP.1, one_apply_eq_self, sub_zero, intervalIntegral.integral_neg] at he
  rw [OPW001.realLebesgue_eq]
  simpa only [neg_neg, neg_sub] using (congrArg Neg.neg he).symm

theorem duhamel_normalized_of_local {P₀ P : ℝ → H →L[ℂ] H} {M : ℝ}
    (hP₀ : HeatEvolutionStatement P₀ 0) (hP : HeatEvolutionStatement P M)
    (B : H →L[ℂ] H)
    (hd : ∀ u : H, Tendsto (fun h : ℝ => h⁻¹ • (P₀ h u - P h u))
      (𝓝[>] 0) (𝓝 (B u)))
    (g : H) (t : ℝ) (ht : 0 < t) :
    P₀ t g - P t g = (t : ℂ) •
      ∫ s, HFKA05.duhamelAverage P₀ P B g t s ∂Fix2.OP.timeLaw := by
  have he : (fun s : Defs.Paths.Time => insertionProduct P₀ P B g t (t*s.val)) =
      HFKA05.duhamelAverage P₀ P B g t := by
    funext s
    have hs₁ : 0 ≤ t*s.val := mul_nonneg ht.le s.property.1
    have hs₂ : 0 ≤ t-t*s.val := by nlinarith [s.property.2]
    simp only [insertionProduct, HFKA05.duhamelAverage,
      max_eq_right hs₁, max_eq_right hs₂, mul_sub, mul_one]
  rw [duhamel_interval_of_local hP₀ hP B hd g t ht,
    ← timeLaw_integral_scaled _ (insertionProduct_continuous hP₀ hP B g t), he]
  exact_mod_cast rfl

end SFLean.Full.W.UFK16S
