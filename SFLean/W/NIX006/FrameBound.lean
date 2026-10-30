module

public import SFLean.Full.Normal.FrameNodes
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.NIX006

open SFLean.Full.Operators SFLean.Full.Normal

theorem singleLaw_finite (L : Length) : IsFiniteMeasure (singleLaw L) := by
  have : IsLocallyFiniteMeasure realLebesgue := by
    unfold realLebesgue
    infer_instance
  have : IsFiniteMeasure (realLebesgue.restrict (Ico 0 L.val)) :=
    isFiniteMeasure_restrict.mpr measure_Ico_lt_top.ne
  have : IsFiniteMeasure (circleLaw L) := by
    unfold circleLaw
    infer_instance
  unfold singleLaw
  infer_instance

theorem torusLaw_finite (n : ℕ) (L : Length) : IsFiniteMeasure (torusLaw n L) := by
  have := singleLaw_finite L
  change IsFiniteMeasure (Measure.pi (fun _ : Fin n => singleLaw L))
  infer_instance

theorem lintegral_norm_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (u : Lp ℂ 2 μ) :
    (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) ∂μ) = ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((Lp.memLp u).integrable_norm_pow (by decide))
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  congr 1
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner u u)]
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

theorem insert_measurePreserving (n : ℕ) (L : Length) :
    MeasurePreserving (fun z : Configuration n L × Torus L => Normal.insert z.1 z.2)
      ((torusLaw n L).prod (singleLaw L)) (torusLaw (n + 1) L) := by
  have := singleLaw_finite L
  have := torusLaw_finite n L
  have h := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => singleLaw L) 0).symm
  have hc := h.comp (Measure.measurePreserving_swap (μ := torusLaw n L) (ν := singleLaw L))
  simpa [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, Fin.insertNth_zero, Normal.insert, torusLaw, singleLaw] using hc

theorem insert_lintegral_norm_sq (n : ℕ) (L : Length) (u : TorusL2 (n + 1) L) :
    (∫⁻ X, ∫⁻ y, ENNReal.ofReal (‖u (Normal.insert X y)‖ ^ 2)
      ∂singleLaw L ∂torusLaw n L) = ENNReal.ofReal (‖u‖ ^ 2) := by
  have := singleLaw_finite L
  have := torusLaw_finite n L
  let F := fun Z => ENNReal.ofReal (‖u Z‖ ^ 2)
  have hF : AEMeasurable F (torusLaw (n + 1) L) :=
    (Lp.aestronglyMeasurable u).norm.aemeasurable.pow_const 2 |>.ennreal_ofReal
  have hp := insert_measurePreserving n L
  have hcomp := hF.comp_quasiMeasurePreserving hp.quasiMeasurePreserving
  calc
    _ = ∫⁻ z : Configuration n L × Torus L, F (Normal.insert z.1 z.2)
        ∂(torusLaw n L).prod (singleLaw L) := (lintegral_prod _ hcomp).symm
    _ = ∫⁻ Z, F Z ∂torusLaw (n + 1) L := by
      rw [← hp.map_eq]
      exact (lintegral_map' (hp.map_eq.symm ▸ hF) hp.measurable.aemeasurable).symm
    _ = _ := lintegral_norm_sq _ u

theorem FrameBoundAssemblyStatement_holds :
    SFLean.Full.Normal.FrameBoundAssemblyStatement := by
  intro hid hnorm n hn L a ha hex hne u
  have hV : 0 < L.val ^ 3 := pow_pos L.property _
  have hd : 0 < 1 - exclusion n L a := sub_pos.mpr hex
  let c : ℝ := 1 / (L.val ^ 3 * (1 - exclusion n L a))
  have hc : 0 < c := one_div_pos.mpr (mul_pos hV hd)
  rw [hid n hn L a ha hex hne u]
  calc
    _ ≤ ENNReal.ofReal (L.val ^ 3) *
        ∫⁻ X, ∫⁻ y, ENNReal.ofReal
          (c * ‖(u : TorusL2 (n + 1) L) (Normal.insert X y)‖ ^ 2)
          ∂singleLaw L ∂torusLaw n L := by
      apply mul_le_mul_right
      apply lintegral_mono
      intro X
      apply lintegral_mono
      intro y
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        ((hnorm n L a ha hex X).2.2 y).2 (sq_nonneg _))
    _ = ENNReal.ofReal (L.val ^ 3) *
        (ENNReal.ofReal c * ENNReal.ofReal (‖(u : TorusL2 (n + 1) L)‖ ^ 2)) := by
      simp_rw [ENNReal.ofReal_mul hc.le,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [insert_lintegral_norm_sq]
    _ = _ := by
      rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul hV.le]
      congr 1
      dsimp [c]
      field_simp [ne_of_gt L.property]

end SFLean.Full.W.NIX006
