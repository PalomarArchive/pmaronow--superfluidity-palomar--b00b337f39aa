module

public import SFLean.W.NIX004.Transport

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.NIX004
open SFLean.Full.Operators SFLean.Full.Normal

/-- Parseval with probability normalization, transported from the unit torus. -/
theorem probability_parseval (L : Length) (f : Torus L → ℂ)
    (hf : MemLp f 2 (probabilityLaw L)) :
    (∑' p : Fin 3 → ℤ,
      ENNReal.ofReal (‖∫ y, star (character L p y) * f y ∂probabilityLaw L‖ ^ 2)) =
      ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂probabilityLaw L := by
  let g : UnitAddTorus (Fin 3) → ℂ := f ∘ torusScale L
  have hg : MemLp g 2 (probabilityLaw ⟨1, zero_lt_one⟩) :=
    hf.comp_measurePreserving (torusScale_preserving L)
  have hc (p : Fin 3 → ℤ) :
      UnitAddTorus.mFourierCoeff (hg.toLp g) p =
        ∫ y, star (character L p y) * f y ∂probabilityLaw L := by
    calc
      _ = ∫ x, star (UnitAddTorus.mFourier p x) * g x
          ∂probabilityLaw ⟨1, zero_lt_one⟩ := by
        apply integral_congr_ae
        filter_upwards [hg.coeFn_toLp] with x hx
        simp only [UnitAddTorus.mFourier_neg, smul_eq_mul, hx]
        rfl
      _ = _ := by
        simpa only [g, Function.comp_apply, character_torusScale] using
          (torusScale_preserving L).integral_comp'
            (fun y => star (character L p y) * f y)
  have hn : (∫ x, ‖(hg.toLp g) x‖ ^ 2 ∂probabilityLaw ⟨1, zero_lt_one⟩) =
      ∫ y, ‖f y‖ ^ 2 ∂probabilityLaw L := by
    calc
      _ = ∫ x, ‖g x‖ ^ 2 ∂probabilityLaw ⟨1, zero_lt_one⟩ := by
        apply integral_congr_ae
        filter_upwards [hg.coeFn_toLp] with x hx
        rw [hx]
      _ = _ := (torusScale_preserving L).integral_comp' (fun y => ‖f y‖ ^ 2)
  have hs : HasSum (fun p => ‖UnitAddTorus.mFourierCoeff (hg.toLp g) p‖ ^ 2)
      (∫ x, ‖(hg.toLp g) x‖ ^ 2 ∂probabilityLaw ⟨1, zero_lt_one⟩) :=
    UnitAddTorus.hasSum_sq_mFourierCoeff (hg.toLp g)
  simp only [hc, hn] at hs
  rw [← ofReal_integral_eq_lintegral_ofReal hf.norm.integrable_sq
    (Filter.Eventually.of_forall (fun y => sq_nonneg ‖f y‖))]
  rw [← hs.tsum_eq]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun p => sq_nonneg _) hs.summable).symm

/-- Every Fourier mode contributes, with the exact physical volume factor. -/
theorem FourierParsevalStatement_holds : SFLean.Full.Normal.FourierParsevalStatement := by
  intro L f hf
  have hV : 0 < L.val ^ 3 := pow_pos L.property _
  have hzero : ENNReal.ofReal (L.val ^ 3) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hV
  have hprob : MemLp f 2 (probabilityLaw L) := by
    have h := hf.smul_measure (c := (ENNReal.ofReal (L.val ^ 3))⁻¹)
      (ENNReal.inv_ne_top.mpr hzero)
    rw [singleLaw_eq_smul, smul_smul,
      ENNReal.inv_mul_cancel hzero ENNReal.ofReal_ne_top, one_smul] at h
    exact h
  have hc (p : Fin 3 → ℤ) :
      ENNReal.ofReal (‖∫ y, star (character L p y) * f y ∂singleLaw L‖ ^ 2) =
        ENNReal.ofReal ((L.val ^ 3) ^ 2) *
          ENNReal.ofReal (‖∫ y, star (character L p y) * f y ∂probabilityLaw L‖ ^ 2) := by
    rw [singleLaw_eq_smul, integral_smul_measure,
      ENNReal.toReal_ofReal hV.le, norm_smul, Real.norm_eq_abs, abs_of_pos hV,
      mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [hc]
  rw [ENNReal.tsum_mul_left, probability_parseval L f hprob,
    singleLaw_eq_smul, lintegral_smul_measure, ENNReal.ofReal_pow hV.le, pow_two,
    smul_eq_mul, mul_assoc]

end SFLean.Full.W.NIX004
