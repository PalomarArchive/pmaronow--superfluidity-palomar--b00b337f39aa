module

public import SFLean.W.AFD09.Symmetric
public import SFLean.W.AFD.Law

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD09
open SFLean.Full.Defs.Paths
open SFLean.Full.Contrib.AFD

attribute [local irreducible] euclideanField torusField symmetricField

theorem loopWeight_half_square (q : SFLean.Full.Contrib.SUPT.Job) (J : ℕ)
    (W : R3 → ℝ) (hW : SFLean.Full.Thermal.Slab.boundedField
      (SFLean.Full.Contrib.SUPT.native q).geometry W)
    (X : SFLean.Full.Thermal.Energy.Config J) :
    loopWeight q J W (configEquiv J X) =
      ∫⁻ Y, halfWeight q J W X Y * halfWeight q J W X Y
        ∂SFLean.Full.Thermal.Energy.configLaw (energy q).geometry J := by
  let L := SFLean.Full.Contrib.SUPT.length q
  let r := SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPT.native q)
  let β := SFLean.Full.Thermal.Slab.beta (SFLean.Full.Contrib.SUPT.native q)
  have hβ : 0 < β := inv_pos.mpr q.T.property
  let u : Duration := ⟨β/2, div_pos hβ (by norm_num)⟩
  have hu : (addDuration u u).val = β := by dsimp [addDuration, u]; ring
  have hh (U V : SFLean.Full.Thermal.Energy.Config J) :
      halfWeight q J W U V =
        symmetricField J L r u W (configEquiv J U) (configEquiv J V) := by
    simp only [halfWeight, symmetricField, torusField_eq]
    rfl
  have hd : loopWeight q J W (configEquiv J X) =
      symmetricField J L r (addDuration u u) W (configEquiv J X) (configEquiv J X) := by
    simp only [loopWeight, symmetricField, torusField_eq, hu]
    rfl
  have hm := measurable_symmetricField J L r u W hW.1 hW.2.1
  have hp : ∀ x (k : Fin 3 → ℤ), W (x+L.val • integerVector k) = W x := hW.2.2
  have hlaw := SFLean.Full.W.AFD.ConfigurationLawStatement_holds q J
  calc
    _ = ∫⁻ Y, symmetricField J L r u W (configEquiv J X) Y *
        symmetricField J L r u W (configEquiv J X) Y ∂startLaw J L := by
      rw [hd, symmetricField_diagonal J L r u W hW.1 hW.2.1 hp]
    _ = ∫⁻ Y, symmetricField J L r u W (configEquiv J X) (configEquiv J Y) *
        symmetricField J L r u W (configEquiv J X) (configEquiv J Y)
        ∂SFLean.Full.Thermal.Energy.configLaw (energy q).geometry J :=
      (hlaw.lintegral_comp (hm.of_uncurry_left.mul hm.of_uncurry_left)).symm
    _ = _ := by simp only [← hh]

theorem represented_row_square {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (f : A → ℝ≥0∞) (v : Lp ℂ 2 μ)
    (h : ∀ᵐ y ∂μ, f y ≠ ⊤ ∧ v y = ((f y).toReal : ℂ)) :
    (∫⁻ y, f y * f y ∂μ) = ENNReal.ofReal (‖v‖^2) := by
  calc
    _ = ∫⁻ y, ENNReal.ofReal (‖v y‖^2) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [h] with y hy
      rw [hy.2, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hy.1, pow_two]
    _ = _ := by
      rw [SFLean.Full.Contrib.CC01.HalfTrace.integral_sq_norm _ (Lp.memLp v), Lp.toLp_coeFn]

theorem FieldConvolutionStatement_holds :
    SFLean.Full.Contrib.AFD.FieldConvolutionStatement := by
  intro _hFK q _hq J _hJ _hJN W hW R hR
  filter_upwards [hR] with X hX
  rw [loopWeight_half_square q J W hW X]
  exact represented_row_square _ _ (R X) hX

end SFLean.Full.W.AFD09
