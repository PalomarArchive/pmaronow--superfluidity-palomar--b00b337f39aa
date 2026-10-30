module

public import SFLean.Full.Normal.GeometryNodes
public import SFLean.Full.Normal.ProjectionSlice
public import SFLean.Full.Normal.WeakNodes

@[expose] public section

/-! A normalization slice for the actual finite-minimum orbital and its actual weak derivative fibers. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SFLean.Full.Normal
open SFLean.Full.Operators

def OrbitalUnitStatement : Prop :=
  OrbitalMassStatement → ∀ (n : ℕ) (L : Length) (a : ℝ), 0 < a → exclusion n L a < 1 →
    ∀ X, Integrable (fun y => orbital n L a X y ^ 2) (singleLaw L) ∧
      (∫ y, orbital n L a X y ^ 2 ∂singleLaw L) = 1

theorem orbital_unit : OrbitalUnitStatement := by
  intro hmass n L a ha he X
  obtain ⟨hi, hlo, _hhi⟩ := hmass n L a ha he X
  have hm : 0 < orbitalMass n L a X := (sub_pos.mpr he).trans_le hlo
  have heq : (fun y => orbital n L a X y ^ 2) =
      fun y => rawOrbital n L a X y ^ 2 / orbitalMass n L a X := by
    funext y
    rw [orbital, div_pow, Real.sq_sqrt hm.le]
  rw [heq]
  refine ⟨hi.div_const _, ?_⟩
  rw [integral_div]
  exact div_self hm.ne'

theorem real_l2_norm_sq (L : Length) (f : Lp ℝ 2 (singleLaw L)) :
    ‖f‖ ^ 2 = ∫ y, f y ^ 2 ∂singleLaw L := by
  calc
    ‖f‖ ^ 2 = inner ℝ f f := (real_inner_self_eq_norm_sq f).symm
    _ = ∫ y, inner ℝ (f y) (f y) ∂singleLaw L := L2.inner_def _ _
    _ = ∫ y, f y ^ 2 ∂singleLaw L := by
      congr 1
      funext y
      simp [Real.norm_eq_abs]

/-- The formula is an L² equality of weak derivative fibers, not a pointwise smoothness assumption. -/
def ActualNormalizationSliceStatement : Prop :=
  OrbitalMassStatement → ∀ (n : ℕ) (L : Length) (a : ℝ), 0 < a → exclusion n L a < 1 →
    HasWeakGradient (n + 1) L (rawFunction n L a) (rawGradient n L a) →
    HasWeakGradient (n + 1) L (orbitalFunction n L a) (orbitalGradient n L a) →
    ∀ (X : Configuration n L) (p : Direction (n + 1)) (φ g dφ : Lp ℝ 2 (singleLaw L)),
    (∀ᵐ y ∂singleLaw L, φ y = orbital n L a X y) →
    (∀ᵐ y ∂singleLaw L, (g y : ℂ) = rawGradient n L a p (insert X y)) →
    (∀ᵐ y ∂singleLaw L, (dφ y : ℂ) = orbitalGradient n L a p (insert X y)) →
    Real.sqrt (orbitalMass n L a X) • dφ = g - (inner ℝ φ g) • φ →
      orbitalMass n L a X * (∫ y, ‖orbitalGradient n L a p (insert X y)‖ ^ 2 ∂singleLaw L) ≤
        ∫ y, ‖rawGradient n L a p (insert X y)‖ ^ 2 ∂singleLaw L

theorem actual_normalization_slice : ActualNormalizationSliceStatement := by
  intro hmass n L a ha he _hraw _hweak X p φ g dφ hφ hg hdφ hformula
  have hm : 0 < orbitalMass n L a X :=
    (sub_pos.mpr he).trans_le (hmass n L a ha he X).2.1
  have hunit : ‖φ‖ ^ 2 = 1 := by
    rw [real_l2_norm_sq]
    calc
      (∫ y, φ y ^ 2 ∂singleLaw L) = ∫ y, orbital n L a X y ^ 2 ∂singleLaw L :=
        integral_congr_ae (hφ.mono fun _ h => congrArg (fun t : ℝ => t ^ 2) h)
      _ = 1 := (orbital_unit hmass n L a ha he X).2
  have hφnorm : ‖φ‖ = 1 := by nlinarith [norm_nonneg φ]
  have hb := fiber_normalization_bound L _ φ g dφ hm hφnorm hformula
  rw [real_l2_norm_sq, real_l2_norm_sq] at hb
  have hraw : (∫ y, ‖rawGradient n L a p (insert X y)‖ ^ 2 ∂singleLaw L) =
      ∫ y, g y ^ 2 ∂singleLaw L := by
    apply integral_congr_ae
    filter_upwards [hg] with y hy
    rw [← hy]
    simp [Complex.norm_real, Real.norm_eq_abs]
  have hnormalized : (∫ y, ‖orbitalGradient n L a p (insert X y)‖ ^ 2 ∂singleLaw L) =
      ∫ y, dφ y ^ 2 ∂singleLaw L := by
    apply integral_congr_ae
    filter_upwards [hdφ] with y hy
    rw [← hy]
    simp [Complex.norm_real, Real.norm_eq_abs]
  rw [hraw, hnormalized]
  exact hb

end SFLean.Full.Normal
