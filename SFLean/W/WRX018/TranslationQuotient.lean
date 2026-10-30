module

public import SFLean.Full.Response.MomentumNodes
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped Topology BigOperators

namespace SFLean.Full.W.WRX018
open SFLean.Full.Operators SFLean.Full.Response SFLean.Full.Defs

theorem coordinateVector_zero (b : Fin 3) : coordinateVector b 0 = 0 := by
  ext c
  simp [coordinateVector]

theorem coordinateVector_add (b : Fin 3) (s t : ℝ) :
    coordinateVector b (s + t) = coordinateVector b s + coordinateVector b t := by
  ext c
  change (if c = b then s + t else 0) =
    (if c = b then s else 0) + (if c = b then t else 0)
  split_ifs <;> simp

theorem translation_derivative_at {N : ℕ} {L : Length}
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L) (hU : IsTranslation U)
    (b : Fin 3) (f g : TorusL2 N L)
    (hzero : HasDerivAt (fun s => U (coordinateVector b s) f) g 0) (s : ℝ) :
    HasDerivAt (fun t => U (coordinateVector b t) f) (U (coordinateVector b s) g) s := by
  have hshift := hzero.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)
  simp only [one_smul] at hshift
  have h := ((U (coordinateVector b s)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt s hshift
  convert h using 1
  · funext t
    change U (coordinateVector b t) f =
      U (coordinateVector b s) (U (coordinateVector b (t - s)) f)
    rw [← hU.2.2.1, ← coordinateVector_add]
    rw [show s + (t - s) = t by ring]
  · rfl

theorem SmoothTranslationQuotientStatement_holds :
    SFLean.Full.Response.SmoothTranslationQuotientStatement := by
  intro hsmooth N L a U hU u hu b s hs
  let g := -∑ j : Fin N, gradient u (j, b)
  have hd (t : ℝ) : HasDerivAt (fun r => U (coordinateVector b r) (scalar u))
      (U (coordinateVector b t) g) t :=
    translation_derivative_at U hU b (scalar u) g (hsmooth N L a U hU u hu b) t
  have hbound (t : ℝ) : ‖U (coordinateVector b t) g‖ ≤
      ∑ j : Fin N, ‖gradient u (j, b)‖ := by
    rw [(U (coordinateVector b t)).norm_map, show ‖g‖ = ‖∑ j : Fin N,
      gradient u (j, b)‖ from norm_neg _]
    exact norm_sum_le _ _
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (_ : t ∈ Set.univ) => (hd t).hasDerivWithinAt)
    (fun t (_ : t ∈ Set.univ) => hbound t) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ s)
  simp only [coordinateVector_zero, hU.2.1, sub_zero] at h
  rw [norm_smul, norm_inv]
  apply (inv_mul_le_iff₀ (norm_pos_iff.mpr hs)).2
  simpa only [mul_comm] using h

end SFLean.Full.W.WRX018
