module

public import SFLean.Full.Challenge.CorrespondenceStatements
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace SFLean.Full.Challenge.Correspondence

theorem scale_positive (L : Defs.Paths.Length) (β : Defs.Paths.Duration)
    (ρ : ℝ) (hρ : 0 < ρ) : 0 < Real.sqrt (β.val * ρ * L.val) :=
  Real.sqrt_pos.mpr (mul_pos (mul_pos β.property hρ) L.property)

theorem scaled_exponent (N : ℕ) (L : Defs.Paths.Length) (β : Defs.Paths.Duration)
    (ρ : ℝ) (hρ : 0 < ρ) (t : Defs.Paths.R3) :
    β.val * (N : ℝ) * ‖(Real.sqrt (β.val * ρ * L.val))⁻¹ • t‖ ^ 2 / L.val ^ 2 =
      (N : ℝ) * ‖t‖ ^ 2 / (ρ * L.val ^ 3) := by
  have hs := scale_positive L β ρ hρ
  have hs2 := Real.sq_sqrt (le_of_lt (mul_pos (mul_pos β.property hρ) L.property))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), mul_pow, inv_pow, hs2]
  field_simp [ne_of_gt β.property, ne_of_gt L.property, ne_of_gt hρ]

/-- The upper rescaled MGF is an exact consequence of the unscaled headline. -/
theorem scaling_mgf_of_main (h : Winding.ThmMainWindingStatement) :
    Winding.CorMainWindingScalingMGFStatement := by
  intro N L a β ρ hN ha hρ hAllowed t
  have hm := h N L a β hN ha hAllowed ((Real.sqrt (β.val * ρ * L.val))⁻¹ • t)
  have hfun : (fun s => Real.exp (inner ℝ t (Winding.scaledWinding N L β ρ s))) =
      (fun s => Real.exp (inner ℝ ((Real.sqrt (β.val * ρ * L.val))⁻¹ • t)
        (Defs.Paths.winding N L s))) := by
    funext s
    simp [Winding.scaledWinding, inner_smul_left, inner_smul_right]
  rw [hfun]
  exact ⟨hm.1, (scaled_exponent N L β ρ hρ t) ▸ hm.2⟩

theorem normal_log_positive (ε : ℝ) (hε : 0 < ε) : 0 < Real.log (1 + ε) :=
  Real.log_pos (lt_add_of_pos_right 1 hε)

theorem high_temperature_positive (ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) :
    0 < Normal.highTemperature ε ρ := by
  unfold Normal.highTemperature
  exact mul_pos (mul_pos (mul_pos (by positivity) (by norm_num)) Real.pi_pos)
    (Real.rpow_pos_of_pos hρ _)

theorem bound_base_positive (L : Operators.Length) (T : Operators.Temperature) :
    0 < L.val ^ 2 * T.val / (4 * Real.pi) :=
  div_pos (mul_pos (sq_pos_of_pos L.property) T.property)
    (mul_pos (by norm_num) Real.pi_pos)

theorem curvature_divisor_positive (N : ℕ) (hN : 0 < N) : 0 < (2 : ℝ) * N :=
  mul_pos (by norm_num) (Nat.cast_pos.mpr hN)

theorem physical_allowed_eq (N : ℕ) (L : Operators.Length) (a : ℝ) :
    Defs.Paths.allowed N L a = Operators.torusAllowed N L a := rfl

/-- The stronger entry-1 assembly derives the rescaled MGF rather than requesting it. -/
theorem winding_challenge_from_main_and_moments
    (hLaw : Winding.LawRegularityStatement)
    (hMGF : Winding.ThmMainWindingStatement)
    (hMoments : Winding.CorMainWindingScalingMomentsStatement)
    (hTransport : Winding.WeakMomentTransportStatement)
    (hLimit : Winding.CorMainWindingScalingWeakUpperStatement) :
    SFLean.Full.Challenge.Winding.WindingChallengeStatement :=
  winding_challenge_of_campaign hLaw hMGF (scaling_mgf_of_main hMGF) hMoments
    hTransport hLimit

end SFLean.Full.Challenge.Correspondence
