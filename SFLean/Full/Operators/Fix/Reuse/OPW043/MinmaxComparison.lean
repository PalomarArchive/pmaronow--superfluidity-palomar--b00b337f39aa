module

public import SFLean.Full.Operators.Heat
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.Operators.Fix.Reuse.OPW043

open SFLean.Full.Operators

section

variable {J H : Type*} [NormedAddCommGroup J] [NormedSpace ℂ J]
  [NormedAddCommGroup H]

theorem minmax_ge_of_unit_witness (s : J → H) (D : Set J) (q : J → ℝ)
    (k : ℕ) (c : ℝ)
    (hwitness : ∀ E : Submodule ℂ J, FiniteDimensional ℂ E →
      Module.finrank ℂ E = k + 1 → (E : Set J) ⊆ D →
      ∃ u ∈ E, ‖s u‖ = 1 ∧ c ≤ q u) :
    (c : EReal) ≤ minmax s D q k := by
  apply le_sInf
  rintro r ⟨E, hfinite, hdim, hsub, rfl⟩
  obtain ⟨u, hu, hnorm, hq⟩ := hwitness E hfinite hdim hsub
  exact (EReal.coe_le_coe_iff.mpr hq).trans
    (le_sSup (show (q u : EReal) ∈ _ from ⟨u, hu, hnorm, rfl⟩))

variable [NormedSpace ℂ H]

theorem minmax_ge_of_finite_coordinates (s : J →ₗ[ℂ] H) (D : Set J)
    (q : J → ℝ) (k : ℕ) (c : ℝ) (F : J →ₗ[ℂ] (Fin k → ℂ))
    (hinj : Set.InjOn s D)
    (hbound : ∀ u ∈ D, F u = 0 → c * ‖s u‖ ^ 2 ≤ q u) :
    (c : EReal) ≤ minmax s D q k := by
  classical
  apply minmax_ge_of_unit_witness
  intro E hfinite hdim hsub
  let : FiniteDimensional ℂ E := hfinite
  let G : E →ₗ[ℂ] (Fin k → ℂ) := F.comp E.subtype
  have hker : LinearMap.ker G ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp [hdim]
  obtain ⟨u, hu, hune⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hsne : s (u : J) ≠ 0 := by
    intro hz
    apply hune
    apply Subtype.ext
    exact hinj (hsub u.property) (hsub E.zero_mem) (by simpa using hz)
  have hnormpos : 0 < ‖s (u : J)‖ := norm_pos_iff.mpr hsne
  let v : J := ((‖s (u : J)‖⁻¹ : ℝ) : ℂ) • (u : J)
  have hv : v ∈ E := E.smul_mem _ u.property
  have hnorm : ‖s v‖ = 1 := by
    simp only [v, map_smul, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnormpos)]
    exact inv_mul_cancel₀ (ne_of_gt hnormpos)
  refine ⟨v, hv, hnorm, ?_⟩
  have hF : F (u : J) = 0 := hu
  have hb := hbound v (hsub hv) (by simp [v, hF])
  simpa only [hnorm, one_pow, mul_one] using hb

end

end SFLean.Full.Operators.Fix.Reuse.OPW043
