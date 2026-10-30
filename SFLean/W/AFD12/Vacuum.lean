module

public import SFLean.W.AFD12.GrandTrace
public import SFLean.W.THW024.StateEntropy

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD12
open SFLean.Full.Thermal.Energy

/-- The zero-particle scalar space has no orthogonal pair of unit vectors. -/
theorem vacuum_family_subsingleton {g : Geometry} (s : Finset ℕ)
    (v : ℕ → Jet g 0) (hv : ∀ k ∈ s, ‖(v k).1‖ = 1)
    (ho : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → inner ℂ (v k).1 (v l).1 = 0) :
    (s : Set ℕ).Subsingleton := by
  intro k hk l hl
  by_contra hkl
  have horth := ho k hk l hl hkl
  rw [THW024.vacuum_scalar_inner, RCLike.inner_apply] at horth
  have hu := THW024.vacuum_scalar_value_ne_zero (v k).1 (hv k hk)
  have hw := THW024.vacuum_scalar_value_ne_zero (v l).1 (hv l hl)
  exact (mul_ne_zero hw (by simpa using hu)) horth

/-- The vacuum trace bound has no spectral or heat hypotheses. -/
theorem vacuum_family_heat_bound {g : Geometry} (s : Finset ℕ)
    (v : ℕ → Jet g 0) (hv : ∀ k ∈ s, ‖(v k).1‖ = 1)
    (ho : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → inner ℂ (v k).1 (v l).1 = 0)
    (b H : ℝ) (hH : 0 ≤ H) :
    (∑ k ∈ s, Real.exp (-b * kinetic (v k))) ≤ Real.exp H := by
  have hc : s.card ≤ 1 := Finset.card_le_one.mpr
    (vacuum_family_subsingleton s v hv ho)
  calc
    _ = (s.card : ℝ) := by simp [kinetic]
    _ ≤ 1 := by exact_mod_cast hc
    _ ≤ Real.exp H := Real.one_le_exp_iff.mpr hH

/-- Entropy finiteness in the vacuum follows from trace one and orthogonality. -/
theorem vacuum_state_entropy {g : Geometry} {r : ℝ} {O : Set Point}
    (σ : State g 0) (hσ : stateValid r O σ) :
    finiteEntropy σ ∧ entropy σ = 0 := by
  obtain ⟨k, hk, hz⟩ := THW024.vacuum_weights hσ
  have hmass : entropyMass σ = 0 := by
    unfold entropyMass
    apply ENNReal.tsum_eq_zero.mpr
    intro l
    by_cases hl : l = k
    · simp [hl, hk]
    · simp [hz l hl]
  simp only [finiteEntropy, entropy, hmass, ENNReal.zero_ne_top,
    ne_eq, not_false_eq_true, ENNReal.toReal_zero, and_self]

/-- The assigned entropy inequality is unconditional in the vacuum sector. -/
theorem vacuum_kinetic_entropy {g : Geometry} {r : ℝ} {O : Set Point}
    (σ : State g 0) (hσ : stateValid r O σ) (a C T : ℝ)
    (hC : 0 ≤ C) (hT : 0 < T) :
    finiteEntropy σ ∧
      -T*(0 : ℝ) - C*T*regionSize g O*(zeroMode g + Real.rpow T (3/2 : ℝ)) ≤
        a*stateKinetic σ - T*entropy σ := by
  obtain ⟨hf, he⟩ := vacuum_state_entropy σ hσ
  refine ⟨hf, ?_⟩
  have herror : 0 ≤ C*T*regionSize g O*(zeroMode g + Real.rpow T (3/2 : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC hT.le) (regionSize_nonneg g O))
      (add_nonneg (zeroMode_nonneg g) (Real.rpow_nonneg hT.le _))
  simpa [stateKinetic, kinetic, he] using neg_nonpos.mpr herror

end SFLean.Full.W.AFD12
