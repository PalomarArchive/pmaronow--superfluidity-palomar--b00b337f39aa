module

public import SFLean.W.THW038.Cutoff

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace SFLean.Full.W.THW038

open SFLean.Full.Thermal.Energy

def profileMass (f : Point → ℝ) : ℝ := ∫ x, f x ^ 2 ∂orbitalLaw

def profileEnergy (f : Point → ℝ) : ℝ := ∫ x, gradientSquare f x ∂orbitalLaw

def profileOrbital (f : Point → ℝ) : Orbital where
  value := fun x => (Real.sqrt (profileMass f))⁻¹ * f x
  bound := (profileMass f)⁻¹
  cost := (profileMass f)⁻¹ * profileEnergy f

theorem profileOrbital_valid {f : Point → ℝ} {U : Set Point}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ U)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hm : 0 < profileMass f) :
    orbitalValid (.container U) (profileOrbital f) := by
  let M := profileMass f
  let a := (Real.sqrt M)⁻¹
  have hM : 0 < M := hm
  have ha : a ^ 2 = M⁻¹ := by
    simp only [a, inv_pow, Real.sq_sqrt hM.le]
  have hsq : (fun x => (a * f x) ^ 2) = (fun x => M⁻¹ * f x ^ 2) := by
    ext x
    rw [mul_pow, ha]
  have hg : gradientSquare (fun x => a * f x) =
      (fun x => M⁻¹ * gradientSquare f x) := by
    ext x
    rw [gradientSquare_const_mul (hf.differentiable (by simp)), ha]
  change ContDiff ℝ ∞ (fun x => a * f x) ∧
    (HasCompactSupport (fun x => a * f x) ∧ tsupport (fun x => a * f x) ⊆ U) ∧
    Integrable (fun x => (a * f x) ^ 2) orbitalLaw ∧
    (∫ x, (a * f x) ^ 2 ∂orbitalLaw) = 1 ∧
    0 ≤ M⁻¹ ∧ (∀ x, (a * f x) ^ 2 ≤ M⁻¹) ∧
    Integrable (gradientSquare (fun x => a * f x)) orbitalLaw ∧
    (∫ x, gradientSquare (fun x => a * f x) x ∂orbitalLaw) ≤ M⁻¹ * profileEnergy f
  refine ⟨contDiff_const.mul hf, ⟨?_, ?_⟩, ?_, ?_, inv_nonneg.2 hM.le, ?_, ?_, ?_⟩
  · exact hc.comp_left (g := fun t : ℝ => a * t) (by simp)
  · exact (tsupport_comp_subset (g := fun t : ℝ => a * t) (by simp) f).trans hs
  · rw [hsq]
    exact (square_integrable orbitalLaw hf.continuous hc).const_mul _
  · rw [hsq, integral_const_mul]
    exact inv_mul_cancel₀ hM.ne'
  · intro x
    rw [mul_pow, ha]
    have hfx : f x ^ 2 ≤ 1 := by nlinarith [(hb x).1, (hb x).2]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hfx (inv_nonneg.2 hM.le)
  · rw [hg]
    exact (gradientSquare_integrable orbitalLaw hf hc).const_mul _
  · rw [hg, integral_const_mul]
    exact le_rfl

end SFLean.Full.W.THW038
