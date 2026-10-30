module

public import SFLean.Full.Torus.Assembly
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-! Closed scalar and curvature deductions. -/
noncomputable section
open MeasureTheory
namespace SFLean.Full.Torus

theorem response_curvature (N : ℕ) (L a T : ℝ) (hN : 0 < N) (hL : 0 < L) (hT : 0 < T) :
    response N L a T = L^2/(2*N)*deriv (deriv (physicalFreeEnergy N L a T)) 0 := by
  have hf : physicalFreeEnergy N L a T = SFLean.Full.Operators.torusFreeEnergy N ⟨L,hL⟩ a ⟨T,hT⟩ := by
    funext θ
    simp [physicalFreeEnergy,hL,hT]
  rw [hf]
  simp [response,hN,hL,hT,SFLean.Full.Operators.superfluidFraction]

theorem curvature_dilation : CurvatureDilationStatement := by
  intro _ _ henergy N L a s T hN hL ha hs hT hcfg
  have hLs : 0 < L/s := div_pos hL hs
  have hTs : 0 < s^2*T := mul_pos (pow_pos hs 2) hT
  have hf : physicalFreeEnergy N L a T = fun θ => s⁻¹^2*physicalFreeEnergy N (L/s) (a/s) (s^2*T) θ :=
    funext (henergy N L a s T hN hL ha hs hT hcfg)
  have hd : deriv (physicalFreeEnergy N L a T) =
      fun θ => s⁻¹^2*deriv (physicalFreeEnergy N (L/s) (a/s) (s^2*T)) θ := by
    rw [hf]
    funext θ
    exact deriv_const_mul_field _
  have hdd : deriv (deriv (physicalFreeEnergy N L a T)) 0 =
      s⁻¹^2*deriv (deriv (physicalFreeEnergy N (L/s) (a/s) (s^2*T))) 0 := by
    rw [hd]
    exact deriv_const_mul_field _
  rw [response_curvature N L a T hN hL hT,
    response_curvature N (L/s) (a/s) (s^2*T) hN hLs hTs,hdd]
  field_simp

end SFLean.Full.Torus
