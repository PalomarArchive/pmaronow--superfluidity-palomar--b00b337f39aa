module

public import SFLean.Full.Contrib.ACAL.Quantum
public import SFLean.W.THW023.StateLaw

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL37

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem multiplier_measurable {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) : Measurable G :=
  hG.2.2.1.choose_spec.continuous.measurable

theorem exp_double_bounded {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : multiplierValid g j G) :
    ∃ C : ℝ, ∀ X, |Real.exp (2 * G X)| ≤ C := by
  obtain ⟨M, hM⟩ := hG.2.2.2
  refine ⟨Real.exp (2 * M), fun X => ?_⟩
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (hM X)) (by norm_num))

theorem gibbs_zero_valid (p : Parameters) (d : ThermalData p.geometry)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d) :
    gibbsValid p d p.N (fun _ => 0) :=
  hd.2.2.1 p.N hd.2.2.2.2 (fun _ => 0) ⟨measurable_const, 0, le_rfl, by simp⟩

theorem tilt_moment_integrable_pos (p : Parameters) (d : ThermalData p.geometry)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d)
    (G : Config p.N → ℝ) (hG : multiplierValid p.geometry p.N G) :
    Integrable (fun X => Real.exp (2 * G X)) (equilibriumLaw p d) ∧
      0 < tiltMoment p d G := by
  have hvalid := (gibbs_zero_valid p d hd).2.1
  have : IsProbabilityMeasure (equilibriumLaw p d) :=
    SFLean.Full.W.THW023.positionLaw_probability _ hvalid
  have hi : Integrable (fun X => Real.exp (2 * G X)) (equilibriumLaw p d) :=
    ((SFLean.Full.W.THW023.StateLawStatement_holds _ _ _ _ _ hvalid).2
      (fun X => Real.exp (2 * G X))
      ((measurable_const.mul (multiplier_measurable hG)).exp)
      (exp_double_bounded hG)).1
  refine ⟨hi, ?_⟩
  exact integral_exp_pos hi

end SFLean.Full.W.ACAL37
