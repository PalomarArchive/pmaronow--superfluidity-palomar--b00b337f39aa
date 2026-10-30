module

public import SFLean.Full.Contrib.ACAL.Dict
public import SFLean.W.ACAL06.MultiplierLaw

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL06

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem TiltPositionStatement_holds :
    SFLean.Full.Contrib.ACAL.TiltPositionStatement := by
  intro p d _ hd _ G hG _ hM σ hσ htilt
  have hzero : boundedField (fun _ => 0) :=
    ⟨measurable_const, 0, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩
  have hρ := spectralValid_of_valid
    (hd.2.2.1 p.N hd.2.2.2.2 (fun _ => 0) hzero).2.1
  obtain ⟨L, hL⟩ := hG.2.2.1
  obtain ⟨B, hB⟩ := hG.2.2.2
  let M := tiltMoment p d G
  let q : Config p.N → ℝ := fun X => Real.exp (G X) / Real.sqrt M
  have hsqrt : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hsq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
  have hqm : Measurable q := hL.continuous.measurable.exp.div_const _
  have hq : MemLp (fun X => (q X : ℂ)) ∞ (configLaw p.geometry p.N) := by
    apply memLp_top_of_bound hqm.complex_ofReal.aestronglyMeasurable
      (Real.exp B / Real.sqrt M)
    filter_upwards [] with X
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hsqrt)]
    exact div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB X))) hsqrt.le
  have he : ∀ᵐ X ∂configLaw p.geometry p.N, ∀ᵐ Y ∂configLaw p.geometry p.N,
      stateKernel σ X Y = (q X : ℂ) *
        stateKernel (gibbs p d p.N (fun _ => 0)) X Y * (q Y : ℂ) := by
    filter_upwards [htilt] with X hX
    filter_upwards [hX] with Y hXY
    rw [hXY]
    dsimp only [q]
    push_cast
    have hc : (Real.sqrt M : ℂ) ^ 2 = (M : ℂ) := by exact_mod_cast hsq
    have hn : (Real.sqrt M : ℂ) ≠ 0 := by exact_mod_cast hsqrt.ne'
    change _ / (M : ℂ) = _
    rw [← hc]
    field_simp
  have hlaw := positionLaw_of_kernel_multiplier (spectralValid_of_valid hσ) hρ q hqm hq he
  rw [hlaw]
  change (equilibriumLaw p d).withDensity _ = (equilibriumLaw p d).withDensity _
  congr 1
  funext X
  congr 1
  dsimp only [q]
  rw [div_pow, hsq, ← Real.exp_nat_mul]
  norm_num [M]

end SFLean.Full.W.ACAL06
