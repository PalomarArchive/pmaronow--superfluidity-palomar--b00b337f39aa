module

public import SFLean.Full.Response.DerivativeNodes
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.W.WRX011
open SFLean.Full.Response SFLean.Full.Operators SFLean.Full.Defs

theorem axialTwist_single (s : ℝ) : axialTwist s = EuclideanSpace.single 0 s := by
  ext c
  simp [axialTwist]

theorem PathSpectralMGFEqualityStatement_holds : PathSpectralMGFEqualityStatement := by
  intro hwind hFK N hN L a T ha hne B hjets htrace s
  have hstd : SFLean.Full.Winding.Std N L a := ⟨hN, ha, hne⟩
  obtain ⟨hreg, _, hlap, _, _⟩ := hwind N L a (inverseTemperature T) hstd
  have hinter (x : Paths.Sample N L) :
      inner ℝ (axialTwist s) (Paths.winding N L x) = s * firstWinding N L x := by
    simp [axialTwist_single, EuclideanSpace.inner_single_left, firstWinding]
  have hnorm : ‖axialTwist s‖ ^ 2 = s ^ 2 := by
    simp [axialTwist_single, PiLp.norm_single, Real.norm_eq_abs, sq_abs]
  have hshear : SFLean.Full.Winding.shearVector L (inverseTemperature T) (axialTwist s) =
      axialTwist (2 * T.val⁻¹ * s / L.val) := by
    ext c
    simp only [SFLean.Full.Winding.shearVector, inverseTemperature, axialTwist,
      PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul]
    split_ifs <;> ring
  have hscalar : (SFLean.Full.Winding.laplace
      (Paths.bose N L a (inverseTemperature T)) (Paths.winding N L) (axialTwist s)).toReal =
      scalarMGF N L a T s := by
    unfold SFLean.Full.Winding.laplace
    simp_rw [hinter]
    rw [← ofReal_integral_eq_lintegral_ofReal (hjets.2.2.2.1 s)
      (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le))]
    exact ENNReal.toReal_ofReal (integral_nonneg (fun x => (Real.exp_pos _).le))
  have heq := congrArg ENNReal.toReal (hlap (axialTwist s)).2.1
  rw [hscalar, SFLean.Full.Winding.gaussianBound, hnorm, ENNReal.toReal_div,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, hshear] at heq
  have hz : (Paths.partition N L a (inverseTemperature T)).toReal ≠ 0 :=
    (ENNReal.toReal_pos hreg.1 hreg.2.1).ne'
  have hreal := (eq_div_iff hz).mp heq
  rw [physicalMassIdentity hFK N hN L a T ha hne]
  rw [overlapAxis, ← (htrace _).2.2]
  norm_cast
  simpa [inverseTemperature, mul_comm] using hreal

end SFLean.Full.W.WRX011
