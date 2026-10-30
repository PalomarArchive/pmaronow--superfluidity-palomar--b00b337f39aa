module

public import SFLean.W.SDX007.HeatPowerTrace
public import SFLean.W.SDX027.RectangularTrace

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace SFLean.Full.W.DEDUP203

open SFLean.Full.Thermal.Sandwich

variable {H F I B : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The square of an included half-time heat operator has the spectral heat trace. -/
theorem trace_compressed_half_heat (i : H →ₗᵢ[ℂ] F) (b : HilbertBasis B ℂ F)
    (K : Hamiltonian H I) (hK : HeatRegular K) (t : ℝ) (ht : 0 < t) :
    trace b
      ((i.toContinuousLinearMap.comp ((heat K t).comp i.toContinuousLinearMap.adjoint)) *
        (i.toContinuousLinearMap.comp ((heat K t).comp i.toContinuousLinearMap.adjoint))) =
      heatTrace K (2 * t) := by
  let U := i.toContinuousLinearMap.comp (heat K t)
  have hn (j : I) : ‖U (K.basis j)‖ * ‖U (K.basis j)‖ =
      Real.exp (-(2 * t) * K.energy j) := by
    change ‖i (heat K t (K.basis j))‖ * ‖i (heat K t (K.basis j))‖ = _
    rw [i.norm_map, SFLean.Full.W.SDX007.heat_basis K hK ht j,
      norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      K.basis.orthonormal.norm_eq_one, mul_one, ← Real.exp_add]
    congr 1
    ring
  have hs : Summable (fun j => ‖U (K.basis j)‖ * ‖U (K.basis j)‖) := by
    simpa only [hn] using hK.2 (2 * t) (by positivity)
  have htrace := SFLean.Full.W.SDX027.trace_rectangular_product b K.basis U U hs
  have hi (f : H) : i.toContinuousLinearMap.adjoint (i f) = f := by
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      one_apply_eq_self] using
      congrArg (fun T : H →L[ℂ] H => T f) i.adjoint_comp_self
  have ha : (heat K t).adjoint = heat K t :=
    (SFLean.Full.W.SDX007.heat_positive K ht).isSymmetric.clm_adjoint_eq
  have hop :
      (i.toContinuousLinearMap.comp ((heat K t).comp i.toContinuousLinearMap.adjoint)) *
        (i.toContinuousLinearMap.comp ((heat K t).comp i.toContinuousLinearMap.adjoint)) =
      U.comp U.adjoint := by
    rw [ContinuousLinearMap.adjoint_comp, ha]
    ext f
    change i (heat K t (i.toContinuousLinearMap.adjoint
      (i (heat K t (i.toContinuousLinearMap.adjoint f))))) =
        i (heat K t (heat K t (i.toContinuousLinearMap.adjoint f)))
    rw [hi]
  rw [hop, htrace.2]
  apply tsum_congr
  intro j
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (U (K.basis j))).symm.trans
    (by rw [pow_two, hn])

end SFLean.Full.W.DEDUP203
