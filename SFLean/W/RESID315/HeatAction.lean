module

public import SFLean.W.RESID315.NativeAction
public import SFLean.Full.Contrib.CRM14.HeatAction

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID315
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib CRM
open SFLean.Full.W CRM14

theorem oldKernel_action_eq_native (hb : NativeKernelBoundsStatement)
    (U : Set Point) (hU : geometryValid (.container U)) (r : ℝ) (hr : 0 < r)
    (n : ℕ) (t : ℝ) (ht : 0 < t) (f : Scalar (.container U) (n+1))
    (hf : ∀ π : Equiv.Perm (Fin n),
      (fun Y => f (oldPermute n π Y)) =ᵐ[configLaw (.container U) (n+1)] f)
    (X : Config (n+1)) :
    (∫ Y, (oldKernel U r n t X Y : ℂ) * f Y ∂configLaw (.container U) (n+1)) =
      ∫ Y, (nativeKernel U r (n+1) t X Y : ℂ) * f Y
        ∂configLaw (.container U) (n+1) := by
  let μ := configLaw (.container U) (n+1)
  have hi (π : Equiv.Perm (Fin n)) :
      Integrable (fun Y => (nativeKernel U r (n+1) t X (oldPermute n π Y) : ℂ) * f Y) μ :=
    ((nativeKernel_memLp hb U hU r (n+1) t hr ht X).comp_measurePreserving
      (oldPermute_preserving (.container U) n π)).ofReal.integrable_mul (Lp.memLp f)
  have he (π : Equiv.Perm (Fin n)) :
      (∫ Y, (nativeKernel U r (n+1) t X (oldPermute n π Y) : ℂ) * f Y ∂μ) =
        ∫ Y, (nativeKernel U r (n+1) t X Y : ℂ) * f Y ∂μ := by
    calc
      _ = ∫ Y, (nativeKernel U r (n+1) t X (oldPermute n π Y) : ℂ) *
          f (oldPermute n π Y) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hf π] with Y hY
        rw [hY]
      _ = _ := (oldPermute_preserving (.container U) n π).integral_comp'
        (f := oldPermuteEquiv n π)
        (fun Y => (nativeKernel U r (n+1) t X Y : ℂ) * f Y)
  have hsum (Y : Config (n+1)) :
      (oldKernel U r n t X Y : ℂ) * f Y = (n.factorial : ℂ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n),
          (nativeKernel U r (n+1) t X (oldPermute n π Y) : ℂ) * f Y := by
    simp only [oldKernel, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_sum, Finset.sum_mul, mul_assoc]
  simp_rw [hsum]
  rw [integral_const_mul, integral_finsetSum _ (fun π _ => hi π)]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

theorem DistinguishedHeatActionStatement_holds :
    SFLean.Full.Contrib.CRM14.DistinguishedHeatActionStatement := by
  intro hfk hb h q hp n E v hv t ht k
  let U := coordinates (SUPC.region q)
  have hU : geometryValid (.container U) := hp.1
  have hr : 0 < radius (energyParameters q) := div_pos hp.2.2.1 hp.2.2.2.2
  obtain ⟨_, _, _, _, hw⟩ := hv
  have hu := (hw k).1
  have ha := native_weak_action hfk hb h U hU (radius (energyParameters q)) hr
    (n+1) (v k) hu.1 (E k)
    (distinguished_weak_labelled _ _ n (v k) hu (E k) (hw k).2) t ht
  filter_upwards [ha] with X hX
  exact (oldKernel_action_eq_native hb U hU _ hr n t ht (v k).1
    (fun π => by simpa only [oldPermute_cons, energyParameters, U] using hu.2 π) X).trans hX

end SFLean.Full.W.RESID315
