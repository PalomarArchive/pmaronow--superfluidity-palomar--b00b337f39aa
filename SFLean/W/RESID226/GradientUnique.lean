module

public import SFLean.W.THW021.ScalarInjectivity
public import SFLean.W.THW001.WeakDerivative

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace SFLean.Full.W.RESID226
open SFLean.Full.Thermal.Energy

theorem container_gradient_unique {U : Set Point} {j : ℕ} {r : ℝ}
    {v I : Jet (.container U) j} (hv : v ∈ formDomain (.container U) r j univ false)
    (hs : v.1 =ᵐ[configLaw (.container U) j] I.1)
    (hI : ∀ (φ : Config j → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) φ →
      HasCompactSupport φ → ∀ p : Direction j,
      (∫ Y, φ Y • I.2 p Y ∂configLaw (.container U) j) =
        -(∫ Y, fderiv ℝ φ Y (Pi.single p.1 (Pi.single p.2 1)) • I.1 Y
          ∂configLaw (.container U) j)) : v.2 = I.2 := by
  let : (configLaw (.container U) j).IsAddHaarMeasure := by
    unfold configLaw pointLaw euclideanLaw realLaw
    infer_instance
  funext p
  have hz : ∀ᵐ Y ∂configLaw (.container U) j, (v.2 p - I.2 p) Y = 0 := by
    have hh := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp (v.2 p - I.2 p)).locallyIntegrable (by norm_num)).locallyIntegrableOn univ)
      (fun φ hφ hc _ => ?_)
    · filter_upwards [hh] with Y hY
      exact hY (mem_univ Y)
    · have hm : MemLp (fun Y => (φ Y : ℂ)) 2 (configLaw (.container U) j) :=
        (Complex.continuous_ofReal.comp hφ.continuous).memLp_of_hasCompactSupport
          (hc.comp_left Complex.ofReal_zero)
      rw [← THW001.inner_toLp_real φ hm, inner_sub_right,
        THW001.inner_toLp_real φ hm, THW001.inner_toLp_real φ hm]
      have hvibp := THW021.form_ibp (.container U) j (configLaw (.container U) j) univ
        (by simp) r univ false v hv p φ hφ hc (subset_univ _)
      rw [hvibp, hI φ hφ hc p]
      have he : (fun Y => fderiv ℝ φ Y (Pi.single p.1 (Pi.single p.2 1)) • v.1 Y)
          =ᵐ[configLaw (.container U) j]
          fun Y => fderiv ℝ φ Y (Pi.single p.1 (Pi.single p.2 1)) • I.1 Y := by
        filter_upwards [hs] with Y hY
        rw [hY]
      rw [integral_congr_ae he, sub_self]
  apply sub_eq_zero.mp
  apply Lp.ext
  filter_upwards [hz, Lp.coeFn_zero ℂ 2 (configLaw (.container U) j)] with Y hY h0
  exact hY.trans h0.symm

end SFLean.Full.W.RESID226
