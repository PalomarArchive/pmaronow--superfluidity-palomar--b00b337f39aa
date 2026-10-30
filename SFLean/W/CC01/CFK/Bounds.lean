module

public import SFLean.W.CC01.CFK.Transition

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology

namespace SFLean.Full.W.CC01.CFK

theorem integral_norm_sq (N : ℕ) (f : ContainerL2 N) :
    (∫ X, ‖f X‖ ^ 2 ∂ambientLaw N) = ‖f‖ ^ 2 := by
  calc
    _ = ∫ X, (inner ℂ (f X) (f X)).re ∂ambientLaw N := by
      congr 1
      funext X
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) (f X)).symm
    _ = (inner ℂ f f).re := integral_re (L2.integrable_inner (𝕜 := ℂ) f f)
    _ = _ := inner_self_eq_norm_sq (𝕜 := ℂ) f

theorem unit_integral_norm_le (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (f : containerSpace N U a) (hf : ‖f‖ = 1) :
    (∫ X, ‖(f : ContainerL2 N) X‖ ∂ambientLaw N) ≤
      1 + (ambientLaw N).real (containerAllowed N U a) := by
  let S := containerAllowed N U a
  have hS : MeasurableSet S := (F2OP008.containerAllowed_isOpen N U a hU).measurableSet
  have hfin : ambientLaw N S ≠ ⊤ :=
    (F2OP008.containerAllowed_measure_lt_top N U a hb).ne
  have hz := (OPW010.carrier_subset_physical N U a hU f.property).1
  have hz' : ∀ᵐ X ∂ambientLaw N, X ∉ S → ‖(f : ContainerL2 N) X‖ = 0 := by
    filter_upwards [hz] with X hX
    intro hout
    rw [hX hout, norm_zero]
  have hi := (F2OP008.containerSpace_integrable N U a hU hb f).norm
  have hsq : Integrable (fun X => ‖(f : ContainerL2 N) X‖ ^ 2) (ambientLaw N) :=
    (Lp.memLp (f : ContainerL2 N)).integrable_norm_pow (by norm_num)
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hz']
  calc
    _ ≤ ∫ X in S, (‖(f : ContainerL2 N) X‖ ^ 2 + 1) ∂ambientLaw N := by
      apply integral_mono_ae hi.restrict (hsq.restrict.add (integrableOn_const hfin))
      apply Filter.Eventually.of_forall
      intro X
      change ‖(f : ContainerL2 N) X‖ ≤ ‖(f : ContainerL2 N) X‖ ^ 2 + 1
      nlinarith [sq_nonneg (‖(f : ContainerL2 N) X‖ - 1)]
    _ = (∫ X in S, ‖(f : ContainerL2 N) X‖ ^ 2 ∂ambientLaw N) +
        (ambientLaw N).real S := by
      rw [integral_add hsq.restrict (integrableOn_const hfin), setIntegral_const]
      simp
    _ ≤ (∫ X, ‖(f : ContainerL2 N) X‖ ^ 2 ∂ambientLaw N) +
        (ambientLaw N).real S := by
      exact add_le_add (setIntegral_le_integral hsq
        (Filter.Eventually.of_forall fun X => sq_nonneg _)) (le_refl _)
    _ = _ := by rw [integral_norm_sq]; change ‖f‖ ^ 2 + _ = _; rw [hf, one_pow]

theorem gaussian_bound_antitone (N : ℕ) (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
    (Paths.endpointWeight N ⟨t, hs.trans_le hst⟩ 0 0).toReal ≤
      (Paths.endpointWeight N ⟨s, hs⟩ 0 0).toReal := by
  apply ENNReal.toReal_mono (PATH005.endpoint_weight_ne_top N ⟨s, hs⟩ 0 0)
  unfold Paths.endpointWeight
  apply Finset.prod_le_prod
  intro i _
  apply ENNReal.ofReal_le_ofReal
  norm_num only [Paths.heatDensity, Pi.zero_apply, sub_self, norm_zero,
    zero_pow, neg_zero, zero_div, Real.exp_zero, mul_one]
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
  exact mul_le_mul_of_nonneg_left hst (by positivity)

theorem transition_norm_bound (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (t : ℝ) (ht : 0 < t) :
    ‖transition N U a hU hb t‖ ≤ (Paths.endpointWeight N ⟨t, ht⟩ 0 0).toReal *
      (1 + (ambientLaw N).real (containerAllowed N U a)) ^ 2 := by
  let : SigmaFinite (ambientLaw N) := by unfold ambientLaw; infer_instance
  let C := (Paths.endpointWeight N ⟨t, ht⟩ 0 0).toReal
  let B := 1 + (ambientLaw N).real (containerAllowed N U a)
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le (mul_nonneg hC (sq_nonneg B))
  intro f g hf hg
  have hi := ((F2OP008.containerSpace_integrable N U a hU hb g).norm.mul_prod
    (F2OP008.containerSpace_integrable N U a hU hb f).norm).const_mul C
  calc
    _ ≤ ‖inner ℂ (transition N U a hU hb t f) g‖ := Complex.re_le_norm _
    _ = ‖inner ℂ g (transition N U a hU hb t f)‖ := norm_inner_symm _ _
    _ = ‖∫ z, star ((g : ContainerL2 N) z.1) * Fix2.OP.containerKernel N U a t z.1 z.2 *
        (f : ContainerL2 N) z.2 ∂((ambientLaw N).prod (ambientLaw N))‖ :=
      congrArg norm (transition_pairing N U a hU hb t ht f g)
    _ ≤ ∫ z, C * (‖(g : ContainerL2 N) z.1‖ * ‖(f : ContainerL2 N) z.2‖)
        ∂((ambientLaw N).prod (ambientLaw N)) := by
      apply norm_integral_le_of_norm_le hi
      apply Filter.Eventually.of_forall
      intro z
      simp only [norm_mul, norm_star]
      calc
        _ ≤ ‖(g : ContainerL2 N) z.1‖ * C * ‖(f : ContainerL2 N) z.2‖ := by
          gcongr
          exact F2OP008.norm_containerKernel_le N U a t ht z.1 z.2
        _ = _ := by ring
    _ = C * ((∫ X, ‖(g : ContainerL2 N) X‖ ∂ambientLaw N) *
        (∫ Y, ‖(f : ContainerL2 N) Y‖ ∂ambientLaw N)) := by
      rw [integral_const_mul]
      congr 1
      exact integral_prod_mul (fun X => ‖(g : ContainerL2 N) X‖)
        (fun Y => ‖(f : ContainerL2 N) Y‖)
    _ ≤ C * (B * B) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact mul_le_mul (unit_integral_norm_le N U a hU hb g hg)
        (unit_integral_norm_le N U a hU hb f hf)
        (integral_nonneg fun _ => norm_nonneg _) hB
    _ = _ := by rw [pow_two]

end SFLean.Full.W.CC01.CFK
