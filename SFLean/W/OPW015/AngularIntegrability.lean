module

public import SFLean.Full.Operators.Foundation
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

/-! Angular integrability from scalar support, bounded coefficients, and L² products. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.OPW015

open SFLean.Full.Operators

/-- The scalar representative of a smooth jet vanishes off the allowed set. -/
theorem smooth_scalar_support {N : ℕ} {U : Set R3} {a : ℝ} {u : ContainerJet N}
    (hu : u ∈ containerSmoothJets N U a) :
    ∀ᵐ X ∂ambientLaw N, X ∉ containerAllowed N U a → scalar u X = 0 := by
  rcases hu with ⟨f, _, _, hs, _, hf, hg, rfl⟩
  change ∀ᵐ X ∂ambientLaw N, X ∉ containerAllowed N U a → hf.toLp f X = 0
  filter_upwards [hf.coeFn_toLp] with X hX hn
  rw [hX]
  exact image_eq_zero_of_notMem_tsupport (fun hx => hn (hs hx))

/-- Scalar support passes to the form closure through an almost everywhere convergent subsequence. -/
theorem domain_scalar_support {N : ℕ} {U : Set R3} {a : ℝ} {u : ContainerJet N}
    (hu : u ∈ containerFormDomain N U a) :
    ∀ᵐ X ∂ambientLaw N, X ∉ containerAllowed N U a → scalar u X = 0 := by
  obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.mp hu
  have hc : Continuous (scalar (H := ContainerL2 N) (ι := Direction N)) :=
    PiLp.continuous_apply 2 (fun _ : Option (Direction N) => ContainerL2 N) none
  have hscalar := (hc.tendsto u).comp hlim
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hscalar).exists_seq_tendsto_ae
  have hs : ∀ k, ∀ᵐ X ∂ambientLaw N,
      X ∉ containerAllowed N U a → scalar (w k) X = 0 :=
    fun k => smooth_scalar_support (hw k)
  filter_upwards [hns, ae_all_iff.mpr hs] with X hX hzero hn
  have hz : ∀ k, scalar (w (ns k)) X = 0 := fun k => hzero (ns k) hn
  have ht : Tendsto (fun k => scalar (w (ns k)) X) atTop (𝓝 (0 : ℂ)) := by
    simpa only [hz] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
  exact tendsto_nhds_unique hX ht

theorem continuous_cross3_component (n center : R3) (c : Fin 3) :
    Continuous (fun x : R3 => cross3 n (x - center) c) := by
  have hsub : Continuous (fun x : R3 => (x - center).ofLp) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_id.sub continuous_const)
  exact (continuous_apply c).comp
    ((crossProduct (n : Fin 3 → ℝ)).continuous_of_finiteDimensional.comp hsub)

theorem continuous_position {N : ℕ} (j : Fin N) :
    Continuous (fun X : Ambient N => position X j) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun c => PiLp.continuous_apply 2 (fun _ : Direction N => ℝ) (j, c))

theorem cross3_component_bound {U : Set R3} (hU : Bornology.IsBounded U)
    (n center : R3) (c : Fin 3) :
    ∃ C : ℝ, ∀ x ∈ U, ‖(cross3 n (x - center) c : ℂ)‖ ≤ C := by
  have hc := Complex.continuous_ofReal.comp (continuous_cross3_component n center c)
  obtain ⟨C, hC⟩ := (hU.isCompact_closure.image hc).isBounded.exists_norm_le
  exact ⟨C, fun x hx => hC _ (mem_image_of_mem _ (subset_closure hx))⟩

/-- Only the scalar entry needs domain membership for this integrability conclusion. -/
theorem angular_integrable {N : ℕ} {U : Set R3} {a : ℝ}
    (hU : Bornology.IsBounded U) (n center : R3) (u v : ContainerJet N)
    (hv : v ∈ containerFormDomain N U a) :
    Integrable (angularIntegrand n center v u) (ambientLaw N) := by
  have hs := domain_scalar_support hv
  unfold angularIntegrand
  simp_rw [Finset.mul_sum]
  apply integrable_finsetSum
  intro p hp
  obtain ⟨C, hC⟩ := cross3_component_bound hU n center p.2
  have hc : Continuous (fun X : Ambient N =>
      (cross3 n (position X p.1 - center) p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((continuous_cross3_component n center p.2).comp (continuous_position p.1))
  have hm : MemLp (fun X : Ambient N =>
      star (scalar v X) * (cross3 n (position X p.1 - center) p.2 : ℂ)) 2
      (ambientLaw N) := by
    apply (Lp.memLp (scalar v)).of_le_mul (c := C)
      ((Lp.aestronglyMeasurable (scalar v)).star.mul hc.aestronglyMeasurable)
    filter_upwards [hs] with X hX
    change ‖star (scalar v X) * (cross3 n (position X p.1 - center) p.2 : ℂ)‖ ≤
      C * ‖scalar v X‖
    by_cases hx : X ∈ containerAllowed N U a
    · rw [norm_mul, norm_star, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC _ (hx.1 p.1)) (norm_nonneg _)
    · simp [hX hx]
  have hg : MemLp (fun X => -Complex.I * gradient u p X) 2 (ambientLaw N) :=
    (Lp.memLp (gradient u p)).const_mul (-Complex.I)
  convert hm.integrable_mul hg using 1
  funext X
  exact (mul_assoc _ _ _).symm

theorem ContainerAngularIntegrabilityStatement_holds :
    SFLean.Full.Operators.ContainerAngularIntegrabilityStatement := by
  intro N U a hU n center u v _ hv
  exact angular_integrable hU n center u v hv

end SFLean.Full.W.OPW015
