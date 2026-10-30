module

public import SFLean.Full.Operators.Foundation
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators
open SFLean.Full.Operators

namespace SFLean.Full.W.OPW018

theorem isClosed_supported {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (S : Set α) (hS : MeasurableSet S) :
    IsClosed {u : Lp ℂ 2 μ | ∀ᵐ x ∂μ, x ∉ S → u x = 0} := by
  let R : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 (μ.restrict Sᶜ) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
      (by simpa using Measure.restrict_le_self (μ := μ) (s := Sᶜ))
  have hR (u : Lp ℂ 2 μ) : (R u : α → ℂ) =ᵐ[μ.restrict Sᶜ] u :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ u
  have heq : {u : Lp ℂ 2 μ | ∀ᵐ x ∂μ, x ∉ S → u x = 0} = {u | R u = 0} := by
    ext u
    change (∀ᵐ x ∂μ, x ∉ S → u x = 0) ↔ R u = 0
    rw [Lp.ext_iff]
    have hzero := Lp.coeFn_zero ℂ 2 (μ.restrict Sᶜ)
    constructor
    · intro hu
      exact ((hR u).trans ((ae_restrict_iff' hS.compl).2 hu)).trans hzero.symm
    · intro hu
      exact (ae_restrict_iff' hS.compl).1 ((hR u).symm.trans (hu.trans hzero))
  rw [heq]
  exact isClosed_eq R.continuous continuous_const

theorem scalar_support {N : ℕ} {U : Set R3} {a : ℝ}
    (S : Set (Ambient N)) (hS : MeasurableSet S) (hcontain : containerAllowed N U a ⊆ S)
    (u : ContainerJet N) (hu : u ∈ containerFormDomain N U a) :
    ∀ᵐ X ∂ambientLaw N, X ∉ S → scalar u X = 0 := by
  have hc : IsClosed {u : ContainerJet N | ∀ᵐ X ∂ambientLaw N, X ∉ S → scalar u X = 0} :=
    (isClosed_supported (ambientLaw N) S hS).preimage
      (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => ContainerL2 N) none).continuous
  apply closure_minimal (t := {u : ContainerJet N |
    ∀ᵐ X ∂ambientLaw N, X ∉ S → scalar u X = 0}) ?_ hc hu
  rintro v ⟨f, _, _, hsupport, _, hf, hg, rfl⟩
  filter_upwards [hf.coeFn_toLp] with X hX hXS
  change hf.toLp f X = 0
  rw [hX]
  apply image_eq_zero_of_notMem_tsupport
  intro ht
  exact hXS (hcontain (hsupport ht))

theorem continuous_cross_component (n center : R3) (c : Fin 3) :
    Continuous (fun x : R3 => cross3 n (x - center) c) := by
  fin_cases c <;> simp only [cross3, cross_apply, WithLp.ofLp_toLp] <;> fun_prop

theorem continuous_angular_coefficient {N : ℕ} (n center : R3) (p : Direction N) :
    Continuous (fun X : Ambient N =>
      ((cross3 n (position X p.1 - center) p.2 : ℝ) : ℂ)) := by
  apply Complex.continuous_ofReal.comp
  apply (continuous_cross_component n center p.2).comp
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun c => PiLp.continuous_apply 2 _ (p.1, c))

theorem angular_integrable : ContainerAngularIntegrabilityStatement := by
  intro N U a hbounded n center u v hu hv
  have hp (p : Direction N) : Integrable (fun X : Ambient N =>
      star (scalar v X) *
        ((cross3 n (position X p.1 - center) p.2 : ℝ) : ℂ) *
        (-Complex.I * gradient u p X)) (ambientLaw N) := by
    obtain ⟨C, hC⟩ :=
      (hbounded.isCompact_closure.image (continuous_cross_component n center p.2)).isBounded.exists_norm_le
    let coeff : Ambient N → ℂ := fun X =>
      ((cross3 n (position X p.1 - center) p.2 : ℝ) : ℂ)
    have hc : Continuous coeff := continuous_angular_coefficient n center p
    let S : Set (Ambient N) := {X | ‖coeff X‖ ≤ C}
    have hS : MeasurableSet S := (isClosed_le hc.norm continuous_const).measurableSet
    have hcontain : containerAllowed N U a ⊆ S := by
      intro X hX
      have hb := hC _ ⟨position X p.1, subset_closure (hX.1 p.1), rfl⟩
      simpa only [S, coeff, mem_ofPred_eq, Complex.norm_real] using hb
    have hs := scalar_support S hS hcontain v hv
    have hm : MemLp (fun X => star (scalar v X) * coeff X) 2 (ambientLaw N) := by
      apply (Lp.memLp (scalar v)).of_le_mul (c := C)
        ((Lp.aestronglyMeasurable (scalar v)).star.mul hc.aestronglyMeasurable)
      filter_upwards [hs] with X hX
      by_cases hXS : X ∈ S
      · change ‖star (scalar v X) * coeff X‖ ≤ C * ‖scalar v X‖
        rw [norm_mul, norm_star]
        calc
          ‖scalar v X‖ * ‖coeff X‖ ≤ ‖scalar v X‖ * C :=
            mul_le_mul_of_nonneg_left hXS (norm_nonneg _)
          _ = C * ‖scalar v X‖ := mul_comm _ _
      · simp [hX hXS]
    exact hm.integrable_mul ((Lp.memLp (gradient u p)).const_mul (-Complex.I))
  change Integrable (fun X => star (scalar v X) * ∑ p : Direction N,
    ((cross3 n (position X p.1 - center) p.2 : ℝ) : ℂ) *
      (-Complex.I * gradient u p X)) (ambientLaw N)
  simp_rw [Finset.mul_sum, ← mul_assoc]
  exact integrable_finsetSum _ fun p _ => by simpa only [mul_assoc] using hp p

end SFLean.Full.W.OPW018
