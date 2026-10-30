module

public import SFLean.W.AFD26.EnergyProjection

@[expose] public section

noncomputable section

open Classical MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace SFLean.Full.W.AFD26

open SFLean.Full.Thermal.Energy SFLean.Full.W.THX006

variable {Ω : Type*} [MeasurableSpace Ω] {g : Geometry} {i : ℕ}

def reconstructedJet (μ : Measure Ω) (v : Ω → Jet g i) (τ : State g i)
    (n : ℕ) : Jet g i :=
  ((τ.vector n).1,
    ((τ.weight n : ℂ)⁻¹ • jetCovariance μ v (τ.vector n).1).2)

def reconstructedState (μ : Measure Ω) (v : Ω → Jet g i) (τ : State g i) :
    State g i := ⟨τ.weight, reconstructedJet μ v τ⟩

theorem reconstructedJet_eq {μ : Measure Ω} {v : Ω → Jet g i}
    (hv : MemLp v 2 μ) (τ : State g i) (n : ℕ)
    (he : covariance μ (fun x => (v x).1) (τ.vector n).1 =
      (τ.weight n : ℂ) • (τ.vector n).1) (hn : 0 < τ.weight n) :
    reconstructedJet μ v τ n =
      (τ.weight n : ℂ)⁻¹ • jetCovariance μ v (τ.vector n).1 := by
  apply Prod.ext
  · change (τ.vector n).1 = (τ.weight n : ℂ)⁻¹ •
        (jetCovariance μ v (τ.vector n).1).1
    rw [jetCovariance_scalar hv, he, inv_smul_smul₀]
    exact_mod_cast hn.ne'
  · rfl

theorem jetCovariance_direction {μ : Measure Ω} {v : Ω → Jet g i}
    (hv : MemLp v 2 μ) (f : Scalar g i) (p : Direction i) :
    (jetCovariance μ v f).2 p = ∫ x, inner ℂ (v x).1 f • (v x).2 p ∂μ := by
  let D : Jet g i →L[ℂ] Scalar g i :=
    (ContinuousLinearMap.proj p).comp (ContinuousLinearMap.snd ℂ _ _)
  exact (D.integral_comp_comm (jetCovariance_integrable hv f)).symm

theorem reconstructedJet_direction {μ : Measure Ω} {v : Ω → Jet g i}
    (hv : MemLp v 2 μ) (τ : State g i) (n : ℕ) (p : Direction i)
    (hn : 0 < τ.weight n) :
    (∫ x, inner ℂ (v x).1 (τ.vector n).1 • (v x).2 p ∂μ) =
      (τ.weight n : ℂ) • (reconstructedJet μ v τ n).2 p := by
  rw [← jetCovariance_direction hv]
  change _ = (τ.weight n : ℂ) •
    ((τ.weight n : ℂ)⁻¹ • (jetCovariance μ v (τ.vector n).1).2 p)
  rw [smul_inv_smul₀]
  exact_mod_cast hn.ne'

theorem reconstructedJet_zero_gradient {μ : Measure Ω} {v : Ω → Jet g i}
    (τ : State g i) (n : ℕ) (hn : τ.weight n = 0) :
    (reconstructedJet μ v τ n).2 = 0 := by
  simp [reconstructedJet, hn]

theorem covariance_coefficient_gram {μ : Measure Ω} {v : Ω → Jet g i}
    (hv : MemLp v 2 μ) {τ : State g i} (hτ : spectralStateValid τ)
    (he : ∀ n, 0 < τ.weight n →
      covariance μ (fun x => (v x).1) (τ.vector n).1 =
        (τ.weight n : ℂ) • (τ.vector n).1)
    (n m : ℕ) (hn : 0 < τ.weight n) (hm : 0 < τ.weight m) :
    (∫ x, inner ℂ (v x).1 (τ.vector n).1 *
      inner ℂ (τ.vector m).1 (v x).1 ∂μ) =
      if n = m then (τ.weight n : ℂ) else 0 := by
  have hs := (memLp_two_iff_integrable_sq_norm hv.fst.aestronglyMeasurable).mp hv.fst
  calc
    _ = inner ℂ (τ.vector m).1
        (covariance μ (fun x => (v x).1) (τ.vector n).1) := by
      rw [covariance_pair hv.fst.aestronglyMeasurable hs]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => mul_comm _ _)
    _ = _ := by
      rw [he n hn, inner_smul_right]
      split_ifs with h
      · subst m
        rw [inner_self_eq_norm_sq_to_K, hτ.2.2.1 n hn]
        simp
      · rw [hτ.2.2.2 m n hm hn (Ne.symm h), mul_zero]

theorem reconstructed_direction_summable {μ : Measure Ω} {v : Ω → Jet g i}
    (hv : MemLp v 2 μ) {τ : State g i} (hτ : spectralStateValid τ)
    (he : ∀ n, 0 < τ.weight n →
      covariance μ (fun x => (v x).1) (τ.vector n).1 =
        (τ.weight n : ℂ) • (τ.vector n).1) (p : Direction i) :
    Summable (fun n => τ.weight n * ‖(reconstructedJet μ v τ n).2 p‖ ^ 2) := by
  have hG : MemLp (fun x => (v x).2 p) 2 μ := hv.snd.eval p
  let G : Lp (Scalar g i) 2 μ := hG.toLp (fun x => (v x).2 p)
  let a (n : ℕ) : Lp (Scalar g i) 2 μ :=
    coefficientVector μ (fun x => (v x).1) hv.fst (τ.vector n).1
      ((reconstructedJet μ v τ n).2 p)
  have hz (n : ℕ) (hn : τ.weight n = 0) : a n = 0 := by
    apply Lp.ext
    filter_upwards [coefficientVector_coe hv.fst (τ.vector n).1
      ((reconstructedJet μ v τ n).2 p),
      Lp.coeFn_zero (Scalar g i) 2 μ] with x hx hx0
    change a n x = _ at hx ⊢
    simpa only [reconstructedJet_zero_gradient τ n hn, Pi.zero_apply, smul_zero,
      hx0] using hx
  have hinner (n m : ℕ) (hn : 0 < τ.weight n) (hm : 0 < τ.weight m) :
      inner ℂ (a n) (a m) =
        (if n = m then (τ.weight n : ℂ) else 0) *
          inner ℂ ((reconstructedJet μ v τ n).2 p)
            ((reconstructedJet μ v τ m).2 p) := by
    rw [coefficientVector_inner, covariance_coefficient_gram hv hτ he n m hn hm]
  have ho : ∀ n m, n ≠ m → inner ℂ (a n) (a m) = 0 := by
    intro n m hnm
    by_cases hn : 0 < τ.weight n
    · by_cases hm : 0 < τ.weight m
      · rw [hinner n m hn hm, ite_eq_right hnm, zero_mul]
      · rw [hz m (le_antisymm (le_of_not_gt hm) (hτ.1 m)), inner_zero_right]
    · rw [hz n (le_antisymm (le_of_not_gt hn) (hτ.1 n)), inner_zero_left]
  have hnrm (n : ℕ) : ‖a n‖ ^ 2 =
      τ.weight n * ‖(reconstructedJet μ v τ n).2 p‖ ^ 2 := by
    by_cases hn : 0 < τ.weight n
    · have hh := hinner n n hn hn
      simp only [ite_true, inner_self_eq_norm_sq_to_K] at hh
      have hc : ((‖a n‖ ^ 2 : ℝ) : ℂ) =
          ((τ.weight n * ‖(reconstructedJet μ v τ n).2 p‖ ^ 2 : ℝ) : ℂ) := by
        calc
          _ = (RCLike.ofReal ‖a n‖ : ℂ) ^ 2 := Complex.ofReal_pow _ _
          _ = (τ.weight n : ℂ) *
              (RCLike.ofReal ‖(reconstructedJet μ v τ n).2 p‖ : ℂ) ^ 2 := hh
          _ = _ := by
            rw [Complex.ofReal_mul, Complex.ofReal_pow]
            rfl
      exact Complex.ofReal_injective hc
    · have hn0 := le_antisymm (le_of_not_gt hn) (hτ.1 n)
      rw [hz n hn0, hn0]
      simp
  have hp : ∀ n, inner ℂ (a n) G = inner ℂ (a n) (a n) := by
    intro n
    by_cases hn : 0 < τ.weight n
    · rw [coefficientVector_inner_function]
      have hi : (∫ x, inner ℂ (v x).1 (τ.vector n).1 • G x ∂μ) =
          ∫ x, inner ℂ (v x).1 (τ.vector n).1 • (v x).2 p ∂μ :=
        integral_congr_ae (hG.coeFn_toLp.mono (fun x hx => congrArg (_ • ·) hx))
      change inner ℂ ((reconstructedJet μ v τ n).2 p)
        (∫ x, inner ℂ (v x).1 (τ.vector n).1 • G x ∂μ) = _
      rw [hi, reconstructedJet_direction hv τ n p hn, inner_smul_right,
        hinner n n hn hn]
      simp
    · rw [hz n (le_antisymm (le_of_not_gt hn) (hτ.1 n))]
      simp
  exact (orthogonal_projection_summable a G ho hp).congr hnrm

theorem reconstructedState_finiteKinetic {μ : Measure Ω} {v : Ω → Jet g i}
    (hv : MemLp v 2 μ) {τ : State g i} (hτ : spectralStateValid τ)
    (he : ∀ n, 0 < τ.weight n →
      covariance μ (fun x => (v x).1) (τ.vector n).1 =
        (τ.weight n : ℂ) • (τ.vector n).1) :
    finiteKinetic (reconstructedState μ v τ) := by
  change Summable (fun n => τ.weight n * ∑ p : Direction i,
    ‖(reconstructedJet μ v τ n).2 p‖ ^ 2)
  simp_rw [Finset.mul_sum]
  exact summable_sum (fun p _ => reconstructed_direction_summable hv hτ he p)

end SFLean.Full.W.AFD26
