module

public import SFLean.W.AFD26.CovarianceDomain
public import SFLean.W.THX002.StateEntropy
public import SFLean.W.THW021.ScalarInjectivity

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace SFLean.Full.W.RESID03

open SFLean.Full.Thermal.Energy THX006 AFD26

variable {Ω : Type*} [MeasurableSpace Ω] {g : Geometry} {j : ℕ}

theorem reconstructed_direction_sum_le {μ : Measure Ω} {v : Ω → Jet g j}
    (hv : MemLp v 2 μ) {τ : State g j} (hτ : spectralStateValid τ)
    (he : ∀ n, 0 < τ.weight n →
      covariance μ (fun x => (v x).1) (τ.vector n).1 =
        (τ.weight n : ℂ) • (τ.vector n).1) (p : Direction j) (s : Finset ℕ) :
    (∑ n ∈ s, τ.weight n * ‖(reconstructedJet μ v τ n).2 p‖ ^ 2) ≤
      ∫ x, ‖(v x).2 p‖ ^ 2 ∂μ := by
  have hG : MemLp (fun x => (v x).2 p) 2 μ := hv.snd.eval p
  let G : Lp (Scalar g j) 2 μ := hG.toLp (fun x => (v x).2 p)
  let a (n : ℕ) : Lp (Scalar g j) 2 μ :=
    coefficientVector μ (fun x => (v x).1) hv.fst (τ.vector n).1
      ((reconstructedJet μ v τ n).2 p)
  have hz (n : ℕ) (hn : τ.weight n = 0) : a n = 0 := by
    apply Lp.ext
    filter_upwards [coefficientVector_coe hv.fst (τ.vector n).1
      ((reconstructedJet μ v τ n).2 p),
      Lp.coeFn_zero (Scalar g j) 2 μ] with x hx hx0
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
  have hnorm : ‖G‖ ^ 2 = ∫ x, ‖(v x).2 p‖ ^ 2 ∂μ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
      ← integral_re (L2.integrable_inner G G)]
    apply integral_congr_ae
    filter_upwards [hG.coeFn_toLp] with x hx
    change (inner ℂ (G x) (G x)).re = _
    exact (congrArg (fun u : Scalar g j => (inner ℂ u u).re) hx).trans
      (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  simpa only [hnrm, hnorm] using orthogonal_projection_sum_le a G ho hp s

theorem covariance_kinetic_sum_le {μ : Measure Ω} {v : Ω → Jet g j}
    (hg : geometryValid g) {r : ℝ} (hv : MemLp v 2 μ)
    (hform : ∀ᵐ x ∂μ, v x ∈ formDomain g r j univ true)
    {τ : State g j} (hτ : stateValid r univ τ)
    (hpair : ∀ u w : Scalar g j, statePair τ u w =
      ∫ x, inner ℂ u (v x).1 * inner ℂ (v x).1 w ∂μ) (s : Finset ℕ) :
    (∑ n ∈ s, τ.weight n * kinetic (τ.vector n)) ≤ ∫ x, kinetic (v x) ∂μ := by
  have hs := stateValid_spectral hτ
  have h₂ := (memLp_two_iff_integrable_sq_norm hv.fst.aestronglyMeasurable).mp hv.fst
  have he (n : ℕ) (hn : 0 < τ.weight n) :
      covariance μ (fun x => (v x).1) (τ.vector n).1 =
        (τ.weight n : ℂ) • (τ.vector n).1 := by
    apply ext_inner_left ℂ
    intro u
    rw [covariance_pair hv.fst.aestronglyMeasurable h₂,
      ← hpair u (τ.vector n).1, ← THX002.stateOperator_pair hs,
      THX002.stateOperator_eigenvector hs hn]
  have hr := reconstructedState_valid hv hform hs he
  have hj (n : ℕ) (hn : 0 < τ.weight n) :
      reconstructedJet μ v τ n = τ.vector n := by
    exact THW021.ScalarInjectivityStatement_holds g hg r j univ true _ _
      (hr.2.2.1 n hn).1 (hτ.2.2.1 n hn).1 rfl
  have hweight (n : ℕ) (p : Direction j) :
      τ.weight n * ‖(reconstructedJet μ v τ n).2 p‖ ^ 2 =
        τ.weight n * ‖(τ.vector n).2 p‖ ^ 2 := by
    by_cases hn : 0 < τ.weight n
    · rw [hj n hn]
    · have hz := le_antisymm (le_of_not_gt hn) (hτ.1 n)
      simp only [hz, zero_mul]
  calc
    _ = ∑ p : Direction j, ∑ n ∈ s,
        τ.weight n * ‖(reconstructedJet μ v τ n).2 p‖ ^ 2 := by
      simp_rw [hweight]
      simp only [kinetic, Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ p : Direction j, ∫ x, ‖(v x).2 p‖ ^ 2 ∂μ :=
      Finset.sum_le_sum (fun p _ => reconstructed_direction_sum_le hv hs he p s)
    _ = _ := by
      rw [← integral_finsetSum Finset.univ (fun p _ =>
        (memLp_two_iff_integrable_sq_norm (hv.snd.eval p).aestronglyMeasurable).mp
          (hv.snd.eval p))]
      rfl

end SFLean.Full.W.RESID03
