module

public import SFLean.Full.Winding.ScalingNodes
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.PATH036

open SFLean.Full.Defs.Paths SFLean.Full.Winding

theorem covariance_eq_moments (ν : Measure R3) (hp : IsProbabilityMeasure ν)
    (hLp : MemLp (id : R3 → R3) 2 ν) (i j : Fin 3) :
    covariance ν id i j = (∫ x, x i * x j ∂ν) -
      (∫ x, x i ∂ν) * (∫ x, x j ∂ν) := by
  let := hp
  exact ProbabilityTheory.covariance_eq_sub (hLp.eval_piLp i) (hLp.eval_piLp j)

theorem covariance_tendsto (ν : ℕ → Measure R3) (νInf : Measure R3)
    (hp : ∀ k, IsProbabilityMeasure (ν k)) (hpInf : IsProbabilityMeasure νInf)
    (hLp : ∀ k, MemLp (id : R3 → R3) 2 (ν k))
    (hLpInf : MemLp (id : R3 → R3) 2 νInf)
    (hmean : ∀ i, Tendsto (fun k => ∫ x, x i ∂ν k) atTop (𝓝 (∫ x, x i ∂νInf)))
    (hprod : ∀ i j, Tendsto (fun k => ∫ x, x i * x j ∂ν k) atTop
      (𝓝 (∫ x, x i * x j ∂νInf))) (i j : Fin 3) :
    Tendsto (fun k => covariance (ν k) id i j) atTop
      (𝓝 (covariance νInf id i j)) := by
  have heq : (fun k => covariance (ν k) id i j) =
      (fun k => (∫ x, x i * x j ∂ν k) - (∫ x, x i ∂ν k) * (∫ x, x j ∂ν k)) := by
    funext k
    exact covariance_eq_moments (ν k) (hp k) (hLp k) i j
  rw [heq, covariance_eq_moments νInf hpInf hLpInf i j]
  exact (hprod i j).sub ((hmean i).mul (hmean j))

theorem scaled_coefficient_bounds (hmain : ThmIdSubgaussianStatement)
    (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (lam c : ℝ)
    (hstd : Std N L a) (hupper : β.val * N / L.val ^ 3 ≤ lam)
    (hlower : c * L.val ≤ variance (bose N L a β) (fun s => winding N L s 0)) :
    c ≤ (Real.sqrt L.val)⁻¹ ^ 2 * variance (bose N L a β) (fun s => winding N L s 0) ∧
    (Real.sqrt L.val)⁻¹ ^ 2 * variance (bose N L a β) (fun s => winding N L s 0) ≤ 2 * lam := by
  have hvar := ((hmain N L a β hstd).2.2.2.2 (EuclideanSpace.single 0 1)).2
  have he : directional N L (EuclideanSpace.single 0 1) =
      (fun s => winding N L s 0) := by
    funext s
    simp [directional, EuclideanSpace.inner_single_left]
  rw [he] at hvar
  simp only [PiLp.norm_single, Real.norm_eq_abs, abs_one, one_pow, mul_one] at hvar
  have hs : (Real.sqrt L.val)⁻¹ ^ 2 = L.val⁻¹ := by
    rw [inv_pow, Real.sq_sqrt L.property.le]
  rw [hs, inv_mul_eq_div]
  constructor
  · exact (le_div_iff₀ L.property).2 hlower
  · calc
      _ ≤ sigmaSq N L β / L.val := div_le_div_of_nonneg_right hvar L.property.le
      _ = 2 * (β.val * N / L.val ^ 3) := by
        unfold sigmaSq
        field_simp
      _ ≤ 2 * lam := mul_le_mul_of_nonneg_left hupper (by norm_num)

theorem ScaledLimitCovarianceStatement_holds : ScaledLimitCovarianceStatement := by
  intro hmain htransport hlap hgeneric hweak N L a β lam c hstd hlam _hc hupper hlower
    φ _hφ νInf hpInf hconv
  let ν : ℕ → Measure R3 := fun k =>
    scaledLaw (N (φ k)) (L (φ k)) a (β (φ k)) (Real.sqrt (L (φ k)).val)⁻¹
  let v : ℕ → ℝ := fun k => (Real.sqrt (L (φ k)).val)⁻¹ ^ 2 *
    variance (bose (N (φ k)) (L (φ k)) a (β (φ k))) (fun s => winding (N (φ k)) (L (φ k)) s 0)
  have hfinite (k : ℕ) := htransport hmain (N (φ k)) (L (φ k)) a (β (φ k))
    (Real.sqrt (L (φ k)).val)⁻¹ (hstd (φ k))
  have hprob (k : ℕ) : IsProbabilityMeasure (ν k) := (hfinite k).1
  have hLp (k : ℕ) : MemLp (id : R3 → R3) 2 (ν k) := (hfinite k).2.2.1
  have hiso (k : ℕ) : isotropic (covariance (ν k) id) (v k) := (hfinite k).2.2.2.2
  have hsg (k : ℕ) : SubgaussianLaw (ν k) lam :=
    hlap hmain N L a β lam hstd hlam hupper (φ k)
  let C : ℝ := (3 : ℝ) ^ (4 : ℝ) * 4 * (4 * lam) ^ ((4 : ℝ) / 2) *
    Real.Gamma ((4 : ℝ) / 2)
  have hC : 0 ≤ C := by
    have hΓ := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 4 / 2)).le
    dsimp [C]
    positivity
  have hfour (k : ℕ) : radialMoment (ν k) id 4 ≤ ENNReal.ofReal C :=
    hgeneric (ν k) lam hlam (hsg k) 4 (by norm_num)
  obtain ⟨hLpInf, hmean, hprod⟩ := hweak ν νInf hprob hpInf hconv C hC hfour
  have hcov := covariance_tendsto ν νInf hprob hpInf hLp hLpInf
    (fun i => (hmean i).2) (fun i j => (hprod i j).2)
  have hvdiag (k : ℕ) : covariance (ν k) id 0 0 = v k := by
    simpa using hiso k 0 0
  have hvconv : Tendsto v atTop (𝓝 (covariance νInf id 0 0)) := by
    simpa only [hvdiag] using hcov 0 0
  have hbounds (k : ℕ) : c ≤ v k ∧ v k ≤ 2 * lam :=
    scaled_coefficient_bounds hmain (N (φ k)) (L (φ k)) a (β (φ k)) lam c
      (hstd (φ k)) (hupper (φ k)) (hlower (φ k))
  refine ⟨hLpInf, covariance νInf id 0 0, ?_, ?_, ?_⟩
  · exact ge_of_tendsto' hvconv (fun k => (hbounds k).1)
  · exact le_of_tendsto' hvconv (fun k => (hbounds k).2)
  · intro i j
    have heq (k : ℕ) : covariance (ν k) id i j = if i = j then v k else 0 := hiso k i j
    have ht : Tendsto (fun k => covariance (ν k) id i j) atTop
        (𝓝 (if i = j then covariance νInf id 0 0 else 0)) := by
      simp_rw [heq]
      by_cases hij : i = j
      · simpa only [ite_eq_left hij] using hvconv
      · simp only [ite_eq_right hij]
        exact tendsto_const_nhds
    exact tendsto_nhds_unique (hcov i j) ht

end SFLean.Full.W.PATH036
