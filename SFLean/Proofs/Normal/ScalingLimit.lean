module

public import SFLean.Proofs.Normal.ScalingLimit_Finite
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

/-!
Corollary 1.4, manuscript edaf382, §10.6: centered thermodynamic limits
and the two covariance bounds. Moment convergence is the explicit N12b input.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace SFLean.Normal

/-- Node N13b: every strict subsequential distributional limit has the stated covariance bounds. -/
theorem node_n13 (G : TorusGas) : NodeN13Statement G := by
  intro h12 h12b _hbasic hpc hvar hiso c0 c1 κT α0 h11 a ρ T hreg N L hstd
    _hN hL hdensity hupper
  rcases hreg with ⟨ha, hρ, hdilute, _hα, _hκ, _hD, hT, hTstar⟩
  intro φ hφ Ω' mΩ' ν hν Winf hprob hdist
  obtain ⟨M, hM, hfour⟩ := hupper.2 4 (by norm_num)
  have hmom := h12b h12 (fun k => G.μ (N (φ k)) (L (φ k)) a T⁻¹)
    (fun k => scaledWind G (N (φ k)) (L (φ k)) a T⁻¹ ρ) ν Winf hdist M hM
    (fun k => by simpa only [Real.rpow_ofNat] using hfour (φ k))
  refine ⟨?_, fun i j => (hmom.2 i j).1, ?_⟩
  · intro i
    refine ⟨(hmom.1 i).1, ?_⟩
    have hz : Tendsto (fun k => ∫ ω,
        scaledWind G (N (φ k)) (L (φ k)) a T⁻¹ ρ ω i
          ∂(G.μ (N (φ k)) (L (φ k)) a T⁻¹)) atTop (𝓝 (0 : ℝ)) := by
      convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) using 1
      funext k
      exact (ScalingLimit.scaled_mean G hiso _ _ _ _ _ (hstd (φ k)) hρ i).2
    exact tendsto_nhds_unique (hmom.1 i).2.2 hz
  · intro u
    let Q : ℕ → ℝ := fun k => ∑ i, ∑ j, u i * u j *
      ∫ ω, scaledWind G (N (φ k)) (L (φ k)) a T⁻¹ ρ ω i *
        scaledWind G (N (φ k)) (L (φ k)) a T⁻¹ ρ ω j
          ∂(G.μ (N (φ k)) (L (φ k)) a T⁻¹)
    let q : ℝ := ∑ i, ∑ j, u i * u j * ∫ ω, Winf ω i * Winf ω j ∂ν
    have hQ : Tendsto Q atTop (𝓝 q) := by
      exact tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ =>
        ((hmom.2 i j).2.2).const_mul (u i * u j)))
    have hfinite (k : ℕ) : Q k =
        ((Real.sqrt (T⁻¹ * ρ * L (φ k)))⁻¹ ^ 2 *
          variance (W1 G (N (φ k)) (L (φ k)) a T⁻¹)
            (G.μ (N (φ k)) (L (φ k)) a T⁻¹)) * sqNorm u := by
      dsimp [Q]
      simp_rw [ScalingLimit.scaled_product G hiso _ _ _ _ _ (hstd (φ k)) hρ]
      exact ScalingLimit.diagonal_form u _
    have hs : 0 ≤ sqNorm u := Finset.sum_nonneg (fun i _ => sq_nonneg (u i))
    have hratio : Tendsto (fun k => rhoL (N (φ k)) (L (φ k)) / ρ) atTop (𝓝 1) := by
      simpa only [Function.comp_def, div_self hρ.ne'] using
        (hdensity.comp hφ.tendsto_atTop).div_const ρ
    have hratio_nonneg (k : ℕ) : 0 ≤ rhoL (N (φ k)) (L (φ k)) / ρ := by
      have hLpos := (hstd (φ k)).2.1
      dsimp [rhoL]
      positivity
    have hupperq : q ≤ 2 * sqNorm u := by
      apply le_of_tendsto_of_tendsto hQ
        (show Tendsto (fun k => 2 * (rhoL (N (φ k)) (L (φ k)) / ρ) * sqNorm u)
          atTop (𝓝 (2 * sqNorm u)) by simpa using (hratio.const_mul 2).mul_const (sqNorm u))
      exact Eventually.of_forall fun k => by
        rw [hfinite]
        exact mul_le_mul_of_nonneg_right
          (ScalingLimit.scaled_coefficient_le G hvar _ _ _ _ _ (hstd (φ k)) hρ) hs
    let A : ℝ := c1 * (ρ * a ^ 3) ^ (3 / 8 : ℝ)
    have hlowerq (δ : ℝ) (hδ : 0 < δ) : 2 * (A - δ) * sqNorm u ≤ q := by
      have hstiff := h11.2.2 a ρ ha hρ hdilute T hT hTstar N L hL hdensity δ hδ
      have hlim : Tendsto (fun k =>
          2 * (rhoL (N (φ k)) (L (φ k)) / ρ) * (A - δ) * sqNorm u)
          atTop (𝓝 (2 * (A - δ) * sqNorm u)) := by
        simpa using ((hratio.const_mul 2).mul_const (A - δ)).mul_const (sqNorm u)
      apply le_of_tendsto_of_tendsto hlim hQ
      filter_upwards [hφ.tendsto_atTop.eventually hstiff] with k hk
      rw [hfinite, ScalingLimit.scaled_coefficient_pc G hpc _ _ _ _ _ (hstd (φ k)) hρ hT]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk.2 (mul_nonneg (by norm_num) (hratio_nonneg k))) hs
    have hlower : 2 * A * sqNorm u ≤ q := by
      by_cases hs0 : sqNorm u = 0
      · have h := hlowerq 1 (by norm_num)
        simpa only [hs0, mul_zero] using h
      · have hspos : 0 < sqNorm u := lt_of_le_of_ne hs (Ne.symm hs0)
        by_contra h
        have hgap : 0 < 2 * A * sqNorm u - q := sub_pos.mpr (lt_of_not_ge h)
        have hδ : 0 < (2 * A * sqNorm u - q) / (4 * sqNorm u) :=
          div_pos hgap (by positivity)
        have h := hlowerq _ hδ
        have he := div_mul_cancel₀ (2 * A * sqNorm u - q)
          (ne_of_gt (show 0 < 4 * sqNorm u by positivity))
        nlinarith
    exact ⟨by simpa [A, q, mul_assoc] using hlower, hupperq⟩

end SFLean.Normal
