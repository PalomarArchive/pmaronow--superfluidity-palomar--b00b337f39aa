module

public import SFLean.Statements.Normal.Nodes
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

/-!
Finite-box identities for Corollary 1.4, manuscript edaf382, §10.6.
All laws and all positivity assumptions are explicit.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace SFLean.Normal.ScalingLimit

/-- Scaling preserves the zero coordinate means. -/
theorem scaled_mean (G : TorusGas) (hiso : ThmIdIsotropyStatement G)
    (N : ℕ) (L a β ρ : ℝ) (hstd : Std G N L a β) (_hρ : 0 < ρ) (i : Fin 3) :
    Integrable (fun ω => scaledWind G N L a β ρ ω i) (G.μ N L a β) ∧
    ∫ ω, scaledWind G N L a β ρ ω i ∂(G.μ N L a β) = 0 := by
  have hi := (hiso N L a β hstd).1 i
  change Integrable (fun ω => (Real.sqrt (β * ρ * L))⁻¹ * (G.W N L a β ω i : ℝ)) _ ∧ _
  refine ⟨hi.1.const_mul _, ?_⟩
  change (∫ ω, (Real.sqrt (β * ρ * L))⁻¹ * (G.W N L a β ω i : ℝ) ∂(G.μ N L a β)) = 0
  rw [integral_const_mul, hi.2, mul_zero]

/-- Scaled second moments form a scalar diagonal matrix. -/
theorem scaled_product (G : TorusGas) (hiso : ThmIdIsotropyStatement G)
    (N : ℕ) (L a β ρ : ℝ) (hstd : Std G N L a β) (_hρ : 0 < ρ) (i j : Fin 3) :
    ∫ ω, scaledWind G N L a β ρ ω i * scaledWind G N L a β ρ ω j
      ∂(G.μ N L a β) =
      if i = j then (Real.sqrt (β * ρ * L))⁻¹ ^ 2 *
        variance (W1 G N L a β) (G.μ N L a β) else 0 := by
  have hi := (hiso N L a β hstd).1 i
  have hj := (hiso N L a β hstd).1 j
  have hij := ((hiso N L a β hstd).2.1 i j).2
  simp only [covariance, hi.2, hj.2, sub_zero] at hij
  change (∫ ω, ((Real.sqrt (β * ρ * L))⁻¹ * (G.W N L a β ω i : ℝ)) *
    ((Real.sqrt (β * ρ * L))⁻¹ * (G.W N L a β ω j : ℝ)) ∂(G.μ N L a β)) = _
  simp_rw [show ∀ s x y : ℝ, (s * x) * (s * y) = s ^ 2 * (x * y) by
    intros; ring]
  rw [integral_const_mul, hij]
  split_ifs <;> simp_all

/-- The diagonal coefficient is the density ratio times twice the response. -/
theorem scaled_coefficient_pc (G : TorusGas) (hpc : PCStatement G)
    (N : ℕ) (L a T ρ : ℝ) (hstd : Std G N L a T⁻¹) (hρ : 0 < ρ) (hT : 0 < T) :
    (Real.sqrt (T⁻¹ * ρ * L))⁻¹ ^ 2 *
      variance (W1 G N L a T⁻¹) (G.μ N L a T⁻¹) =
      2 * (rhoL N L / ρ) * G.fs N L a T := by
  have hL := hstd.2.1
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hstd.1)
  have hid := hpc N L a T⁻¹ hstd
  simp only [inv_inv] at hid
  rw [inv_pow, Real.sq_sqrt (by positivity : 0 ≤ T⁻¹ * ρ * L)]
  dsimp [rhoL]
  field_simp [hT.ne', hρ.ne', hL.ne', hN] at hid ⊢
  nlinarith [hid]

/-- The variance bound in direction coordinate 0 bounds the diagonal coefficient. -/
theorem scaled_coefficient_le (G : TorusGas) (hvar : ThmIdVarBoundStatement G) (N : ℕ) (L a β ρ : ℝ)
    (hstd : Std G N L a β) (hρ : 0 < ρ) :
    (Real.sqrt (β * ρ * L))⁻¹ ^ 2 *
      variance (W1 G N L a β) (G.μ N L a β) ≤ 2 * (rhoL N L / ρ) := by
  have hL := hstd.2.1
  have hβ := hstd.2.2.2.1
  have hv := hvar N L a β hstd (EuclideanSpace.single 0 1)
  have he : (fun ω => dot (EuclideanSpace.single 0 1) (G.W N L a β ω)) =
      W1 G N L a β := by
    funext ω
    simp [dot, W1, PiLp.single_apply]
  rw [he] at hv
  have hvreal : variance (W1 G N L a β) (G.μ N L a β) ≤ sigmaSq N L β := by
    have h := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hv.2
    simpa [variance, sqNorm, PiLp.single_apply, ENNReal.toReal_ofReal,
      show 0 ≤ sigmaSq N L β by dsimp [sigmaSq]; positivity] using h
  have hscale : (Real.sqrt (β * ρ * L))⁻¹ ^ 2 * sigmaSq N L β =
      2 * (rhoL N L / ρ) := by
    rw [inv_pow, Real.sq_sqrt (by positivity : 0 ≤ β * ρ * L)]
    dsimp [sigmaSq, rhoL]
    field_simp [hβ.ne', hL.ne', hρ.ne']
  rw [← hscale]
  exact mul_le_mul_of_nonneg_left hvreal (sq_nonneg _)

/-- The quadratic form of a scalar diagonal matrix. -/
theorem diagonal_form (u : R3) (v : ℝ) :
    (∑ i, ∑ j, u i * u j * (if i = j then v else 0)) = v * sqNorm u := by
  classical
  simp [sqNorm, Finset.mul_sum, pow_two, mul_comm]

end SFLean.Normal.ScalingLimit
