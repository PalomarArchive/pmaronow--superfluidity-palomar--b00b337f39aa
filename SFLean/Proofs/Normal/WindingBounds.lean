module

public import SFLean.Statements.Normal.Nodes
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# Winding integrability and response bounds

Source: Aronow–Lopatto, edaf382, Chapter 3, Lemma 3.9, Theorem 3.10
and Proposition 3.14. The scalar node and the three specified imports are
explicit premises. Real winding vectors carry the Euclidean norm.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SFLean.Normal

/-- A measurable winding vector has measurable directional observables. -/
lemma winding_dot_measurable {Ω : Type} [MeasurableSpace Ω] {W : Ω → Z3}
    (hW : Measurable W) (u : R3) : Measurable (fun ω => dot u (W ω)) := by
  unfold dot
  apply Finset.measurable_sum
  intro i _
  have hi : Measurable (fun ω => W ω i) := (measurable_pi_apply i).comp hW
  fun_prop

/-- The directional variance proxy is nonnegative under the finite-box conditions. -/
lemma winding_proxy_nonneg (G : TorusGas) (N : ℕ) (L a β : ℝ)
    (h : Std G N L a β) (u : R3) : 0 ≤ sigmaSq N L β * sqNorm u := by
  have hβ : 0 < β := h.2.2.2.1
  have hs : 0 ≤ sqNorm u := Finset.sum_nonneg fun i _ => sq_nonneg (u i)
  unfold sigmaSq
  exact mul_nonneg (div_nonneg (by positivity) (sq_nonneg L)) hs

/-- Scaling the vector MGF estimate gives the scalar sub-Gaussian hypothesis. -/
lemma winding_hasSubgaussianMGF (G : TorusGas) (hScalar : NodeScalarStatement)
    (hBasic : BasicStatement G) (hMGF : Thm310MGFStatement G)
    (N : ℕ) (L a β : ℝ) (h : Std G N L a β) (u : R3) :
    HasSubgaussianMGF (fun ω => dot u (G.W N L a β ω))
      (Real.toNNReal (sigmaSq N L β * sqNorm u)) (G.μ N L a β) := by
  have : IsProbabilityMeasure (G.μ N L a β) := (hBasic.1 N L a β h).2
  apply (hScalar (G.μ N L a β) (fun ω => dot u (G.W N L a β ω))).1
    (Real.toNNReal (sigmaSq N L β * sqNorm u))
    (winding_dot_measurable (hMGF N L a β h).1 u)
  intro t
  have hd (w : Z3) : dot (t • u) w = t * dot u w := by
    simp [dot, Finset.mul_sum, mul_assoc]
  have hn : sqNorm (t • u) = t ^ 2 * sqNorm u := by
    simp [sqNorm, Finset.mul_sum, mul_pow]
  have hp : β * N * sqNorm (t • u) / L ^ 2 =
      (Real.toNNReal (sigmaSq N L β * sqNorm u) : ℝ) * t ^ 2 / 2 := by
    rw [Real.coe_toNNReal _ (winding_proxy_nonneg G N L a β h u), hn]
    unfold sigmaSq
    ring
  simpa only [hd, hp] using (hMGF N L a β h).2 (t • u)

/-- Directional measurability, square integrability, and exponential integrability. -/
theorem winding_integrability (G : TorusGas) (hScalar : NodeScalarStatement)
    (hBasic : BasicStatement G) (hMGF : Thm310MGFStatement G) :
    ThmIdIntegrabilityStatement G := by
  intro N L a β h u
  have hg := winding_hasSubgaussianMGF G hScalar hBasic hMGF N L a β h u
  exact ⟨winding_dot_measurable (hMGF N L a β h).1 u, hg.memLp 2,
    hg.integrable_exp_mul⟩

/-- The extended variance is bounded by the scalar second-moment estimate. -/
theorem winding_variance_bound (G : TorusGas) (hScalar : NodeScalarStatement)
    (hBasic : BasicStatement G) (hMGF : Thm310MGFStatement G) :
    ThmIdVarBoundStatement G := by
  intro N L a β h u
  have : IsProbabilityMeasure (G.μ N L a β) := (hBasic.1 N L a β h).2
  have hg := winding_hasSubgaussianMGF G hScalar hBasic hMGF N L a β h u
  have hLp := hg.memLp 2
  have hm := (hScalar (G.μ N L a β) (fun ω => dot u (G.W N L a β ω))).2.1 _ hg
  refine ⟨hLp, ?_⟩
  rw [← hLp.ofReal_variance_eq]
  apply ENNReal.ofReal_le_ofReal
  calc
    variance (fun ω => dot u (G.W N L a β ω)) (G.μ N L a β) ≤
        ∫ ω, dot u (G.W N L a β ω) ^ 2 ∂(G.μ N L a β) :=
      variance_le_expectation_sq hLp.aestronglyMeasurable
    _ ≤ sigmaSq N L β * sqNorm u := by
      simpa only [Real.coe_toNNReal _ (winding_proxy_nonneg G N L a β h u)] using hm.2

/-- Euclidean length is bounded by the sum of coordinate absolute values. -/
lemma realWind_norm_le_sum_abs (w : Z3) :
    ‖realWind w‖ ≤ ∑ i, |(w i : ℝ)| := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨Finset.sum_nonneg (fun i _ => abs_nonneg _), ?_⟩
  simpa only [realWind, Real.norm_eq_abs] using
    (Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun i : Fin 3 => |(w i : ℝ)|)
      (fun i _ => abs_nonneg _))

/-- The eight real directions with all coordinates equal to a sign. -/
def winding_sign_direction (s : Fin 3 → Bool) : R3 :=
  WithLp.toLp 2 (fun i => if s i then 1 else -1)

/-- Some sign direction attains the sum of absolute winding coordinates. -/
lemma winding_norm_le_signed_dot (w : Z3) :
    ∃ s : Fin 3 → Bool, ‖realWind w‖ ≤ dot (winding_sign_direction s) w := by
  let s : Fin 3 → Bool := fun i => decide (0 ≤ (w i : ℝ))
  refine ⟨s, (realWind_norm_le_sum_abs w).trans_eq ?_⟩
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  change |(w i : ℝ)| = (if decide (0 ≤ (w i : ℝ)) then 1 else -1) * (w i : ℝ)
  by_cases hi : 0 ≤ (w i : ℝ)
  · simp [hi, abs_of_nonneg hi]
  · simp [hi, abs_of_neg (lt_of_not_ge hi)]

/-- A finite sum of directional exponentials dominates each radial exponential. -/
theorem winding_radial_integrability (G : TorusGas) (hMGF : Thm310MGFStatement G)
    (hInt : ThmIdIntegrabilityStatement G) : LemIdMomentsTorusStatement G := by
  intro N L a β h r hr
  have hsum : Integrable (fun ω => ∑ s : Fin 3 → Bool,
      Real.exp (r * dot (winding_sign_direction s) (G.W N L a β ω)))
      (G.μ N L a β) := by
    apply integrable_finsetSum
    intro s _
    exact (hInt N L a β h (winding_sign_direction s)).2.2 r
  have hm : Measurable (fun ω => realWind (G.W N L a β ω)) :=
    (measurable_of_countable realWind).comp (hMGF N L a β h).1
  refine hsum.mono_nonneg (hm.norm.const_mul r).exp.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le) ?_
  apply Filter.Eventually.of_forall
  intro ω
  obtain ⟨s, hs⟩ := winding_norm_le_signed_dot (G.W N L a β ω)
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hr)).trans
    (Finset.single_le_sum
      (f := fun s : Fin 3 → Bool =>
        Real.exp (r * dot (winding_sign_direction s) (G.W N L a β ω)))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ s))

/-- PC and the finite coordinate variance estimate give the response interval. -/
theorem winding_response_bounds (G : TorusGas) (hPC : PCStatement G)
    (hVar : ThmIdVarBoundStatement G) : PropIdWindingBoundsStatement G := by
  intro N L a β h
  have hβ : 0 < β := h.2.2.2.1
  have hL : 0 < L := h.2.1
  have hN : (0 : ℝ) < N := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one h.1)
  let e : R3 := WithLp.toLp 2 (Pi.single 0 1)
  have hd (w : Z3) : dot e w = (w 0 : ℝ) := by
    simp [e, dot, Pi.single_apply]
  have hn : sqNorm e = 1 := by
    simp [e, sqNorm, Pi.single_apply]
  have hv : evariance (W1 G N L a β) (G.μ N L a β) ≤
      ENNReal.ofReal (sigmaSq N L β) := by
    change evariance (fun ω => (G.W N L a β ω 0 : ℝ)) (G.μ N L a β) ≤ _
    simpa only [hd, hn, mul_one] using (hVar N L a β h e).2
  have hs : 0 ≤ sigmaSq N L β := by
    unfold sigmaSq
    positivity
  have hb : variance (W1 G N L a β) (G.μ N L a β) ≤ sigmaSq N L β :=
    ENNReal.toReal_le_of_le_ofReal hs hv
  have hc : 0 ≤ β⁻¹ * L ^ 2 / (2 * N) := by positivity
  rw [hPC N L a β h]
  refine ⟨mul_nonneg hc (variance_nonneg _ _), ?_⟩
  calc
    β⁻¹ * L ^ 2 / (2 * N) * variance (W1 G N L a β) (G.μ N L a β) ≤
        β⁻¹ * L ^ 2 / (2 * N) * sigmaSq N L β := mul_le_mul_of_nonneg_left hb hc
    _ = 1 := by
      unfold sigmaSq
      field_simp

/-- Node N1b: exactly the four Chapter 3 consequences in the frozen contract. -/
theorem node_n1 (G : TorusGas) : NodeN1Statement G := by
  intro hScalar hBasic hMGF hPC
  have hi := winding_integrability G hScalar hBasic hMGF
  have hv := winding_variance_bound G hScalar hBasic hMGF
  exact ⟨hi, hv, winding_radial_integrability G hMGF hi,
    winding_response_bounds G hPC hv⟩

end SFLean.Normal
