module

public import SFLean.Full.Magnetic.FormNodes
public import OAI.Analysis.HardSphere.Comparison.LaplaceIntegrand

@[expose] public section

/-! The smooth-test Laplace equation from the generator and semigroup premises. -/
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology

namespace SFLean.Full.W.MGX043

open SFLean.Full.Magnetic

/-- The scalar correction contributed by an exponential semigroup shift. -/
lemma exp_shift_quotient (c : ℝ) :
    Tendsto (fun t : ℝ => t⁻¹ * (1 - Real.exp (-c * t))) (𝓝[>] 0) (𝓝 c) := by
  have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-c * t)) c 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-c)).exp.const_sub 1)
  simpa only [zero_add, mul_zero, neg_mul, Real.exp_zero, sub_self, sub_zero,
    smul_eq_mul] using hd.tendsto_slope_zero_right

/-- Multiplying an orbit by an exponential shifts its generator limit. -/
lemma shifted_generator_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u H : E) (T : ℝ → E) (c : ℝ)
    (h : Tendsto (fun t : ℝ => t⁻¹ • (u - T t)) (𝓝[>] 0) (𝓝 H)) :
    Tendsto (fun t : ℝ => t⁻¹ • (u - Real.exp (-c * t) • T t))
      (𝓝[>] 0) (𝓝 (H + c • u)) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-c * t)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
    have hc : Continuous (fun t : ℝ => Real.exp (-c * t)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hh := (he.smul h).add ((exp_shift_quotient c).smul (tendsto_const_nhds (x := u)))
  simp only [one_smul] at hh
  convert hh using 1
  funext t
  module

/-- A finite generator limit and clamped continuity fix the initial vector. -/
lemma generator_fixed_at_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u H : E) (T : ℝ → E) (hc : Continuous (fun t : ℝ => T (max 0 t)))
    (h : Tendsto (fun t : ℝ => t⁻¹ • (u - T t)) (𝓝[>] 0) (𝓝 H)) :
    T 0 = u := by
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hdiff : Tendsto (fun t : ℝ => u - T (max 0 t)) (𝓝[>] 0) (𝓝 0) := by
    have hh := hid.smul h
    simp only [zero_smul] at hh
    apply hh.congr'
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [max_eq_right (le_of_lt ht), smul_smul, mul_inv_cancel₀ (ne_of_gt ht), one_smul]
  have hh : Tendsto (fun t : ℝ => u - T (max 0 t)) (𝓝[>] 0) (𝓝 (u - T 0)) := by
    simpa only [max_self] using (tendsto_const_nhds (x := u)).sub
      ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  exact (sub_eq_zero.mp (tendsto_nhds_unique hh hdiff)).symm

/-- Transfer the Laplace difference quotient to a vector in the generator domain. -/
lemma semigroup_generator_laplace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (K : ℝ → E →L[ℂ] E)
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → K (s + t) = (K s).comp (K t))
    (hc : ∀ f, Continuous (fun t : ℝ => K (max 0 t) f))
    (hnorm : ∀ t, 0 ≤ t → ∀ f, ‖K t f‖ ≤ ‖f‖)
    (hself : ∀ t, IsSelfAdjoint (K t)) (u H f : E)
    (hgen : Tendsto (fun t : ℝ => t⁻¹ • (u - K t u)) (𝓝[>] 0) (𝓝 H)) :
    inner ℂ (H + u) (OAI.HardSphere.semigroupLaplace K f) = inner ℂ u f := by
  let v := OAI.HardSphere.semigroupLaplace K f
  have hz : K 0 u = u := generator_fixed_at_zero u H (fun t => K t u) (hc u) hgen
  have hL := hgen.inner (𝕜 := ℂ) (tendsto_const_nhds (x := v))
  have hR := (tendsto_const_nhds (x := u)).inner (𝕜 := ℂ)
    (OAI.HardSphere.semigroupLaplace_difference_tendsto K hadd hc hnorm f)
  have he (t : ℝ) : inner ℂ (t⁻¹ • (u - K t u)) v =
      inner ℂ u (t⁻¹ • (v - K t v)) := by
    have hs : inner ℂ (K t u) v = inner ℂ u (K t v) :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hself t)) u v
    rw [inner_smul_left_eq_smul, inner_smul_right_eq_smul,
      inner_sub_left, inner_sub_right, hs]
  simp_rw [he] at hL
  have hh := tendsto_nhds_unique hL hR
  have hp : inner ℂ u (K 0 f) = inner ℂ u f := by
    have hs : inner ℂ (K 0 u) f = inner ℂ u (K 0 f) :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hself 0)) u f
    rw [← hs, hz]
  rw [inner_sub_right, hp] at hh
  change inner ℂ (H + u) v = inner ℂ u f
  rw [inner_add_left, hh]
  abel

theorem N15LaplaceTestEquationStatement_holds :
    SFLean.Full.Magnetic.N15LaplaceTestEquationStatement := by
  intro hgen hsem p hp g hg f
  let u := SFLean.Full.Operators.scalar (testJet p g)
  let H := toL2 (SFLean.Full.Operators.torusLaw p.N p.M) (testHamiltonian p g)
  have hbase : Tendsto (fun t : ℝ => t⁻¹ • (u - transition p t u))
      (𝓝[>] 0) (𝓝 H) := (hgen p hp g hg).2.2
  have hs := hsem p hp.1
  have hshift : Tendsto (fun t : ℝ => t⁻¹ • (u - shiftedTransition p t u))
      (𝓝[>] 0) (𝓝 (H + shift p • u)) := by
    have hh := shifted_generator_limit u H (fun t => transition p t u) (shift p) hbase
    apply hh.congr'
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    have ht0 : 0 ≤ t := le_of_lt (show 0 < t from ht)
    simp only [shiftedTransition, smul_apply, max_eq_right ht0]
    exact congrArg (fun w : Hilbert p => t⁻¹ • (u - w))
      (RCLike.real_smul_eq_coe_smul (K := ℂ) (Real.exp (-shift p * t)) (transition p t u))
  have hpair := semigroup_generator_laplace (shiftedTransition p) hs.1 hs.2.1
    hs.2.2.1 hs.2.2.2 u (H + shift p • u) f hshift
  have he : H + ((shift p + 1 : ℝ) : ℂ) • u = (H + shift p • u) + u := by
    calc
      _ = H + (shift p + 1) • u := congrArg (H + ·)
        (RCLike.real_smul_eq_coe_smul (K := ℂ) (shift p + 1) u).symm
      _ = _ := by module
  change inner ℂ (H + ((shift p + 1 : ℝ) : ℂ) • u) (laplace p f) = inner ℂ u f
  rw [he]
  exact hpair

end SFLean.Full.W.MGX043
