module

public import SFLean.W.MGX042.WeakDerivative

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate

namespace SFLean.Full.W.MGX042
open SFLean.Full.Defs SFLean.Full.Operators SFLean.Full.Magnetic

theorem potential_top (p : Problem) (hp : Valid p) :
    MemLp (fun X => (p.potential X : ℂ)) ∞ (torusLaw p.N p.M) := by
  rcases hp with ⟨_, _, _, hm, _, hb, _, _⟩
  apply memLp_top_of_bound (Complex.measurable_ofReal.comp hm).aestronglyMeasurable p.bound
  exact Eventually.of_forall fun X => by
    simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hb X

def potentialMul (p : Problem) (hp : Valid p) : Hilbert p →L[ℂ] Hilbert p :=
  OAI.L2Multiplier.clm _ (potential_top p hp)

theorem potentialMul_coe (p : Problem) (hp : Valid p) (u : Hilbert p) :
    potentialMul p hp u =ᵐ[torusLaw p.N p.M] fun X => (p.potential X : ℂ) * u X :=
  OAI.L2Multiplier.coe_clm _ (potential_top p hp) u

def covariant (p : Problem) (d : Direction p.N) (u : Jet p) : Hilbert p :=
  (-Complex.I) • gradient u d - coefficientMul p d (scalar u)

theorem covariant_coe (p : Problem) (d : Direction p.N) (u : Jet p) :
    covariant p d u =ᵐ[torusLaw p.N p.M] fun X =>
      -Complex.I * gradient u d X - (coefficient p X d : ℂ) * scalar u X := by
  filter_upwards [Lp.coeFn_sub ((-Complex.I) • gradient u d) (coefficientMul p d (scalar u)),
    Lp.coeFn_smul (-Complex.I) (gradient u d), coefficientMul_coe p d (scalar u)]
    with X h₁ h₂ h₃
  change (((-Complex.I) • gradient u d) - coefficientMul p d (scalar u)) X = _
  rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, smul_eq_mul, h₃]

theorem magneticPair_inner (p : Problem) (hp : Valid p) (v u : Jet p) :
    magneticPair p v u = ∑ d, inner ℂ (covariant p d v) (covariant p d u) +
      inner ℂ (potentialMul p hp (scalar v)) (scalar u) := by
  unfold magneticPair
  have hc : magneticIntegrand p v u =ᵐ[torusLaw p.N p.M] fun X =>
      (∑ d, inner ℂ (covariant p d v X) (covariant p d u X)) +
        inner ℂ (potentialMul p hp (scalar v) X) (scalar u X) := by
    filter_upwards [ae_all_iff.mpr (fun d => covariant_coe p d v),
      ae_all_iff.mpr (fun d => covariant_coe p d u), potentialMul_coe p hp (scalar v)]
      with X hv hu hpot
    unfold magneticIntegrand
    simp only [hv, hu, hpot, RCLike.inner_apply, Complex.star_def, map_mul,
      Complex.conj_ofReal]
    congr 1
    · apply Finset.sum_congr rfl
      intro d _
      ring
    · ring
  rw [integral_congr_ae hc, integral_add
    (integrable_finsetSum _ fun d _ => L2.integrable_inner (covariant p d v) (covariant p d u))
    (L2.integrable_inner (potentialMul p hp (scalar v)) (scalar u)),
    integral_finsetSum _ fun d _ => L2.integrable_inner (covariant p d v) (covariant p d u)]
  simp only [← L2.inner_def]

theorem covariant_inner (p : Problem) (d : Direction p.N) (v u : Jet p) :
    inner ℂ (covariant p d v) (covariant p d u) =
      inner ℂ (gradient v d) (gradient u d) +
      Complex.I * inner ℂ (coefficientMul p d (scalar v)) (gradient u d) -
      Complex.I * inner ℂ (coefficientMul p d (gradient v d)) (scalar u) +
      inner ℂ (coefficientMul p d (coefficientMul p d (scalar v))) (scalar u) := by
  simp only [covariant, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
    coefficientMul_inner]
  ring_nf
  simp only [Complex.I_sq]
  ring

def testComponent (p : Problem) (f : State p → ℂ) (d : Direction p.N) : Hilbert p :=
  -toL2 (torusLaw p.N p.M) (torusDerivative p.N p.M (torusDerivative p.N p.M f d) d) +
    (2 * Complex.I) • coefficientMul p d
      (toL2 (torusLaw p.N p.M) (torusDerivative p.N p.M f d)) +
    coefficientMul p d (coefficientMul p d (toL2 (torusLaw p.N p.M) f))

theorem testComponent_pair (p : Problem) (u : Jet p) (hu : u ∈ formDomain p)
    {f : State p → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift p.N => f (project p.N p.M Y))) (d : Direction p.N) :
    inner ℂ (covariant p d (testJet p f)) (covariant p d u) =
      inner ℂ (testComponent p f d) (scalar u) := by
  rw [covariant_inner]
  change inner ℂ (toL2 _ (torusDerivative p.N p.M f d)) (gradient u d) +
    Complex.I * inner ℂ (coefficientMul p d (toL2 _ f)) (gradient u d) -
    Complex.I * inner ℂ (coefficientMul p d (toL2 _ (torusDerivative p.N p.M f d))) (scalar u) +
    inner ℂ (coefficientMul p d (coefficientMul p d (toL2 _ f))) (scalar u) = _
  rw [weak_derivative p u hu (torus_partial_smooth hf d) d,
    coefficient_weak_derivative p u hu hf d]
  simp only [testComponent, inner_add_left, inner_neg_left, inner_smul_left,
    Complex.star_def, map_mul, map_ofNat, Complex.conj_I]
  ring

end SFLean.Full.W.MGX042
