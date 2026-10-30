module

public import SFLean.W.MGX042.Form

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate

namespace SFLean.Full.W.MGX042
open SFLean.Full.Defs SFLean.Full.Operators SFLean.Full.Magnetic

theorem testComponent_coe (p : Problem) {f : State p → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift p.N => f (project p.N p.M Y))) (d : Direction p.N) :
    testComponent p f d =ᵐ[torusLaw p.N p.M] fun X =>
      -torusDerivative p.N p.M (torusDerivative p.N p.M f d) d X +
      (2 * Complex.I) * ((coefficient p X d : ℂ) * torusDerivative p.N p.M f d X) +
      (coefficient p X d : ℂ)^2 * f X := by
  let F := toL2 (torusLaw p.N p.M) f
  let D := toL2 (torusLaw p.N p.M) (torusDerivative p.N p.M f d)
  let DD := toL2 (torusLaw p.N p.M)
    (torusDerivative p.N p.M (torusDerivative p.N p.M f d) d)
  let A := coefficientMul p d
  filter_upwards [Lp.coeFn_add (-DD + (2 * Complex.I) • A D) (A (A F)),
    Lp.coeFn_add (-DD) ((2 * Complex.I) • A D), Lp.coeFn_neg DD,
    Lp.coeFn_smul (2 * Complex.I) (A D), coefficientMul_coe p d D,
    coefficientMul_coe p d (A F), coefficientMul_coe p d F,
    toL2_coe (smooth_memLp hf), toL2_coe (smooth_memLp (torus_partial_smooth hf d)),
    toL2_coe (smooth_memLp (torus_partial_smooth (torus_partial_smooth hf d) d))]
    with X h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  change (-DD + (2 * Complex.I) • A D + A (A F)) X = _
  rw [h₁, Pi.add_apply, h₂, Pi.add_apply, h₃, Pi.neg_apply, h₄,
    Pi.smul_apply, smul_eq_mul, h₅, h₆, h₇, h₈, h₉, h₁₀]
  ring

def testVector (p : Problem) (hp : Valid p) (f : State p → ℂ) : Hilbert p :=
  ∑ d, testComponent p f d + potentialMul p hp (toL2 (torusLaw p.N p.M) f)

theorem testVector_coe (p : Problem) (hp : Valid p) {f : State p → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift p.N => f (project p.N p.M Y))) :
    testVector p hp f =ᵐ[torusLaw p.N p.M] testHamiltonian p f := by
  filter_upwards [Lp.coeFn_add (∑ d, testComponent p f d)
      (potentialMul p hp (toL2 (torusLaw p.N p.M) f)),
    Lp.coeFn_fun_finsetSum Finset.univ (testComponent p f),
    ae_all_iff.mpr (fun d => testComponent_coe p hf d),
    potentialMul_coe p hp (toL2 (torusLaw p.N p.M) f), toL2_coe (smooth_memLp hf)]
    with X h₁ h₂ h₃ h₄ h₅
  change ((∑ d, testComponent p f d) + potentialMul p hp (toL2 _ f)) X = _
  rw [h₁, Pi.add_apply, h₂, h₄, h₅]
  simp only [h₃, testHamiltonian, Complex.ofReal_add, Complex.ofReal_sum,
    Complex.ofReal_pow, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem testHamiltonian_memLp (p : Problem) (hp : Valid p) {f : State p → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift p.N => f (project p.N p.M Y))) :
    MemLp (testHamiltonian p f) 2 (torusLaw p.N p.M) :=
  (memLp_congr_ae (testVector_coe p hp hf)).mp (Lp.memLp (testVector p hp f))

theorem testHamiltonian_toL2 (p : Problem) (hp : Valid p) {f : State p → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift p.N => f (project p.N p.M Y))) :
    toL2 (torusLaw p.N p.M) (testHamiltonian p f) = testVector p hp f := by
  apply Lp.ext
  exact (toL2_coe (testHamiltonian_memLp p hp hf)).trans (testVector_coe p hp hf).symm

theorem test_magnetic_pair (p : Problem) (hp : Valid p) {f : State p → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift p.N => f (project p.N p.M Y))) (u : Jet p) (hu : u ∈ formDomain p) :
    magneticPair p (testJet p f) u =
      inner ℂ (toL2 (torusLaw p.N p.M) (testHamiltonian p f)) (scalar u) := by
  rw [magneticPair_inner p hp, testHamiltonian_toL2 p hp hf]
  simp_rw [testComponent_pair p u hu hf]
  rw [testVector, inner_add_left, sum_inner]
  rfl

theorem N14TestPairingStatement_holds : SFLean.Full.Magnetic.N14TestPairingStatement := by
  intro _ p hp f hf u hu
  rw [shiftedPair, test_magnetic_pair p hp.1 hf.1 u hu, inner_add_left, inner_smul_left]
  simp only [Complex.star_def, Complex.conj_ofReal]

end SFLean.Full.W.MGX042
