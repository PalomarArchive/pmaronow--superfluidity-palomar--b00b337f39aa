module

public import SFLean.W.MGX107.Coefficients

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX107
open SFLean.Full.Magnetic SFLean.Full.Operators
open SFLean.Full.Defs

def scalarMap (p : Problem) : Jet p →L[ℂ] Hilbert p :=
  PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Paths.Direction p.N) => Hilbert p) none

def gradientMap (p : Problem) (d : Paths.Direction p.N) : Jet p →L[ℂ] Hilbert p :=
  PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Paths.Direction p.N) => Hilbert p) (some d)

def covariant (p : Problem) (d : Paths.Direction p.N) : Jet p →L[ℂ] Hilbert p :=
  (-Complex.I) • gradientMap p d - (coefficientMul p d).comp (scalarMap p)

theorem covariant_apply (p : Problem) (d : Paths.Direction p.N) (u : Jet p) :
    covariant p d u = (-Complex.I) • gradient u d - coefficientMul p d (scalar u) := rfl

theorem covariant_coe (p : Problem) (d : Paths.Direction p.N) (u : Jet p) :
    covariant p d u =ᵐ[torusLaw p.N p.M] fun X =>
      -Complex.I * gradient u d X - (coefficient p X d : ℂ) * scalar u X := by
  change ⇑((-Complex.I) • gradient u d - coefficientMul p d (scalar u)) =ᵐ[_] _
  filter_upwards [Lp.coeFn_sub ((-Complex.I) • gradient u d)
      (coefficientMul p d (scalar u)), Lp.coeFn_smul (-Complex.I) (gradient u d),
    coefficientMul_coe p d (scalar u)] with X hsub hsmul hmul
  simp only [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hmul]

theorem magneticIntegrand_ae (p : Problem) (hp : Valid p) (v u : Jet p) :
    magneticIntegrand p v u =ᵐ[torusLaw p.N p.M] fun X =>
      (∑ d, inner ℂ (covariant p d v X) (covariant p d u X)) +
        inner ℂ (scalar v X) (potentialMul p hp (scalar u) X) := by
  have hv := ae_all_iff.mpr (fun d => covariant_coe p d v)
  have hu := ae_all_iff.mpr (fun d => covariant_coe p d u)
  filter_upwards [hv, hu, potentialMul_coe p hp (scalar u)] with X hvX huX hpX
  simp only [magneticIntegrand, hvX, huX, hpX, RCLike.inner_apply, starRingEnd_apply]
  congr 1
  · apply Finset.sum_congr rfl
    intro d _
    ring
  · ring

theorem magneticIntegrand_integrable (p : Problem) (hp : Valid p) (v u : Jet p) :
    Integrable (magneticIntegrand p v u) (torusLaw p.N p.M) := by
  have hsum := integrable_finsetSum Finset.univ
    (fun d _ => L2.integrable_inner (𝕜 := ℂ) (covariant p d v) (covariant p d u))
  exact (hsum.add (L2.integrable_inner (𝕜 := ℂ) (scalar v)
    (potentialMul p hp (scalar u)))).congr (magneticIntegrand_ae p hp v u).symm

theorem magneticPair_representation (p : Problem) (hp : Valid p) (v u : Jet p) :
    magneticPair p v u =
      (∑ d, inner ℂ (covariant p d v) (covariant p d u)) +
        inner ℂ (scalar v) (potentialMul p hp (scalar u)) := by
  rw [magneticPair, integral_congr_ae (magneticIntegrand_ae p hp v u)]
  rw [integral_add (integrable_finsetSum Finset.univ
      (fun d _ => L2.integrable_inner (𝕜 := ℂ) (covariant p d v) (covariant p d u)))
    (L2.integrable_inner (𝕜 := ℂ) (scalar v) (potentialMul p hp (scalar u)))]
  rw [integral_finsetSum Finset.univ
    (fun d _ => L2.integrable_inner (𝕜 := ℂ) (covariant p d v) (covariant p d u))]
  rfl

theorem magneticPair_symmetric (p : Problem) (hp : Valid p) (u v : Jet p) :
    magneticPair p u v = star (magneticPair p v u) := by
  rw [magneticPair_representation p hp, magneticPair_representation p hp]
  change _ = (starRingEnd ℂ) _
  rw [map_add, map_sum]
  congr 1
  · simp only [inner_conj_symm]
  · exact potentialMul_symmetric p hp (scalar u) (scalar v)

theorem magneticPair_self_im (p : Problem) (hp : Valid p) (u : Jet p) :
    (magneticPair p u u).im = 0 := by
  have h := congrArg Complex.im (magneticPair_symmetric p hp u u)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

theorem magneticPair_laws (p : Problem) (hp : Valid p) (D : Set (Jet p)) :
    FormPairLaws D (magneticPair p) (fun u => (magneticPair p u u).re) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u _
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using magneticPair_self_im p hp u
  · intro u _ v _
    exact magneticPair_symmetric p hp u v
  · intro u _ v _ w _
    simp only [magneticPair_representation p hp, map_add, scalar,
      WithLp.ofLp_add, Pi.add_apply, inner_add_right, Finset.sum_add_distrib]
    ring
  · intro c u _ v _
    simp only [magneticPair_representation p hp, map_smul, scalar,
      WithLp.ofLp_smul, Pi.smul_apply, inner_smul_right]
    rw [mul_add, Finset.mul_sum]

def covariantEnergy (p : Problem) (u : Jet p) : ℝ := ∑ d, ‖covariant p d u‖ ^ 2

theorem magneticPair_self_re (p : Problem) (hp : Valid p) (u : Jet p) :
    (magneticPair p u u).re = covariantEnergy p u +
      (inner ℂ (scalar u) (potentialMul p hp (scalar u))).re := by
  rw [magneticPair_representation p hp]
  simp [covariantEnergy, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

theorem potential_form_bound (p : Problem) (hp : Valid p) (u : Jet p) :
    |(inner ℂ (scalar u) (potentialMul p hp (scalar u))).re| ≤
      p.bound * ‖scalar u‖ ^ 2 := by
  calc
    _ ≤ ‖inner ℂ (scalar u) (potentialMul p hp (scalar u))‖ := Complex.abs_re_le_norm _
    _ ≤ ‖scalar u‖ * ‖potentialMul p hp (scalar u)‖ := norm_inner_le_norm _ _
    _ ≤ ‖scalar u‖ * (p.bound * ‖scalar u‖) :=
      mul_le_mul_of_nonneg_left (potentialMul_norm p hp (scalar u)) (norm_nonneg _)
    _ = p.bound * ‖scalar u‖ ^ 2 := by ring

end SFLean.Full.W.MGX107
