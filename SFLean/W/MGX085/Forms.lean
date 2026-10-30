module

public import SFLean.W.MGX085.Multiplication

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX085
open SFLean.Full.Magnetic

theorem magneticIntegrand_sub_right (p : Problem) (v u w : Jet p) :
    magneticIntegrand p v (u - w) =ᵐ[Operators.torusLaw p.N p.M]
      fun X => magneticIntegrand p v u X - magneticIntegrand p v w X := by
  have hg : ∀ᵐ X ∂Operators.torusLaw p.N p.M,
      ∀ d, (Operators.gradient u d - Operators.gradient w d) X =
        Operators.gradient u d X - Operators.gradient w d X :=
    (ae_all_iff).2 (fun d => Lp.coeFn_sub (Operators.gradient u d) (Operators.gradient w d))
  filter_upwards [Lp.coeFn_sub (Operators.scalar u) (Operators.scalar w), hg] with X hs hg
  simp only [magneticIntegrand, scalar_sub, gradient_sub, hs, hg, Pi.sub_apply,
    mul_sub, Finset.sum_sub_distrib]
  ring

theorem shiftedPair_sub_right (hint : N14IntegrabilityStatement) (p : Problem) (hp : Valid p)
    (v u w : Jet p) (hv : v ∈ formDomain p) (hu : u ∈ formDomain p)
    (hw : w ∈ formDomain p) :
    shiftedPair p v (u - w) = shiftedPair p v u - shiftedPair p v w := by
  unfold shiftedPair magneticPair
  rw [scalar_sub, inner_sub_right,
    integral_congr_ae (magneticIntegrand_sub_right p v u w),
    integral_sub (hint p hp v hv u hu) (hint p hp v hv w hw)]
  ring

theorem shiftedPair_potential_difference (hint : N14IntegrabilityStatement)
    (p : Problem) (hp : Valid p) (V : State p → ℝ) (hV : Continuous V)
    (hb : ∀ X, |V X| ≤ p.bound) (v u : Jet p)
    (hv : v ∈ formDomain p) (hu : u ∈ formDomain p) (g : Hilbert p)
    (hg : g =ᵐ[Operators.torusLaw p.N p.M] potentialError p V (Operators.scalar u)) :
    shiftedPair (withPotential p V) v u =
      shiftedPair p v u + inner ℂ (Operators.scalar v) g := by
  have hpV := valid_withPotential p hp V hV hb
  have hdiff : (fun X => magneticIntegrand (withPotential p V) v u X -
      magneticIntegrand p v u X) =ᵐ[Operators.torusLaw p.N p.M]
      fun X => inner ℂ (Operators.scalar v X) (g X) := by
    filter_upwards [hg] with X hX
    rw [hX]
    dsimp only [magneticIntegrand, potentialError, coefficient, withPotential]
    simp only [RCLike.inner_apply, starRingEnd_apply, Complex.ofReal_sub]
    ring
  have hi : magneticPair (withPotential p V) v u - magneticPair p v u =
      inner ℂ (Operators.scalar v) g := by
    exact (integral_sub (hint _ hpV v hv u hu) (hint _ hp v hv u hu)).symm.trans
      (integral_congr_ae hdiff)
  unfold shiftedPair
  change magneticPair (withPotential p V) v u +
    ((shift p + 1 : ℝ) : ℂ) * inner ℂ (Operators.scalar v) (Operators.scalar u) = _
  linear_combination hi

end SFLean.Full.W.MGX085
