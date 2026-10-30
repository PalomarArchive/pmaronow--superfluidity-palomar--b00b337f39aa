module

public import SFLean.W.RESID219.OneParticle

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID323
open SFLean.Full.Thermal.Energy

theorem oneParticle_basis (U : Set Point) (hU : geometryValid (.container U))
    (a : ℕ → ℝ)
    (ha : ∀ k, minmaxOn (formDomain (.container U) (-1) 1 univ false) kinetic k =
      (a k : EReal)) :
    ∃ v : ℕ → Jet (.container U) 1,
      Orthonormal ℂ (fun k => (v k).1) ∧
      closure (Submodule.span ℂ (range (fun k => (v k).1)) :
        Set (Scalar (.container U) 1)) = scalarCarrier (.container U) (-1) 1 true ∧
      ∀ k, weakEigenvector (.container U) (-1) 1 (fun _ => 0) (a k) (v k) := by
  obtain ⟨c, v, hc, _, hv, htotal, he⟩ :=
    DEDUP01.weak_basis_of_infinite (.container U) hU (-1) 1
      (DEDUP01.infinite_form (.container U) hU (-1) 1
        zero_lt_one (RESID219.container_one_nonzero U hU))
      (fun _ => 0) RESID219.zero_field_bounded
  have hac : a = c := by
    funext k
    have hlevel := le_antisymm
      (THW005.minmax_upper_of_ordered_weak_eigenvectors
        RESID219.zero_field_bounded hv he hc k)
      (THX001.minmax_lower_of_ordered_weak_eigenvectors
        RESID219.zero_field_bounded hv htotal hc he k)
    have hz : fieldEnergy (fun _ => 0) =
        (kinetic : Jet (.container U) 1 → ℝ) := funext RESID219.fieldEnergy_zero
    have h := ha k
    rw [DEDUP02.oneParticle_formDomain_eq] at h
    have hh : (a k : EReal) = (c k : EReal) := by
      simpa only [spectralLevel, hz, DEDUP02.oneParticle_formDomain_eq, h] using hlevel
    exact EReal.coe_injective hh
  exact ⟨v, hv, htotal, hac ▸ he⟩

theorem oneParticle_energy_nonneg {U : Set Point} {a : ℕ → ℝ}
    {v : ℕ → Jet (.container U) 1}
    (hv : Orthonormal ℂ (fun k => (v k).1))
    (he : ∀ k, weakEigenvector (.container U) (-1) 1 (fun _ => 0) (a k) (v k))
    (k : ℕ) : 0 ≤ a k := by
  have h := (he k).2 (v k) (he k).1
  rw [THW005.formPair_self, inner_self_eq_norm_sq_to_K, hv.norm_eq_one k] at h
  have henergy : kinetic (v k) = a k := by
    apply Complex.ofReal_injective
    simpa [RESID219.fieldEnergy_zero] using h
  rw [← henergy]
  exact kinetic_nonneg _

end SFLean.Full.W.RESID323
