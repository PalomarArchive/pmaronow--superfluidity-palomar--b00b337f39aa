module

public import SFLean.Full.Contrib.RESID313.Energy

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID313
open SFLean.Full.Contrib.RESID313

theorem kernelEnergy_transport {X ι H : Type} [MeasurableSpace X] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure X) (D : Set (Operators.FormJet (Lp ℂ 2 μ) ι))
    (q : Operators.FormJet (Lp ℂ 2 μ) ι → ℝ)
    (k : Defs.Paths.Duration → X → X → ℂ) (M : ℝ)
    (E : Set H) (v : H → ℝ) (e : H ≃ₗᵢ[ℂ] Operators.physicalSpace D)
    (hdomain : ∀ f : H,
      (∃ u ∈ D, Operators.scalar u = (e f : Lp ℂ 2 μ)) ↔ f ∈ E)
    (hvalue : ∀ f ∈ E, ∃ u ∈ D, Operators.scalar u = (e f : Lp ℂ 2 μ) ∧ q u = v f)
    (h : Contrib.BHYP.KernelEnergyStatement μ D q k M) :
    ∃ P : ℝ → H →L[ℂ] H, EnergyFamily E v P M ∧
      ∀ t (ht : 0 < t) (f g : H),
        Integrable (Contrib.BHYP.kernelPair μ (k ⟨t, ht⟩) (e f) (e g)) (μ.prod μ) ∧
        inner ℂ g (P t f) =
          ∫ z, Contrib.BHYP.kernelPair μ (k ⟨t, ht⟩) (e f) (e g) z ∂(μ.prod μ) := by
  obtain ⟨Q, hpair, hzero, hcomp, hcont, hsa, hbound, hdom, hval⟩ := h
  let P : ℝ → H →L[ℂ] H := fun t => e.symm.conjStarAlgEquiv (Q t)
  have hinner (t : ℝ) (f g : H) :
      inner ℂ g (P t f) = inner ℂ (e g) (Q t (e f)) := by
    change inner ℂ g (e.symm (Q t (e f))) = _
    rw [← e.inner_map_map g (e.symm (Q t (e f))), e.apply_symm_apply]
  refine ⟨P, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change e.symm.conjStarAlgEquiv (Q 0) = 1
      rw [hzero, map_one]
    · intro s t hs ht
      change e.symm.conjStarAlgEquiv (Q (s+t)) = _
      rw [hcomp s t hs ht]
      exact map_mul e.symm.conjStarAlgEquiv (Q s) (Q t)
    · intro g
      exact e.symm.continuous.comp (hcont (e g))
    · intro t ht
      change star (e.symm.conjStarAlgEquiv (Q t)) = e.symm.conjStarAlgEquiv (Q t)
      rw [← map_star, (hsa t ht).star_eq]
    · intro t ht g
      change ‖e.symm (Q t (e g))‖ ≤ _
      simpa only [e.symm.norm_map, e.norm_map] using hbound t ht (e g)
    · intro g
      simpa only [hinner, e.norm_map] using (hdom (e g)).trans (hdomain g)
    · intro g hg
      obtain ⟨u, hu, hs, hq⟩ := hvalue g hg
      simpa only [hinner, e.norm_map, hq] using hval u hu (e g) hs
  · intro t ht f g
    obtain ⟨hi, hp⟩ := hpair t ht (e f) (e g)
    exact ⟨hi, (hinner t f g).trans hp⟩

end SFLean.Full.W.RESID313
