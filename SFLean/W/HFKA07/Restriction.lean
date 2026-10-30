module

public import SFLean.Full.Contrib.BHYP.FeynmanKac

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace SFLean.Full.W.HFKA07
open Operators

section Hilbert
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι] {D E : Set (FormJet H ι)}

def carrierIncl (h : physicalSpace E ≤ physicalSpace D) (g : physicalSpace E) :
    physicalSpace D := ⟨(g : H), h g.property⟩

theorem carrierIncl_coe (h : physicalSpace E ≤ physicalSpace D) (g : physicalSpace E) :
    (carrierIncl h g : H) = (g : H) := rfl

theorem carrierIncl_norm (h : physicalSpace E ≤ physicalSpace D) (g : physicalSpace E) :
    ‖carrierIncl h g‖ = ‖g‖ := rfl

theorem smallTimeBound_congr {A B : ℝ → ℝ} (h : ∀ t, 0 < t → A t = B t) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 < t → t ≤ 1 → A t ≤ C*t) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 < t → t ≤ 1 → B t ≤ C*t := by
  constructor
  · rintro ⟨C, hC, hCt⟩
    exact ⟨C, hC, fun t ht ht1 => (h t ht) ▸ hCt t ht ht1⟩
  · rintro ⟨C, hC, hCt⟩
    exact ⟨C, hC, fun t ht ht1 => (h t ht).symm ▸ hCt t ht ht1⟩

theorem criterion_inherit (h : physicalSpace E ≤ physicalSpace D)
    (P : ℝ → physicalSpace D →L[ℂ] physicalSpace D)
    (Q : ℝ → physicalSpace E →L[ℂ] physicalSpace E)
    (hpair : ∀ t, 0 < t → ∀ g, inner ℂ (carrierIncl h g) (P t (carrierIncl h g)) =
      inner ℂ g (Q t g))
    (hE : ∀ g,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 < t → t ≤ 1 →
        ‖g‖^2 - Real.exp (-(0:ℝ)*t) * (inner ℂ g (P t g)).re ≤ C*t) ↔
      ∃ u ∈ D, scalar u = (g : H))
    (hlift : ∀ g : physicalSpace E,
      (∃ u ∈ D, scalar u = (g : H)) ↔ ∃ u ∈ E, scalar u = (g : H))
    (g : physicalSpace E) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 < t → t ≤ 1 →
      ‖g‖^2 - Real.exp (-(0:ℝ)*t) * (inner ℂ g (Q t g)).re ≤ C*t) ↔
      ∃ u ∈ E, scalar u = (g : H) := by
  have hv (t : ℝ) (ht : 0 < t) :
      ‖carrierIncl h g‖^2 - Real.exp (-(0:ℝ)*t) *
        (inner ℂ (carrierIncl h g) (P t (carrierIncl h g))).re =
      ‖g‖^2 - Real.exp (-(0:ℝ)*t) * (inner ℂ g (Q t g)).re :=
    congrArg₂ (fun r z : ℝ => r^2 - Real.exp (-(0:ℝ)*t) * z)
      (carrierIncl_norm h g) (congrArg Complex.re (hpair t ht g))
  exact (smallTimeBound_congr hv).symm.trans ((hE (carrierIncl h g)).trans (hlift g))

theorem derivative_inherit (hDE : E ⊆ D) (h : physicalSpace E ≤ physicalSpace D)
    (P : ℝ → physicalSpace D →L[ℂ] physicalSpace D)
    (Q : ℝ → physicalSpace E →L[ℂ] physicalSpace E)
    (qD qE : FormJet H ι → ℝ)
    (hpair : ∀ t, 0 < t → ∀ g, inner ℂ (carrierIncl h g) (P t (carrierIncl h g)) =
      inner ℂ g (Q t g))
    (hq : ∀ u ∈ E, qD u = qE u)
    (hD : ∀ u ∈ D, ∀ g : physicalSpace D, scalar u = (g : H) →
      Tendsto (fun t : ℝ => t⁻¹ * (‖g‖^2 - (inner ℂ g (P t g)).re))
        (𝓝[>] 0) (𝓝 (qD u)))
    (u : FormJet H ι) (hu : u ∈ E) (g : physicalSpace E) (hs : scalar u = (g : H)) :
    Tendsto (fun t : ℝ => t⁻¹ * (‖g‖^2 - (inner ℂ g (Q t g)).re))
      (𝓝[>] 0) (𝓝 (qE u)) := by
  rw [← hq u hu]
  apply (hD u (hDE hu) (carrierIncl h g) hs).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact congrArg₂ (fun r z : ℝ => t⁻¹ * (r^2 - z))
    (carrierIncl_norm h g) (congrArg Complex.re (hpair t ht g))

end Hilbert
section KernelData
variable {X ι : Type} [MeasurableSpace X] [Fintype ι]
open Contrib.BHYP

theorem kernelEnergy_coreData (μ : Measure X) (D : Set (FormJet (Lp ℂ 2 μ) ι))
    (q : FormJet (Lp ℂ 2 μ) ι → ℝ) (K : Defs.Paths.Duration → X → X → ℂ)
    (h : KernelEnergyStatement μ D q K 0) :
    ∃ P : ℝ → physicalSpace D →L[ℂ] physicalSpace D,
      (∀ t (ht : 0 < t) (f g : physicalSpace D),
        Integrable (kernelPair μ (K ⟨t, ht⟩) f g) (μ.prod μ) ∧
        inner ℂ g (P t f) = ∫ z, kernelPair μ (K ⟨t, ht⟩) f g z ∂(μ.prod μ)) ∧
      (∀ g : physicalSpace D,
        (∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 < t → t ≤ 1 →
          ‖g‖^2 - Real.exp (-(0:ℝ)*t) * (inner ℂ g (P t g)).re ≤ C*t) ↔
        ∃ u ∈ D, scalar u = (g : Lp ℂ 2 μ)) ∧
      (∀ u ∈ D, ∀ g : physicalSpace D, scalar u = (g : Lp ℂ 2 μ) →
        Tendsto (fun t : ℝ => t⁻¹ * (‖g‖^2 - (inner ℂ g (P t g)).re))
          (𝓝[>] 0) (𝓝 (q u))) := by
  obtain ⟨P, hK, _, _, _, _, _, hE, hD⟩ := h
  exact ⟨P, hK, hE, hD⟩

end KernelData
end SFLean.Full.W.HFKA07
