module

public import SFLean.W.ACAL28.Gram
public import SFLean.W.ACAL28.Regions
public import SFLean.Full.Contrib.ACAL28.TensorDomain

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL28
open Thermal.Energy Thermal.Spatial THW079

theorem fillingMap_norm_of_support (g : Geometry) (r : ℝ) (A : Finset Site)
    (n k : ℕ) (u : Jet g n) (ψ : Jet g k)
    (hu : u ∈ formDomain g r n univ true) (hψ : ψ ∈ formDomain g r k univ true)
    (hsu : ∀ᵐ X ∂configLaw g n, u.1 X ≠ 0 → ∀ i, X i ∉ centralRegion g A (1/4))
    (hsψ : ∀ᵐ X ∂configLaw g k, ψ.1 X ≠ 0 → ∀ i, X i ∈ centralRegion g A (1/8)) :
    ‖fillingMap g n k ψ.1 u.1‖ = ‖u.1‖ * ‖ψ.1‖ := by
  have hs : ∀ᵐ X ∂configLaw g k, ψ.1 X ≠ 0 →
      ∀ i, X i ∈ closedCentral g A (1/8) := by
    filter_upwards [hsψ] with X hX hne i
    exact centralRegion_subset_closedCentral g A (1/8) (hX hne i)
  have hn := fillingSymJet_norm g r n k u ψ hu hψ
    (centralRegion g A (1/4))ᶜ (closedCentral g A (1/8))
    (filling_regions_disjoint g A) hsu hs
  rw [fillingSymJet_tensor_fst] at hn
  exact hn

theorem FillingMapStatement_of_tensorDomain
    (h : SFLean.Full.Contrib.ACAL28.SeparatedTensorDomainStatement) :
    SFLean.Full.Contrib.ACAL.FillingMapStatement := by
  intro p A k ψ hψ hnψ hsψ hr n
  refine ⟨fillingMap p.geometry n k ψ.1, fillingMap_formula p.geometry n k ψ.1, ?_⟩
  intro u hu hsu
  have htensor := h p.geometry (radius p) A n k u ψ hu hψ hsu hsψ hr
  let v := fillingSymJet p.geometry n k (tensorJet p.geometry n k u ψ)
  have hs : ∀ᵐ X ∂configLaw p.geometry k, ψ.1 X ≠ 0 →
      ∀ i, X i ∈ closedCentral p.geometry A (1/8) := by
    filter_upwards [hsψ] with X hX hne i
    exact centralRegion_subset_closedCentral p.geometry A (1/8) (hX hne i)
  have hn := fillingSymJet_norm p.geometry (radius p) n k u ψ hu hψ
    (centralRegion p.geometry A (1/4))ᶜ (closedCentral p.geometry A (1/8))
    (filling_regions_disjoint p.geometry A) hsu hs
  have hk := fillingSymJet_kinetic p.geometry (radius p) n k u ψ hu hψ htensor
    (centralRegion p.geometry A (1/4))ᶜ (closedCentral p.geometry A (1/8))
    (centralRegion_isOpen p.geometry A (1/4)).isClosed_compl
    (closedCentral_isClosed p.geometry A (1/8))
    (filling_regions_disjoint p.geometry A) hsu hs
  refine ⟨v, fillingSymJet_domain p.geometry (radius p) n k htensor,
    fillingSymJet_tensor_fst p.geometry n k u ψ, ?_, ?_⟩
  · simpa only [hnψ, mul_one] using hn
  · simpa only [hnψ, one_pow, mul_one] using hk

end SFLean.Full.W.ACAL28
