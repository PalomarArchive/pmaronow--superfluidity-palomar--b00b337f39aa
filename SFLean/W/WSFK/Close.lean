module

public import SFLean.Full.Contrib.WSFK.Residuals
public import SFLean.W.WSFK.Kernel
public import SFLean.W.WSFK.Law
public import SFLean.W.WSFK.Rows

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.WSFK
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.SUPT

theorem scalarFK_of_HFK_and_residuals (h : Contrib.BHYP.FeynmanKacStatement)
    (htransport : Contrib.WSFK.PeriodicFormTransportStatement)
    (hunique : Contrib.WSFK.SpectralEnergyUniquenessStatement)
    (hbound : Contrib.WSFK.PeriodicKernelBoundStatement) : ScalarFKStatement := by
  intro N C L B D hgeometry hB hD σ V hV hVM K hK hfield u
  obtain ⟨M, hM⟩ := hVM
  have hfk := periodic_instance h B hgeometry σ V hV M hM
  obtain ⟨P, hP, hpair⟩ :=
    htransport N C L B D hgeometry hB hD σ V hV M hM K hK hfield hfk.2
  have hPu : P u.val = heat K u.val := hunique _ _ K hK P
    (|sectorGap B σ| + max 0 M) (add_nonneg (abs_nonneg _) (le_max_left _ _)) hP
    u.val u.property
  obtain ⟨hm, A, _, hA⟩ := hbound (Direction N) L (flatRates σ) (flatRates_pos σ)
    (flatAllowed B σ) ((colorAllowed_open B hgeometry σ).preimage
      (flatten N L).symm.continuous)
    (flatPotential B σ V) (flatPotential_measurable B σ V hV)
    ⟨|sectorGap B σ| + max 0 M, flatPotential_bound B σ V M hM⟩ u
  have heq := periodicKernel_eq_colorPathKernel h B hgeometry σ V hV M hM u
  have hmeas : Measurable (fun xy : Defs.Paths.Configuration N L × Defs.Paths.Configuration N L =>
      ((colorPathKernel L B σ V u xy.1 xy.2).toReal : ℂ)) := by
    have hm' := hm.comp ((measurable_flatten N L).prodMap (measurable_flatten N L))
    change Measurable (fun xy : Defs.Paths.Configuration N L × Defs.Paths.Configuration N L =>
      Contrib.BHYP.periodicKernel (Direction N) L (flatRates σ) (flatAllowed B σ)
        (flatPotential B σ V) u (flatten N L xy.1) (flatten N L xy.2)) at hm'
    simp_rw [heq] at hm'
    exact hm'
  let := sector_law_finite B hgeometry
  refine ⟨Filter.Eventually.of_forall (fun xy =>
    colorPathKernel_ne_top h B hgeometry σ V hV M hM u xy.1 xy.2), ?_⟩
  apply represents_of_bounded_pairings (B.law.restrict (colorAllowed B σ)) (heat K u.val)
    (fun X Y => (colorPathKernel L B σ V u X Y).toReal) hmeas A
  · intro X Y
    rw [← heq]
    exact hA _ _
  · intro f g
    have hp := hpair u.val u.property f g
    dsimp only at hp
    simp only [Contrib.BHYP.kernelPair] at hp
    simp_rw [heq] at hp
    rw [hPu] at hp
    exact hp

end SFLean.Full.W.WSFK
