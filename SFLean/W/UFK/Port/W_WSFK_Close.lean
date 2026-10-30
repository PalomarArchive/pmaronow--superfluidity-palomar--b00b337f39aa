module

public import SFLean.W.WSFK.Close
public import SFLean.W.UFK.Base
public import SFLean.W.UFK.Port.W_WSFK_Coordinates
public import SFLean.W.UFK.Port.W_WSFK_Kernel

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.WSFK


set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.SUPT

theorem P_W_WSFK_scalarFK_of_HFK_and_residuals (h : SFLean.Full.Contrib.UFK.BasisStatement)
    (htransport : _root_.SFLean.Full.Contrib.WSFK.PeriodicFormTransportStatement)
    (hunique : _root_.SFLean.Full.Contrib.WSFK.SpectralEnergyUniquenessStatement)
    (hbound : _root_.SFLean.Full.Contrib.WSFK.PeriodicKernelBoundStatement) : _root_.SFLean.Full.Contrib.SUPT.ScalarFKStatement := by
  intro N C L B D hgeometry hB hD σ V hV hVM K hK hfield u
  obtain ⟨M, hM⟩ := hVM
  have hfk := SFLean.Full.W.UFK.P_W_WSFK_periodic_instance h B hgeometry σ V hV M hM
  obtain ⟨P, hP, hpair⟩ :=
    htransport N C L B D hgeometry hB hD σ V hV M hM K hK hfield hfk.2
  have hPu : P u.val = _root_.SFLean.Full.Thermal.Sandwich.heat K u.val := hunique _ _ K hK P
    (|_root_.SFLean.Full.Thermal.Sandwich.sectorGap B σ| + _root_.Max.max 0 M) (_root_.add_nonneg (_root_.abs_nonneg _) (_root_.le_max_left _ _)) hP
    u.val u.property
  obtain ⟨hm, A, _, hA⟩ := hbound (_root_.SFLean.Full.Defs.Paths.Direction N) L (_root_.SFLean.Full.W.WSFK.flatRates σ) (_root_.SFLean.Full.W.WSFK.flatRates_pos σ)
    (_root_.SFLean.Full.W.WSFK.flatAllowed B σ) ((_root_.SFLean.Full.W.WSFK.colorAllowed_open B hgeometry σ).preimage
      (_root_.SFLean.Full.W.WSFK.flatten N L).symm.continuous)
    (_root_.SFLean.Full.W.WSFK.flatPotential B σ V) (_root_.SFLean.Full.W.WSFK.flatPotential_measurable B σ V hV)
    ⟨|_root_.SFLean.Full.Thermal.Sandwich.sectorGap B σ| + _root_.Max.max 0 M, _root_.SFLean.Full.W.WSFK.flatPotential_bound B σ V M hM⟩ u
  have heq := SFLean.Full.W.UFK.P_W_WSFK_periodicKernel_eq_colorPathKernel h B hgeometry σ V hV M hM u
  have hmeas : _root_.Measurable (fun xy : _root_.SFLean.Full.Defs.Paths.Configuration N L × _root_.SFLean.Full.Defs.Paths.Configuration N L =>
      ((_root_.SFLean.Full.Contrib.SUPT.colorPathKernel L B σ V u xy.1 xy.2).toReal : ℂ)) := by
    have hm' := hm.comp ((_root_.SFLean.Full.W.WSFK.measurable_flatten N L).prodMap (_root_.SFLean.Full.W.WSFK.measurable_flatten N L))
    change _root_.Measurable (fun xy : _root_.SFLean.Full.Defs.Paths.Configuration N L × _root_.SFLean.Full.Defs.Paths.Configuration N L =>
      _root_.SFLean.Full.Contrib.BHYP.periodicKernel (_root_.SFLean.Full.Defs.Paths.Direction N) L (_root_.SFLean.Full.W.WSFK.flatRates σ) (_root_.SFLean.Full.W.WSFK.flatAllowed B σ)
        (_root_.SFLean.Full.W.WSFK.flatPotential B σ V) u (_root_.SFLean.Full.W.WSFK.flatten N L xy.1) (_root_.SFLean.Full.W.WSFK.flatten N L xy.2)) at hm'
    simp_rw [heq] at hm'
    exact hm'
  let := _root_.SFLean.Full.W.WSFK.sector_law_finite B hgeometry
  refine ⟨_root_.Filter.Eventually.of_forall (fun xy =>
    SFLean.Full.W.UFK.P_W_WSFK_colorPathKernel_ne_top h B hgeometry σ V hV M hM u xy.1 xy.2), ?_⟩
  apply _root_.SFLean.Full.W.WSFK.represents_of_bounded_pairings (B.law.restrict (_root_.SFLean.Full.Thermal.Sandwich.colorAllowed B σ)) (_root_.SFLean.Full.Thermal.Sandwich.heat K u.val)
    (fun X Y => (_root_.SFLean.Full.Contrib.SUPT.colorPathKernel L B σ V u X Y).toReal) hmeas A
  · intro X Y
    rw [← heq]
    exact hA _ _
  · intro f g
    have hp := hpair u.val u.property f g
    dsimp only at hp
    simp only [_root_.SFLean.Full.Contrib.BHYP.kernelPair] at hp
    simp_rw [heq] at hp
    rw [hPu] at hp
    exact hp

end SFLean.Full.W.UFK
