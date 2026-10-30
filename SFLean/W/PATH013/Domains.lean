module

public import SFLean.Full.Defs.Paths.BridgeNodes
public import Mathlib.Topology.Algebra.ConstMulAction

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.PATH013
open SFLean.Full.Defs.Paths

theorem continuous_torusDistance (N : ℕ) (L : Length) (i j : Fin N) :
    Continuous (fun X : Configuration N L => torusDistance L (X i) (X j)) := by
  unfold torusDistance
  fun_prop

theorem isOpen_allowed (N : ℕ) (L : Length) (a : ℝ) : IsOpen (allowed N L a) := by
  change IsOpen {X : Configuration N L | ∀ i j, i ≠ j → a < torusDistance L (X i) (X j)}
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (continuous_torusDistance N L i j)

theorem isOpen_containerAllowed (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) : IsOpen (containerAllowed N L a Ω) := by
  have hU : IsOpen (dilatedContainer Ω L) :=
    isOpenMap_smul₀ L.property.ne' Ω hΩ
  change IsOpen ({X : Start N | ∀ i, X i ∈ dilatedContainer Ω L} ∩
    {X : Start N | ∀ i j, i ≠ j → a < ‖X i - X j‖})
  apply IsOpen.inter
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => hU.preimage (continuous_apply i)
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by fun_prop)

theorem DomainMeasurableStatement_holds : SFLean.Full.Defs.Paths.DomainMeasurableStatement := by
  constructor
  · intro N L a
    have h := isOpen_allowed N L a
    refine ⟨h, ?_⟩
    simpa only [survives, mapsTo_univ_iff, mem_ofPred_eq] using
      (ContinuousMap.isOpen_setOfPred_mapsTo (X := Time) isCompact_univ h)
  · intro N L a Ω hΩ
    have h := isOpen_containerAllowed N L a Ω hΩ
    refine ⟨h, ?_⟩
    simpa only [containerSurvives, mapsTo_univ_iff, mem_ofPred_eq] using
      (ContinuousMap.isOpen_setOfPred_mapsTo (X := Time) isCompact_univ h)

end SFLean.Full.W.PATH013
