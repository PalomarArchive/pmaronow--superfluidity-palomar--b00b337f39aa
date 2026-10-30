module

public import SFLean.Full.Fix2.OP.Paths
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
open SFLean.Full.Operators SFLean.Full.Fix2.OP SFLean.Full.Defs

namespace SFLean.Full.W.F2OP008

def assembleConfiguration {N : ℕ} (X : Paths.Start N) : Ambient N :=
  WithLp.toLp 2 (fun p => X p.1 p.2)

theorem continuous_configurationStart (N : ℕ) :
    Continuous (configurationStart : Ambient N → Paths.Start N) := by
  unfold configurationStart position
  fun_prop

theorem continuous_assembleConfiguration (N : ℕ) :
    Continuous (assembleConfiguration : Paths.Start N → Ambient N) := by
  unfold assembleConfiguration
  fun_prop

theorem assemble_configurationStart {N : ℕ} (X : Ambient N) :
    assembleConfiguration (configurationStart X) = X := by
  ext p
  rfl

theorem configurationStart_assemble {N : ℕ} (X : Paths.Start N) :
    configurationStart (assembleConfiguration X) = X := by
  ext i c
  rfl

def configurationHomeomorph (N : ℕ) : Ambient N ≃ₜ Paths.Start N where
  toFun := configurationStart
  invFun := assembleConfiguration
  left_inv := assemble_configurationStart
  right_inv := configurationStart_assemble
  continuous_toFun := continuous_configurationStart N
  continuous_invFun := continuous_assembleConfiguration N

theorem configurationStart_allowed (N : ℕ) (U : Set R3) (a : ℝ) (X : Ambient N) :
    configurationStart X ∈ Paths.containerAllowed N unitLength a U ↔
      X ∈ containerAllowed N U a := by
  simp only [Paths.containerAllowed, Paths.dilatedContainer, unitLength, one_smul,
    image_id', containerAllowed, configurationStart, mem_ofPred_eq, dist_eq_norm]

theorem containerAllowed_isOpen (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U) :
    IsOpen (containerAllowed N U a) := by
  change IsOpen ({X : Ambient N | ∀ i, position X i ∈ U} ∩
    {X : Ambient N | ∀ i j, i ≠ j → a < dist (position X i) (position X j)})
  apply IsOpen.inter
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => hU.preimage (by unfold position; fun_prop)
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by unfold position; fun_prop)

theorem containerAllowed_isBounded (N : ℕ) (U : Set R3) (a : ℝ)
    (hU : Bornology.IsBounded U) : Bornology.IsBounded (containerAllowed N U a) := by
  have hcompact : IsCompact (univ.pi (fun _ : Fin N => closure U)) :=
    isCompact_univ_pi (fun _ => hU.isCompact_closure)
  apply (hcompact.image (continuous_assembleConfiguration N)).isBounded.subset
  intro X hX
  refine ⟨configurationStart X, ?_, assemble_configurationStart X⟩
  intro i hi
  exact subset_closure (hX.1 i)

theorem containerAllowed_measure_lt_top (N : ℕ) (U : Set R3) (a : ℝ)
    (hU : Bornology.IsBounded U) : ambientLaw N (containerAllowed N U a) < ⊤ := by
  let : IsFiniteMeasureOnCompacts (ambientLaw N) := by unfold ambientLaw; infer_instance
  exact (containerAllowed_isBounded N U a hU).measure_lt_top

end SFLean.Full.W.F2OP008
