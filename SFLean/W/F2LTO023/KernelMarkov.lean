module

public import SFLean.Full.Fix2.LTOR.ScaledAssembly
public import SFLean.Proofs.Variance.Final

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO023

open SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem KernelMarkovBridgeStatementV2_holds :
    SFLean.Full.Fix2.LTOR.KernelMarkovBridgeStatementV2 := by
  intro c hc p hp A hA hmatching hgood hconstruct h5
  have hforward := hA.1
  have hbackward := hA.2.1
  have : IsProbabilityMeasure (model A).skelLaw := h5.2.2.2.1
  have hSm : (model A).m = p.m := by
    rcases hA with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _⟩
    exact hm
  have hm : 1 ≤ (model A).m := by
    rw [hSm]
    exact hp.1.2.2.2.2.2.2.2.2.1
  have hq : ∀ a ∈ Finset.Icc 1 (model A).m,
      SFLean.Variance.IsSubProbKernel ((model A).qGroup a) := by
    intro a ha
    have hmass := (hconstruct.1 a ha).1
    have : ProbabilityTheory.IsFiniteKernel ((model A).accepted a) :=
      ⟨⟨1, ENNReal.one_lt_top, hmass⟩⟩
    exact (SFLean.Variance.completion_mixture_final (model A).skelLaw
      ((model A).accepted a) hmass).1
  have hsub : SFLean.Variance.IsSubProbKernel (model A).averageAccepted := by
    intro x
    rw [hconstruct.2.1]
    calc
      _ ≤ ((model A).m : ℝ≥0∞)⁻¹ *
          ∑ _a ∈ Finset.Icc 1 (model A).m, (1 : ℝ≥0∞) :=
        _root_.mul_le_mul_right (Finset.sum_le_sum fun a ha => hq a ha x) _
      _ = 1 := by
        have hm0 : ((model A).m : ℝ≥0∞) ≠ 0 := by
          exact_mod_cast (by omega : (model A).m ≠ 0)
        simp [Nat.card_Icc, ENNReal.inv_mul_cancel hm0 (ENNReal.natCast_ne_top _)]
  have hmodel : ProbabilityTheory.IsMarkovKernel (model A).Q :=
    SFLean.Variance.def_var_completion_final _ hsub
  rw [liftedQ, dite_eq_left hforward]
  refine ⟨fun z => ⟨?_⟩⟩
  erw [ProbabilityTheory.Kernel.map_apply' _ hbackward z MeasurableSet.univ]
  rw [Set.preimage_univ]
  exact (hmodel.isProbabilityMeasure _).measure_univ

end SFLean.Full.W.F2LTO023
