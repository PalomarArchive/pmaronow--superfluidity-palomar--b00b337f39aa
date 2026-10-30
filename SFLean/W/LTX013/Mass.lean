module

public import SFLean.W.LTX013.Support
public import SFLean.W.SLW031.Torus
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX013
open SFLean.Full.Defs.Paths SFLean.Full.Torus

attribute [local irreducible] torusBridge euclideanBridge symmetrizedKernel killedKernel
  side r rawSlab ordinarySlab

theorem measurable_symmetrized (N : ℕ) (L : Length) (a : ℝ) (β : Duration) :
    Measurable (fun yz : Configuration N L × Configuration N L =>
      symmetrizedKernel N L a β yz.1 yz.2) :=
  SFLean.Full.W.PATH024.measurable_symmetrizedKernel
    SFLean.Full.W.PATH024.measurable_euclideanBridge
    SFLean.Full.W.PATH013.DomainMeasurableStatement_holds N L a β

theorem measurable_cycle (N : ℕ) (L : Length) (a : ℝ) (β γ : Duration) :
    Measurable (fun yz : Configuration N L × Configuration N L =>
      symmetrizedKernel N L a β yz.1 yz.2 * symmetrizedKernel N L a γ yz.2 yz.1) := by
  apply Measurable.mul (measurable_symmetrized N L a β)
  exact (measurable_symmetrized N L a γ).comp measurable_swap

theorem killedKernel_zero_start (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (X Y : Configuration N L) (hX : X ∉ allowed N L a) :
    killedKernel N L a β X Y = 0 := by
  unfold killedKernel
  apply SFLean.Full.W.PATH024.torusBridge_zero_outside
    OAIBridge.euclidean_endpoint SFLean.Full.W.PATH013.DomainMeasurableStatement_holds
  simpa only [SFLean.Full.W.PATH024.project_representative] using hX

theorem symmetrized_zero_start (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (X Y : Configuration N L) (hX : X ∉ allowed N L a) :
    symmetrizedKernel N L a β X Y = 0 := by
  simp only [symmetrizedKernel, killedKernel_zero_start N L a β X _ hX,
    Finset.sum_const_zero, mul_zero]

theorem cycle_integral (N : ℕ) (L : Length) (a : ℝ) (β γ : Duration) :
    (∫⁻ yz : Configuration N L × Configuration N L,
      symmetrizedKernel N L a β yz.1 yz.2 * symmetrizedKernel N L a γ yz.2 yz.1
        ∂(torusLebesgue N L).prod (torusLebesgue N L)) =
      partition N L a (addDuration β γ) := by
  letI : SFinite (torusLebesgue N L) := SFLean.Full.W.SLW028.sFinite_torusLebesgue N L
  have hm := measurable_cycle N L a β γ
  rw [lintegral_prod _ hm.aemeasurable]
  have hout : Function.support (fun X : Configuration N L => ∫⁻ Y,
      symmetrizedKernel N L a β X Y * symmetrizedKernel N L a γ Y X
        ∂torusLebesgue N L) ⊆ allowed N L a := by
    intro X hX
    by_contra hx
    apply hX
    simp only [symmetrized_zero_start N L a β X _ hx, zero_mul, lintegral_zero]
  rw [← setLIntegral_eq_of_support_subset hout,
    SFLean.Full.W.PATH024.PartitionDiagonalStatement_holds
      SFLean.Full.W.PATH024.measurable_euclideanBridge
      SFLean.Full.W.PATH010.BridgeRepresentativeStatement_holds
      SFLean.Full.W.PATH013.DomainMeasurableStatement_holds]
  apply setLIntegral_congr_fun (SFLean.Full.W.SLW028.isOpen_allowed N L a).measurableSet
  intro X hX
  dsimp only
  have hin : Function.support (fun Y : Configuration N L =>
      symmetrizedKernel N L a β X Y * symmetrizedKernel N L a γ Y X) ⊆ allowed N L a := by
    intro Y hY
    by_contra hy
    apply hY
    simp only [symmetrized_zero_start N L a γ Y _ hy, mul_zero]
  rw [← setLIntegral_eq_of_support_subset hin]
  exact SFLean.Full.W.PATH024.SymmetrizedKernelSplitStatement_holds
    SFLean.Full.W.PATH024.measurable_euclideanBridge
    SFLean.Full.W.PATH010.BridgeRepresentativeStatement_holds
    SFLean.Full.W.PATH013.DomainMeasurableStatement_holds
    SFLean.Full.W.SLW031.euclideanBridgeSplit
    SFLean.Full.W.PATH012.TorusKilledSplitStatement_holds
    SFLean.Full.W.PATH011.TorusKilledSymmetryStatement_holds N L a β γ X X hX hX

theorem slabBranch_univ (p : SlabParams) (π : Equiv.Perm (Row p)) (yz : Cuts p) :
    slabBranch p π yz univ =
      symmetrizedKernel p.N (side p) (r p) (restDuration p) yz.2 yz.1 *
        killedKernel p.N (side p) (r p) (slabDuration p) yz.1 (fun i => yz.2 (π i)) := by
  rw [slabBranch, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (f := fun ω : ConfigurationPath p.N (side p) =>
      (yz, (⟨π,π.bijective⟩ : PermCode p.N),ω))
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  unfold killedKernel
  rfl

theorem branch_sum_univ (p : SlabParams) (yz : Cuts p) :
    (∑ π : Equiv.Perm (Row p), slabBranch p π yz univ) =
      (p.N.factorial : ℝ≥0∞) *
        (symmetrizedKernel p.N (side p) (r p) (slabDuration p) yz.1 yz.2 *
          symmetrizedKernel p.N (side p) (r p) (restDuration p) yz.2 yz.1) := by
  simp_rw [slabBranch_univ]
  rw [← Finset.mul_sum]
  conv_rhs => rw [symmetrizedKernel]
  rw [← mul_assoc, ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast Nat.factorial_ne_zero p.N) (by simp), one_mul]
  exact mul_comm _ _

theorem rawSlab_univ (p : SlabParams) :
    rawSlab p univ = (p.N.factorial : ℝ≥0∞) *
      partition p.N (side p) (r p) (addDuration (slabDuration p) (restDuration p)) := by
  unfold rawSlab
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  change (∑ π : Equiv.Perm (Row p),
    (((torusLebesgue p.N (side p)).prod (torusLebesgue p.N (side p))).bind
      (slabBranch p π)) univ) = _
  simp_rw [Measure.bind_apply MeasurableSet.univ (measurable_slabBranch p _).aemeasurable]
  have hb (π : Equiv.Perm (Row p)) :
      Measurable (fun yz : Cuts p => slabBranch p π yz univ) := by
    simpa only [Function.comp_def] using
      (Measure.measurable_coe MeasurableSet.univ).comp (measurable_slabBranch p π)
  rw [← lintegral_finsetSum Finset.univ (fun π _ => hb π)]
  simp_rw [branch_sum_univ]
  rw [lintegral_const_mul _ (measurable_cycle p.N (side p) (r p) (slabDuration p) (restDuration p)),
      cycle_integral]

theorem slab_add_rest (p : SlabParams) (hs : standing p) :
    addDuration (slabDuration p) (restDuration p) = p.β := by
  apply Subtype.ext
  have hh : 0 < p.β.val - 2*p.t.val := by linarith [hs.2.2.2.2.2.2.1]
  simp only [addDuration, slabDuration, restDuration, dif_pos hh]
  ring

end SFLean.Full.W.LTX013
