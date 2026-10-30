module

public import SFLean.W.CC01.Like.Coded
public import SFLean.W.SGW020.ParametricMarginal
public import SFLean.W.SGW001.FiniteProduct
public import SFLean.W.SGW005.Normalize

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.CC01.Like
open SFLean.Surgery SFLean.SkeletonB

variable (S : SurgeryModel)

theorem measurable_tablePhi (hc : S.MeasurableFamilyLaws) (ij : Finset ℕ × Finset ℕ)
    (U : Finset ij.1) :
    Measurable (fun z : Stratum S ij × (ij.1 → S.Path) =>
      (tableFiber S ij z.1.1).Φ U z.2) := by
  have hs : {z : Stratum S ij × (ij.1 → S.Path) |
      z.2 ∈ (tableFiber S ij z.1.1).passSet U} =
      ⋂ i ∈ U, ⋂ k, ⋂ (_ : k ≠ i),
        {z | (z.2 i, z.2 k) ∈ S.codedCheck z.1.1 i k} := by
    ext z
    simp [Fiber.passSet, tableFiber]
  change Measurable ({z : Stratum S ij × (ij.1 → S.Path) |
    z.2 ∈ (tableFiber S ij z.1.1).passSet U}.indicator (fun _ => (1 : ℝ≥0∞)))
  apply measurable_const.indicator
  rw [hs]
  refine MeasurableSet.biInter (Set.to_countable _) fun i _ => ?_
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
  exact (show Measurable (fun z : Stratum S ij × (ij.1 → S.Path) =>
    (z.1.1, (z.2 i, z.2 k))) from
      (measurable_subtype_coe.comp measurable_fst).prodMk
        (((measurable_pi_apply i).comp measurable_snd).prodMk
          ((measurable_pi_apply k).comp measurable_snd))) (hc.2.2.2.2.2.2.1 i k)

theorem measurable_tableZS (hS : S.MatchingLaws) (ij : Finset ℕ × Finset ℕ)
    (τ : ij.1 ≃ ij.2) (U : Finset ij.1) :
    Measurable (fun z : Stratum S ij × (ij.1 → S.Path) =>
      (tableFiber S ij z.1.1).ZS τ U z.2) := by
  let K : ij.1 → Kernel (Stratum S ij) S.Path := fun i =>
    ⟨fun E => S.codedKernel ((E.1, i), τ i), S.codedKernel.measurable.comp
      ((measurable_subtype_coe.prodMk measurable_const).prodMk measurable_const)⟩
  have hK : ∀ i E, K i E Set.univ ≠ ⊤ := by
    intro i E
    let : IsFiniteMeasure ((tableFiber S ij E.1).K i (τ i)) := table_finite S hS ij E i (τ i)
    change (tableFiber S ij E.1).K i (τ i) Set.univ ≠ ⊤
    exact measure_ne_top _ _
  exact SFLean.Full.W.SGW020.ParametricMarginalStatement_holds
    SFLean.Full.W.SGW001.FiniteProductStatement_holds
    SFLean.Full.W.SGW005.BoundedNormalizeStatement_holds
    K hK U _ (measurable_tablePhi S hS.1 ij U)

end SFLean.Full.W.CC01.Like
