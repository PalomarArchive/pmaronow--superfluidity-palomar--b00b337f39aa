module

public import SFLean.Full.Defs.Paths.AreaNodes
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.PATH007

open SFLean.Full.Defs.Paths

theorem continuous_singleLeftSum (m : ℕ) (x₀ : R3) :
    Continuous (singleLeftSum m x₀) := by
  unfold singleLeftSum cross3
  simp only [cross_apply]
  fun_prop

theorem measurable_singleLeftSum (m : ℕ) (x₀ : R3) :
    Measurable (singleLeftSum m x₀) :=
  (continuous_singleLeftSum m x₀).measurable

theorem measurableSet_areaConvergence (x₀ : R3) :
    MeasurableSet {x : C(Time, R3) | ∃ v,
      Tendsto (fun m => singleLeftSum m x₀ x) atTop (𝓝 v)} :=
  measurableSet_exists_tendsto (fun m => measurable_singleLeftSum m x₀)

theorem AreaBorelStatement_holds : SFLean.Full.Defs.Paths.AreaBorelStatement := by
  classical
  intro x₀
  have hset := measurableSet_areaConvergence x₀
  refine ⟨?_, hset⟩
  apply measurable_of_tendsto_metrizable
    (f := fun m x => if ∃ v, Tendsto (fun n => singleLeftSum n x₀ x) atTop (𝓝 v)
      then singleLeftSum m x₀ x else 0)
  · intro m
    exact Measurable.ite hset (measurable_singleLeftSum m x₀) measurable_const
  · apply tendsto_pi_nhds.mpr
    intro x
    by_cases hx : ∃ v, Tendsto (fun m => singleLeftSum m x₀ x) atTop (𝓝 v)
    · simpa only [singleArea, ite_eq_left hx] using Classical.epsilon_spec hx
    · simp only [singleArea, ite_eq_right hx]
      exact tendsto_const_nhds

end SFLean.Full.W.PATH007
