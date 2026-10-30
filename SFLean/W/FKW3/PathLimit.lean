module

public import SFLean.Full.Contrib.FKP.InnerResolvent
public import SFLean.W.CC01.CFK.NiceZero

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology

namespace SFLean.Full.W.FKW3

open SFLean.Full.Contrib.FKP SFLean.Full.W.CC01.CFK

theorem inner_allowed_subset {N : ℕ} {U : Set R3} {a : ℝ}
    {V : ℕ → Set R3} {b : ℕ → ℝ} (hE : InteriorExhaustion N U a V b) (n : ℕ) :
    containerAllowed N (V n) (b n) ⊆ containerAllowed N U a :=
  subset_closure.trans (hE.1 n).2.2.2.2

theorem assembled_allowed_iff (N : ℕ) (U : Set R3) (a : ℝ) (X : Paths.Start N) :
    F2OP008.assembleConfiguration X ∈ containerAllowed N U a ↔
      X ∈ Paths.containerAllowed N Fix2.OP.unitLength a U := by
  simpa only [F2OP008.configurationStart_assemble] using
    (F2OP008.configurationStart_allowed N U a (F2OP008.assembleConfiguration X)).symm

theorem inner_survives_subset {N : ℕ} {U : Set R3} {a : ℝ}
    {V : ℕ → Set R3} {b : ℕ → ℝ} (hE : InteriorExhaustion N U a V b) (n : ℕ) :
    Paths.containerSurvives N Fix2.OP.unitLength (b n) (V n) ⊆
      Paths.containerSurvives N Fix2.OP.unitLength a U := by
  intro x hx s
  exact (assembled_allowed_iff N U a (x s)).mp
    (inner_allowed_subset hE n ((assembled_allowed_iff N (V n) (b n) (x s)).mpr (hx s)))

theorem inner_survives_eventually {N : ℕ} {U : Set R3} {a : ℝ}
    {V : ℕ → Set R3} {b : ℕ → ℝ} (hE : InteriorExhaustion N U a V b)
    (x : Paths.ContainerPath N) (hx : x ∈ Paths.containerSurvives N Fix2.OP.unitLength a U) :
    ∀ᶠ n in atTop, x ∈ Paths.containerSurvives N Fix2.OP.unitLength (b n) (V n) := by
  let p : Paths.Time → Ambient N := fun s => F2OP008.assembleConfiguration (x s)
  have hp : Continuous p := (F2OP008.continuous_assembleConfiguration N).comp x.continuous
  have hsub : range p ⊆ containerAllowed N U a := by
    rintro _ ⟨s, rfl⟩
    exact (assembled_allowed_iff N U a (x s)).mpr (hx s)
  filter_upwards [hE.2.2 (range p) (isCompact_range hp) hsub] with n hn s
  exact (assembled_allowed_iff N (V n) (b n) (x s)).mp (hn (mem_range_self s))

theorem observable_inner_eventually {N : ℕ} {U : Set R3} {a : ℝ}
    {V : ℕ → Set R3} {b : ℕ → ℝ} (hE : InteriorExhaustion N U a V b)
    (g : Ambient N → ℂ) (x : Paths.ContainerPath N) :
    ∀ᶠ n in atTop, observable N (V n) (b n) g x = observable N U a g x := by
  by_cases hx : x ∈ Paths.containerSurvives N Fix2.OP.unitLength a U
  · filter_upwards [inner_survives_eventually hE x hx] with n hn
    simp only [observable, indicator_of_mem hx, indicator_of_mem hn]
  · exact Eventually.of_forall fun n => by
      have hn : x ∉ Paths.containerSurvives N Fix2.OP.unitLength (b n) (V n) :=
        fun hn => hx (inner_survives_subset hE n hn)
      simp only [observable, indicator_of_notMem hx, indicator_of_notMem hn]

theorem motionAverage_inner_tendsto {N : ℕ} {U : Set R3} {a : ℝ}
    {V : ℕ → Set R3} {b : ℕ → ℝ} (hE : InteriorExhaustion N U a V b)
    (g : Ambient N → ℂ) (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C)
    (hgC : ∀ X, ‖g X‖ ≤ C) (t : ℝ) (X : Ambient N) :
    Tendsto (fun n => motionAverage N (V n) (b n) t g X) atTop
      (𝓝 (motionAverage N U a t g X)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · intro n
    exact ((observable_measurable N (V n) (b n) (hE.1 n).1 g hg).comp
      ((motion_continuous N t).measurable.comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun _ => observable_bound N (V n) (b n) g C hC hgC _
  · exact Eventually.of_forall fun w => tendsto_const_nhds.congr'
      ((observable_inner_eventually hE g (motion N t (Fix2.OP.configurationStart X) w)).mono
        fun _ hn => hn.symm)

theorem motionAverage_inner_zero_outside {N : ℕ} {U : Set R3} {a : ℝ}
    {V : ℕ → Set R3} {b : ℕ → ℝ} (hE : InteriorExhaustion N U a V b)
    (g : Ambient N → ℂ) (t : ℝ) (n : ℕ) (X : Ambient N)
    (hX : X ∉ containerAllowed N U a) : motionAverage N (V n) (b n) t g X = 0 :=
  motionAverage_zero_outside N (V n) (b n) t g X
    (fun hn => hX (inner_allowed_subset hE n hn))

end SFLean.Full.W.FKW3
