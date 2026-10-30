module

public import SFLean.Full.Contrib.ARM.Dict
public import SFLean.W.F2SAN006.Kernels
public import SFLean.W.FOX011.KernelBounds

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.ARM05

open SFLean.Full.Contrib.ARM
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Energy

theorem measurable_toStart (j : ℕ) : Measurable (@toStart j) := by
  apply Measurable.of_eval
  intro i
  exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_apply i)

theorem labelled_torus_uniform_bound (L : Length) (r : ℝ) (j : ℕ) (u : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ X Y : Start j,
      SFLean.Full.Thermal.Slab.labelledKernel (.torus L) j r u X Y ≤
        ENNReal.ofReal B := by
  obtain ⟨B, hB, hb⟩ := FOX011.torusBridge_uniform_bound j L
    (SFLean.Full.Thermal.Slab.duration u)
  refine ⟨B, hB, fun X Y => ?_⟩
  rw [F2SAN006.labelled_torus]
  exact (measure_mono (subset_univ _)).trans (hb X Y)

set_option backward.isDefEq.respectTransparency false in
theorem NativeKernelBoundsStatement_holds :
    SFLean.Full.Contrib.ARM.NativeKernelBoundsStatement := by
  intro L r j u _hr _hu
  obtain ⟨B, hB, hb⟩ := labelled_torus_uniform_bound L r j u
  refine ⟨fun X Y => ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hb (toStart X) (toStart Y)), ?_, B, hB.le, ?_⟩
  · change Measurable (fun p : Config j × Config j =>
      (SFLean.Full.Thermal.Slab.labelledKernel (.torus L) j r u
        (toStart p.1) (toStart p.2)).toReal)
    have hm := F2SAN006.measurable_labelledKernel (.torus L) j r u isOpen_univ
    have hp : Measurable (fun p : Config j × Config j =>
        (toStart p.1, toStart p.2)) :=
      ((measurable_toStart j).comp measurable_fst).prodMk
        ((measurable_toStart j).comp measurable_snd)
    exact (hm.comp hp).ennreal_toReal
  · intro X Y
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hb (toStart X) (toStart Y))).trans_eq (ENNReal.toReal_ofReal hB.le)

end SFLean.Full.W.ARM05
