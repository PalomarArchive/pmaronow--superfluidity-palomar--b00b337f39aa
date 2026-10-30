module

public import SFLean.Full.Winding.KernelNodes

@[expose] public section

/-! Joint measurability of the symmetrized killed kernel from the endpoint bridge premise. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.PATH025

open SFLean.Full.Defs.Paths

/-- The canonical circle representative is continuous away from the cut point. -/
theorem measurable_circle_representative (L : Length) :
    Measurable (fun x : AddCircle L.val =>
      (QuotientAddGroup.equivIcoMod L.property 0 x).val) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  change Measurable (fun x : AddCircle L.val => (AddCircle.equivIco L.val 0 x).val)
  apply measurable_of_continuousOn_compl_singleton (0 : AddCircle L.val)
  intro x hx
  exact (continuousAt_subtype_val.comp
    (AddCircle.continuousAt_equivIco L.val 0 (by simpa using hx))).continuousWithinAt

/-- Canonical representatives of configurations depend measurably on the configuration. -/
theorem measurable_representative (N : ℕ) (L : Length) :
    Measurable (representative N L) := by
  apply Measurable.of_eval
  intro i
  apply (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
  apply Measurable.of_eval
  intro c
  exact (measurable_circle_representative L).comp
    ((measurable_pi_apply c).comp (measurable_pi_apply i))

/-- Projection from Euclidean configuration paths to torus paths is continuous. -/
theorem continuous_projectedPath (N : ℕ) (L : Length) :
    Continuous (projectedPath N L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time =>
    projectConfiguration N L (p.1 p.2))
  unfold projectConfiguration project
  fun_prop

/-- The sum over endpoint lifts preserves joint measurability of the bridge measures. -/
theorem measurable_torusBridge (hjoint : EuclideanKernelMeasurableStatement)
    (N : ℕ) (L : Length) (β : Duration) :
    Measurable (fun p : Start N × Start N => torusBridge N L β p.1 p.2) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [torusBridge, Measure.sum_apply _ hs]
  apply Measurable.tsum
  intro k
  have hl : Continuous (fun Y : Start N => liftedEndpoint N L Y k) := by
    unfold liftedEndpoint
    fun_prop
  have hep : Measurable (fun p : Start N × Start N =>
      (p.1, liftedEndpoint N L p.2 k)) :=
    measurable_fst.prodMk (hl.measurable.comp measurable_snd)
  have he := (hjoint N β).comp hep
  have hm := (Measure.measurable_map (projectedPath N L)
    (continuous_projectedPath N L).measurable).comp he
  exact (Measure.measurable_coe hs).comp hm

/-- A measurable survival event gives a jointly measurable killed kernel. -/
theorem measurable_killedKernel (hjoint : EuclideanKernelMeasurableStatement)
    (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (hsurv : MeasurableSet (survives N L a)) :
    Measurable (fun p : Configuration N L × Configuration N L =>
      killedKernel N L a β p.1 p.2) := by
  have hp : Measurable (fun p : Configuration N L × Configuration N L =>
      (representative N L p.1, representative N L p.2)) :=
    ((measurable_representative N L).comp measurable_fst).prodMk
      ((measurable_representative N L).comp measurable_snd)
  have ht := (measurable_torusBridge hjoint N L β).comp hp
  exact (Measure.measurable_coe hsurv).comp ht

/-- Finite permutation averaging preserves joint measurability of the killed kernel. -/
theorem KernelBorelStatement_holds : SFLean.Full.Winding.KernelBorelStatement := by
  intro hjoint _hrep hdom N L a β
  unfold symmetrizedKernel
  apply measurable_const.mul
  apply Finset.measurable_fun_sum
  intro π _hπ
  have hp : Measurable (fun p : Configuration N L × Configuration N L =>
      (p.1, fun i => p.2 (π i))) :=
    measurable_fst.prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply (π i)).comp measurable_snd)
  have hk := (measurable_killedKernel hjoint N L a β
    (hdom.1 N L a).2.measurableSet).comp hp
  exact hk

end SFLean.Full.W.PATH025
