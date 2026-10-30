module

public import SFLean.W.F2LTO010.TrialLaw
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2LTO010
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem trialProjection_injective_at (p : SlabParams) (x : Fin 3 → ℝ) :
    Set.InjOn (trialProjection p) {f | f (0 : Time) = x} := by
  letI : Fact (0 < (side p).val) := ⟨(side p).property⟩
  intro f hf g hg he
  apply ContinuousMap.ext
  intro t
  funext c
  have hc (s : Time) : ((f s c-g s c : ℝ) : AddCircle (side p).val) = 0 := by
    have hs := congrArg (fun ω : RowPath p => ω s c) he
    change (f s c : AddCircle (side p).val) = (g s c : AddCircle (side p).val) at hs
    rw [AddCircle.coe_sub, hs, sub_self]
  have hh := (AddCircle.isCoveringMap_coe (side p).val).const_of_comp
    (show Continuous (fun s : Time => f s c-g s c) by fun_prop)
    (fun s t => (hc s).trans (hc t).symm) (0 : Time) t
  change f 0 c-g 0 c = f t c-g t c at hh
  rw [hf, hg] at hh
  linarith

theorem donor_trial_start (t : ℝ) (x z u : Fin 3 → ℝ) :
    ∀ᵐ f ∂OAI.HardSphere.Bridge.trialKernel t x z u, f (0 : Time) = x := by
  rw [OAI.HardSphere.Bridge.trialKernel_apply]
  have hm : Measurable (OAI.HardSphere.Bridge.trialPath t x z u) :=
    ((OAI.HardSphere.Bridge.trialPath_continuous t x z).comp
      (continuous_const.prodMk continuous_id)).measurable
  apply (ae_map_iff hm.aemeasurable
    (measurableSet_eq_fun (ContinuousMap.measurable_eval (0 : Time)) measurable_const)).2
  exact ae_of_all _ (OAI.HardSphere.Bridge.trial_zero t x z u)

theorem trialLaw_failure_le (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (i : Row p) (u : R3) (P : Set C(Time,Fin 3 → ℝ)) (hP : MeasurableSet P)
    (Q : RowPath p → Prop) (hPQ : ∀ f ∈ P, Q (trialProjection p f)) :
    (trialLawV2 p s v i u) {ω | ¬Q ω} ≤
      OAI.HardSphere.Bridge.trialKernel p.t.val
        (fun j => nearestLift p (cellCenter p v) (s.1.1 i) j)
        (fun j => nearestLift p (cellCenter p v) (s.1.2 (s.2.1.val i)) j)
        (fun j => u j) Pᶜ := by
  let x : Fin 3 → ℝ := fun j => nearestLift p (cellCenter p v) (s.1.1 i) j
  let z : Fin 3 → ℝ := fun j => nearestLift p (cellCenter p v) (s.1.2 (s.2.1.val i)) j
  let A : Set C(Time,Fin 3 → ℝ) := {f | f (0 : Time) = x} ∩ P
  have hA : MeasurableSet A :=
    (measurableSet_eq_fun (ContinuousMap.measurable_eval (0 : Time)) measurable_const).inter hP
  have hinj : Set.InjOn (trialProjection p) A :=
    (trialProjection_injective_at p x).mono inter_subset_left
  have hB := hA.image_of_continuousOn_injOn
    (trialProjection_continuous p).continuousOn hinj
  have hsub : {ω : RowPath p | ¬Q ω} ⊆ (trialProjection p '' A)ᶜ := by
    rintro ω hω ⟨f,hf,rfl⟩
    exact hω (hPQ f hf.2)
  apply (measure_mono hsub).trans
  rw [trialLaw_donor, Measure.map_apply (trialProjection_continuous p).measurable hB.compl]
  apply measure_mono_ae
  filter_upwards [donor_trial_start p.t.val x z (fun j => u j)] with f hf
  intro hbad hgood
  exact hbad ⟨f,⟨hf,hgood⟩,rfl⟩

end SFLean.Full.W.F2LTO010
