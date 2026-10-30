module

public import SFLean.W.FKW2.Pairing

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology

namespace SFLean.Full.W.FKW2

open SFLean.Full.W.CC01.CFK

theorem path_pairing (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (t : ℝ) (ht : 0 < t)
    (f : containerSpace N U a) :
    inner ℂ (pullStart N (f : ContainerL2 N))
      (survivalMultiplier N U a t hU (pullEnd N t (f : ContainerL2 N))) =
        inner ℂ f (transition N U a hU hb t f) := by
  let Q := formSubmodule N U a
  let J := formEmbedding N U a
  let E := (containerSpace N U a).subtypeL
  let A := (pullStart N).toContinuousLinearMap.comp E
  let B := (survivalMultiplier N U a t hU).comp
    ((pullEnd N t).toContinuousLinearMap.comp E)
  let P : Set (containerSpace N U a) :=
    {f | inner ℂ (A f) (B f) = inner ℂ f (transition N U a hU hb t f)}
  have hclosed : IsClosed P := isClosed_eq (A.continuous.inner B.continuous)
    (continuous_id.inner (transition N U a hU hb t).continuous)
  let T : Set Q := {u | (u : ContainerJet N) ∈ containerSmoothJets N U a}
  have he : Subtype.val '' T = containerSmoothJets N U a := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hu
      refine ⟨⟨u, ?_⟩, hu, rfl⟩
      change u ∈ (formSubmodule N U a : Set (ContainerJet N))
      rw [formSubmodule_eq]
      exact subset_closure hu
  have hd : Dense T := by
    apply Subtype.dense_iff.mpr
    intro u hu
    have hu' : u ∈ closure (containerSmoothJets N U a) := by
      change u ∈ containerFormDomain N U a
      rw [← formSubmodule_eq]
      exact hu
    exact (congrArg (fun S : Set (ContainerJet N) => u ∈ closure S) he).mpr hu'
  have hQ : ∀ u : Q, J u ∈ P := by
    intro u
    apply (hclosed.preimage J.continuous).closure_subset_iff.mpr ?_ (hd u)
    intro v hv
    exact smooth_path_pairing N U a hU hb t ht v hv (J v) rfl
  exact hclosed.closure_subset_iff.mpr (range_subset_iff.mpr hQ)
    (formEmbedding_dense N U a f)

end SFLean.Full.W.FKW2
