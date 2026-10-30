module

public import SFLean.W.CC01.CFK.NiceZero
public import OAI.Analysis.HardSphere.Orbitals.StrongContractionLimitDense

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology

namespace SFLean.Full.W.CC01.CFK

open SFLean.Full.Contrib.CC01.CFK

theorem formEmbedding_dense (N : ℕ) (U : Set R3) (a : ℝ) :
    DenseRange (formEmbedding N U a) := by
  let Q := formSubmodule N U a
  let J := formEmbedding N U a
  let P : Q →L[ℂ] ContainerL2 N := (containerSpace N U a).subtypeL.comp J
  have hr : Subtype.val '' range J = scalar '' containerFormDomain N U a := by
    ext x
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, formSubmodule_eq N U a ▸ u.property, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have hu' : u ∈ Q := by
        change u ∈ (formSubmodule N U a : Set (ContainerJet N))
        rw [formSubmodule_eq]
        exact hu
      exact ⟨J ⟨u, hu'⟩, ⟨⟨u, hu'⟩, rfl⟩, rfl⟩
  have hspan : (Submodule.span ℂ (scalar '' containerFormDomain N U a) : Set (ContainerL2 N)) =
      scalar '' containerFormDomain N U a := by
    have hp : P.range = Submodule.span ℂ (scalar '' containerFormDomain N U a) := by
      apply le_antisymm
      · rintro _ ⟨u, rfl⟩
        exact Submodule.subset_span ⟨u, formSubmodule_eq N U a ▸ u.property, rfl⟩
      · apply Submodule.span_le.mpr
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨⟨u, by
          change u ∈ (formSubmodule N U a : Set (ContainerJet N))
          rw [formSubmodule_eq]; exact hu⟩, rfl⟩
    rw [← hp]
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, formSubmodule_eq N U a ▸ u.property, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, by
        change u ∈ (formSubmodule N U a : Set (ContainerJet N))
        rw [formSubmodule_eq]; exact hu⟩, rfl⟩
  apply Subtype.dense_iff.mpr
  intro x hx
  change x ∈ closure (Submodule.span ℂ (scalar '' containerFormDomain N U a) : Set (ContainerL2 N)) at hx
  have hx' : x ∈ closure (scalar '' containerFormDomain N U a) := by
    simpa only [hspan] using hx
  exact (congrArg (fun A : Set (ContainerL2 N) => x ∈ closure A) hr).mpr hx'

theorem transition_all_contraction (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (t : ℝ) (f : containerSpace N U a) :
    ‖transition N U a hU hb t f‖ ≤ ‖f‖ := by
  rw [← transition_clamp N U a hU hb t]
  exact transition_contraction N U a hU hb _ (le_max_left _ _) f

theorem formVector_zero (N : ℕ) (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (u : formSubmodule N U a) :
    Tendsto (fun t : ℝ => transition N U a hU hb t (formEmbedding N U a u))
      (𝓝 0) (𝓝 (formEmbedding N U a u)) := by
  let Q := formSubmodule N U a
  let J := formEmbedding N U a
  let T : Set Q := {u | (u : ContainerJet N) ∈ containerSmoothJets N U a}
  have he : Subtype.val '' T = containerSmoothJets N U a := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hx
      refine ⟨⟨x, ?_⟩, hx, rfl⟩
      change x ∈ (formSubmodule N U a : Set (ContainerJet N))
      rw [formSubmodule_eq]
      exact subset_closure hx
  have hd : Dense T := by
    apply Subtype.dense_iff.mpr
    intro v hv
    have hv' : v ∈ closure (containerSmoothJets N U a) := by
      change v ∈ containerFormDomain N U a
      rw [← formSubmodule_eq]
      exact hv
    exact (congrArg (fun A : Set (ContainerJet N) => v ∈ closure A) he).mpr hv'
  have hLip (t : ℝ) : LipschitzWith 1 (fun v : Q => transition N U a hU hb t (J v)) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub]
    calc
      _ ≤ ‖J (v - w)‖ := transition_all_contraction N U a hU hb t _
      _ ≤ ‖v - w‖ := ((J.le_opNorm _).trans (by
        simpa only [one_mul] using (mul_le_mul_of_nonneg_right
          (formEmbedding_norm_le N U a) (norm_nonneg (v - w)))))
  have hclosed : IsClosed {v : Q | Tendsto (fun t : ℝ => transition N U a hU hb t (J v))
      (𝓝 0) (𝓝 (J v))} :=
    (LipschitzWith.uniformEquicontinuous _ 1 hLip).equicontinuous.isClosed_setOfPred_tendsto J.continuous
  apply hclosed.closure_subset_iff.mpr _ (hd u)
  intro v hv
  exact smoothJet_zero N U a hU hb v hv

theorem zeroContinuity_holds : ContainerZeroContinuityStatement := by
  intro N _ U a hU hb _ _ f
  exact OAI.HardSphere.strong_contraction_limit_of_dense (transition N U a hU hb) 1
    (transition_all_contraction N U a hU hb) (fun g => by simp)
    (formEmbedding N U a) (formEmbedding_dense N U a) (formVector_zero N U a hU hb) f

end SFLean.Full.W.CC01.CFK
