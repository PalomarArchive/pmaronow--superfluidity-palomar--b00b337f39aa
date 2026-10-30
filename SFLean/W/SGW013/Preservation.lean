module

public import SFLean.Full.Surgery.GlobalNodes

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.SGW013
open SFLean.SkeletonB SFLean.Full.Surgery

/-- Every accepted action is concentrated on the input's exposed fiber. -/
lemma accepted_fiber_support (S : SurgeryModel) (hM : S.MatchingLaws)
    (hC : S.ConstructionLaws) (a : ℕ) (ha : a ∈ Finset.Icc 1 S.m)
    (Γ : S.Skel) (x : S.X) :
    S.accepted a (Γ,x) {y | S.exposed y ≠ S.exposed x} = 0 := by
  rcases hM with ⟨hMF,hcell,hE,hX,hP,hν,hμ,hexp,hmap,hκ,hdis,
    hm,hM,hmst,hgeom,hlaws,hrows,hae⟩
  have := hE
  have hs : MeasurableSet {y | S.exposed y ≠ S.exposed x} :=
    (hexp (measurableSet_singleton (S.exposed x))).compl
  by_cases hx : S.exposed x ∈ S.good
  · let f : S.X → ℝ≥0∞ := {y | S.exposed y ≠ S.exposed x}.indicator 1
    have hf : Measurable f := measurable_const.indicator hs
    have hz (τ : S.I (S.exposed x) ≃ S.J (S.exposed x))
        (ω : S.I (S.exposed x) → S.Path) :
        f (S.embed (S.exposed x) ⟨τ,ω⟩) = 0 := by
      simp [f, (hrows (S.exposed x)).2.2.2.2.2.2.1]
    have heq := (hC.1 a ha).2.2 (S.exposed x) hx Γ f hf (S.decode x)
    rw [hC.2.2 x] at heq
    simpa [f, lintegral_indicator_one hs, hz, SFLean.Surgery.Fiber.qAct, lmarginal] using heq
  · rw [(hC.1 a ha).2.1 x hx Γ]
    simp

/-- Averaging the skeleton retains exposed-fiber support. -/
lemma group_fiber_support (S : SurgeryModel) (hM : S.MatchingLaws)
    (hC : S.ConstructionLaws) (a : ℕ) (ha : a ∈ Finset.Icc 1 S.m)
    (x : S.X) :
    S.qGroup a x {y | S.exposed y ≠ S.exposed x} = 0 := by
  have hE := hM.2.2.1
  have := hE
  have hexp := hM.2.2.2.2.2.2.2.1
  have hs : MeasurableSet {y | S.exposed y ≠ S.exposed x} :=
    (hexp (measurableSet_singleton (S.exposed x))).compl
  by_cases hp : SFinite S.skelLaw
  · have := hp
    rw [SurgeryModel.qGroup, SFLean.Variance.mixture, Kernel.comp_apply' _ _ _ hs,
      Kernel.prod_apply, Kernel.const_apply, Kernel.id_apply, Measure.prod_dirac,
      lintegral_map ((S.accepted a).measurable_coe hs) (by fun_prop)]
    simp_rw [accepted_fiber_support S hM hC a ha]
    simp
  · have hk : ¬ IsSFiniteKernel (Kernel.const S.X S.skelLaw) := by
      intro hk
      have := hk
      exact hp (inferInstanceAs (SFinite (Kernel.const S.X S.skelLaw x)))
    simp [SurgeryModel.qGroup, SFLean.Variance.mixture, hk]

/-- The frozen preservation node, including identity rejection. -/
theorem PreservationStatement_holds (S : SurgeryModel) :
    PreservationStatement S := by
  intro _ hM _ hC
  have hE := hM.2.2.1
  have := hE
  have hexp := hM.2.2.2.2.2.2.2.1
  apply Filter.Eventually.of_forall
  intro x
  rw [ae_iff]
  have hs : MeasurableSet {y | S.exposed y ≠ S.exposed x} :=
    (hexp (measurableSet_singleton (S.exposed x))).compl
  rw [SurgeryModel.Q, SFLean.Variance.completion_apply, Measure.add_apply,
    hC.2.1, Measure.smul_apply, Measure.dirac_apply' _ hs]
  have hz := group_fiber_support S hM hC
  simp only [Finset.sum_eq_zero (fun a ha => hz a ha x), mul_zero]
  simp

end SFLean.Full.W.SGW013
