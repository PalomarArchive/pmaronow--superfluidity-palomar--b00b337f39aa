module

public import SFLean.Full.Surgery.IntegrationNodes
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

/-! Unconditional environment transfer with the measurable and probability data of H5. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace SFLean.Full.Fix2.SGL
open SFLean.SkeletonB

/-- H5 supplies the discrete environment space and the skeleton probability law. -/
def EnvironmentTransferStatementV2 (S : SurgeryModel) : Prop :=
  S.envMeas = ⊤ → IsProbabilityMeasure S.skelLaw →
  S.MatchingLaws → ∀ (V : S.X → Finset S.Cell), Measurable V →
  (∀ x, V x ⊆ S.active) → ∀ p : ℝ,
  (∀ F : Finset S.Cell, S.μ {x | F ⊆ V x} ≤ ENNReal.ofReal (p ^ F.card)) →
    Prescribed S (S.μ.map V) p ∧ IsProbabilityMeasure (S.μ.map V) ∧
    ∀ f : Finset S.Cell × (S.Skel × S.Skel) → ℝ≥0∞, Measurable f →
      (∫⁻ z, f (V z.1,z.2) ∂(S.μ.prod (S.skelLaw.prod S.skelLaw))) =
      ∫⁻ z, f z ∂((S.μ.map V).prod (S.skelLaw.prod S.skelLaw))

theorem environmentTransferV2 (S : SurgeryModel) : EnvironmentTransferStatementV2 S := by
  intro henv hskel hmatch V hV hactive p hbound
  let _ := hskel
  let _ : IsProbabilityMeasure S.μ := hmatch.2.2.2.2.2.2.1
  have hset (A : Set (Finset S.Cell)) : MeasurableSet A := by
    rw [henv]
    exact MeasurableSpace.measurableSet_top
  refine ⟨⟨?_,?_⟩,inferInstance,?_⟩
  · exact (ae_map_iff hV.aemeasurable (hset _)).2
      (Filter.Eventually.of_forall hactive)
  · intro F
    rw [Measure.map_apply hV (hset _)]
    exact hbound F
  · intro f hf
    have hprod : (S.μ.map V).prod (S.skelLaw.prod S.skelLaw) =
        (S.μ.prod (S.skelLaw.prod S.skelLaw)).map (Prod.map V id) := by
      simpa only [Measure.map_id] using
        Measure.map_prod_map S.μ (S.skelLaw.prod S.skelLaw) hV measurable_id
    rw [hprod, lintegral_map hf (hV.prodMap measurable_id)]
    rfl

/-- The previous contract is valid on models carrying these H5 data. -/
theorem environmentTransfer_of_H5_data (S : SurgeryModel)
    (h : EnvironmentTransferStatementV2 S) (henv : S.envMeas = ⊤)
    (hskel : IsProbabilityMeasure S.skelLaw) :
    SFLean.Full.Surgery.EnvironmentTransferStatement S :=
  h henv hskel

end SFLean.Full.Fix2.SGL
