module

public import SFLean.Full.Surgery.FoundationNodes
public import SFLean.Proofs.Surgery.Final
public import SFLean.Proofs.Variance.Final

@[expose] public section

/-! Proven fixed-fiber inputs and the measurable null-hull good set. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace SFLean.Full.Surgery

/-- A measurable conull subset retains all universal quantifiers inside p. -/
def NullHullStatement : Prop :=
  ∀ {E : Type} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (p : E → Prop), (∀ᵐ e ∂ν, p e) →
    ∃ B : Set E, MeasurableSet B ∧ ν B = 1 ∧ ∀ e ∈ B, p e

theorem nullHull : NullHullStatement := by
  intro E _ ν _ p hp
  have hz : ν {e | ¬ p e} = 0 := by simpa only [ae_iff] using hp
  refine ⟨(toMeasurable ν {e | ¬ p e})ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · rw [measure_compl (measurableSet_toMeasurable _ _) (by rw [measure_toMeasurable, hz]; simp),
      measure_toMeasurable, hz]
    simp
  · intro e he
    by_contra hn
    exact he (subset_toMeasurable ν {e | ¬ p e} hn)

theorem goodFiberSelection (S : SFLean.SkeletonB.SurgeryModel) :
    SFLean.SkeletonB.GoodFiberSelectionStatement S := by
  intro hMatching hAnalytic hroute
  rcases hMatching with ⟨hMF,hC,hE,hX,hP,hν,hμ,hexp,hmap,hκ,hdis,
    hm,hM,hmst,hgeom,hlaws,hrows,hae⟩
  rcases hAnalytic with ⟨hmass,hCint,hball,hyp⟩
  letI := hν
  apply nullHull S.ν (fun e => SFLean.Surgery.GoodFiber S.geom (S.rows e)
    (S.fiber e) S.router S.cmp)
  filter_upwards [hae,hyp] with e he hh
  exact ⟨⟨hgeom,(hrows e).2.2.2.1,he.1⟩,hmass,hh,hroute e⟩

/-- No L3 algebra result remains a new global proof premise. -/
def FixedFiberStatement (S : SFLean.SkeletonB.SurgeryModel) : Prop :=
  (∀ e, SFLean.Surgery.SurgeryAlgebraStatement S.geom (S.rows e) (S.fiber e) S.router S.cmp) ∧
  (∀ e, SFLean.Surgery.KernelRealizationStatement S.geom (S.rows e) (S.fiber e)
    S.router S.cmp) ∧
  (∀ e, SFLean.Surgery.SignedBochnerStatement S.geom (S.rows e) (S.fiber e)
    S.router S.cmp) ∧ SFLean.Variance.LemVarMixtureUnsignedCoreStatement ∧
  SFLean.Variance.LemVarMixtureSignedCoreStatement ∧ SFLean.Variance.LemVarFibersGluingStatement

theorem fixedFiber (S : SFLean.SkeletonB.SurgeryModel) : FixedFiberStatement S :=
  ⟨fun e => SFLean.Surgery.surgery_algebra_final S.geom (S.rows e) (S.fiber e)
      S.router S.cmp,
    fun e => SFLean.Surgery.kernel_realization_final S.geom (S.rows e) (S.fiber e)
      S.router S.cmp,
    fun e => SFLean.Surgery.signed_bochner_final S.geom (S.rows e) (S.fiber e)
      S.router S.cmp,
    SFLean.Variance.lem_var_mixture_unsigned_final,
    SFLean.Variance.lem_var_mixture_signed_final,
    SFLean.Variance.lem_var_fibers_gluing_final⟩

end SFLean.Full.Surgery
