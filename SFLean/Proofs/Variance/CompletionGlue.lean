module

public import SFLean.Statements.Variance.Nodes
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

@[expose] public section

/-!
# Completion and accepted-kernel transfer

Sources: `06-surgery.tex:255,630–642`, `09-proof-stiffness.tex:22`,
`10-proof-ncri.tex:212`; Definition 5.1 and Theorem 7.14.
The parameter law is independent of the state. Absolute convergence is
integrability on the explicitly named composition-product law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance

/-- Evaluate an average without requiring finiteness of the averaged kernel. -/
lemma completion_glue_mixture_apply {X G : Type} [MeasurableSpace X]
    [MeasurableSpace G] (p : Measure G) [IsProbabilityMeasure p]
    (q : Kernel (G × X) X) (x : X) (s : Set X) (hs : MeasurableSet s) :
    mixture p q x s = ∫⁻ a, q (a, x) s ∂p := by
  rw [mixture, Kernel.comp_apply' _ _ _ hs, Kernel.prod_apply, Kernel.const_apply,
    Kernel.id_apply, Measure.prod_dirac,
    lintegral_map (q.measurable_coe hs) (by fun_prop)]

/-- Averaging independent parameters commutes with completion. -/
theorem completion_glue_mixture : CompletionMixtureStatement := by
  intro X G _ _ p _ q _ hq
  dsimp only
  have hmass (x : X) : Measurable (fun a => q (a, x) Set.univ) :=
    (q.measurable_coe MeasurableSet.univ).comp (by fun_prop)
  have hbound (x : X) : (∫⁻ a, q (a, x) Set.univ ∂p) ≤ 1 := by
    calc
      (∫⁻ a, q (a, x) Set.univ ∂p) ≤ ∫⁻ _ : G, (1 : ℝ≥0∞) ∂p :=
        lintegral_mono fun a => hq (a, x)
      _ = 1 := by simp
  refine ⟨?_, ?_⟩
  · intro x
    rw [completion_glue_mixture_apply p q x Set.univ MeasurableSet.univ]
    exact hbound x
  · have hd : Measurable (Function.uncurry (fun z : G × X =>
        fun _ : X => (1 : ℝ≥0∞) - q z Set.univ)) :=
      measurable_const.sub ((q.measurable_coe MeasurableSet.univ).comp measurable_fst)
    ext x s hs
    rw [completion_glue_mixture_apply p _ x s hs]
    simp_rw [add_apply, Kernel.withDensity_apply _ hd,
      Kernel.deterministic_apply, withDensity_const, Measure.add_apply,
      Measure.smul_apply, smul_eq_mul]
    change (∫⁻ a, q (a, x) s + (1 - q (a, x) Set.univ) * Measure.dirac x s ∂p) =
      mixture p q x s + (1 - mixture p q x Set.univ) * Measure.dirac x s
    have hqs : Measurable (fun a : G => q (a, x) s) :=
      (q.measurable_coe hs).comp (measurable_id.prodMk measurable_const)
    have hreject : Measurable (fun a : G => (1 : ℝ≥0∞) - q (a, x) Set.univ) :=
      measurable_const.sub (hmass x)
    rw [lintegral_add_left hqs,
      lintegral_mul_const (Measure.dirac x s) hreject,
      lintegral_sub (f := fun _ : G => (1 : ℝ≥0∞)) (hmass x)
        (ne_top_of_le_ne_top ENNReal.one_ne_top (hbound x))
        (Filter.Eventually.of_forall fun a => hq (a, x))]
    simp [completion_glue_mixture_apply p q x s hs,
      completion_glue_mixture_apply p q x Set.univ MeasurableSet.univ]

/-- Pointwise domination of accepted moves dominates the image laws. -/
lemma completion_glue_comp_le {X : Type} [MeasurableSpace X]
    (μ : Measure X) (q qa : Kernel X X) (c : ℝ≥0∞)
    (hdom : ∀ x s, qa x s ≤ c * q x s) : qa ∘ₘ μ ≤ c • (q ∘ₘ μ) := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.bind_apply hs qa.aemeasurable, Measure.smul_apply, smul_eq_mul,
    Measure.bind_apply hs q.aemeasurable, ← lintegral_const_mul c (q.measurable_coe hs)]
  exact lintegral_mono fun x => hdom x s

/-- Pointwise domination also dominates the joint laws of accepted moves. -/
lemma completion_glue_compProd_le {X : Type} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (q qa : Kernel X X)
    [IsSFiniteKernel q] [IsSFiniteKernel qa] (c : ℝ≥0∞)
    (hdom : ∀ x s, qa x s ≤ c * q x s) : μ ⊗ₘ qa ≤ c • (μ ⊗ₘ q) := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.compProd_apply hs, Measure.smul_apply, smul_eq_mul,
    Measure.compProd_apply hs,
    ← lintegral_const_mul c (Kernel.measurable_kernel_prodMk_left hs)]
  exact lintegral_mono fun x => hdom x (Prod.mk x ⁻¹' s)

/-- Completed-law continuity and joint-law integrability pass to dominated moves. -/
theorem completion_glue_transfer (hbasics : NodeKernelBasicsStatement) :
    AcceptedKernelTransferStatement := by
  intro X _ μ _ q qa hq hqa m _ hdom hac
  obtain ⟨hqfin, hqcomp⟩ := hbasics.2 μ q hq
  obtain ⟨hqafin, hqacomp⟩ := hbasics.2 μ qa hqa
  have : IsFiniteKernel q := hqfin
  have : IsFiniteKernel qa := hqafin
  have hqac : q ∘ₘ μ ≪ μ := by
    rw [hqcomp] at hac
    exact (Measure.AbsolutelyContinuous.add_left_iff.mp hac).1
  have hqaac : qa ∘ₘ μ ≪ μ :=
    (Measure.absolutelyContinuous_of_le_smul
      (completion_glue_comp_le μ q qa m hdom)).trans hqac
  refine ⟨hqac, hqaac, ?_, ?_⟩
  · rw [hqacomp]
    exact hqaac.add_left (withDensity_absolutelyContinuous μ _)
  · intro f hf
    exact (hf.smul_measure (by simp : (m : ℝ≥0∞) ≠ ⊤)).mono_measure
      (completion_glue_compProd_le μ q qa m hdom)

/-- N19: the two completion interfaces, with precisely the frozen dependency. -/
theorem node_completion_glue : NodeCompletionGlueStatement := by
  intro hbasics
  exact ⟨completion_glue_mixture, completion_glue_transfer hbasics⟩

end SFLean.Variance
