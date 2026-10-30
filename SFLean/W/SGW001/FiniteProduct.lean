module

public import SFLean.Full.Surgery.FoundationNodes
public import OAI.Analysis.HardSphere.Kernels.FiniteKernelPi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad

@[expose] public section

/-! Finite products of kernels with pointwise finite masses. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SGW001

/-- Bounded normalization yields measurable products of pointwise finite kernels. -/
theorem FiniteProductStatement_holds : SFLean.Full.Surgery.FiniteProductStatement := by
  intro hnormalize E P I _ _ _ K hfinite
  classical
  choose N hN hN_eq using fun i => hnormalize (K i) (hfinite i)
  have : ∀ i, IsFiniteKernel (N i) := hN
  obtain ⟨F, hFfinite, hF⟩ :=
    OAI.HardSphere.Comparison.exists_kernel_pi (fun _ : I => P) N
  let c : E → ℝ≥0∞ := fun e => ∏ i, max 1 (K i e Set.univ)
  have hc : Measurable c :=
    Finset.measurable_prod _ fun i _ =>
      measurable_const.max ((K i).measurable_coe MeasurableSet.univ)
  have hscale : Measurable (fun e => c e • F e) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [Measure.smul_apply, smul_eq_mul]
    exact hc.mul (F.measurable_coe hs)
  refine ⟨⟨fun e => c e • F e, hscale⟩, ?_⟩
  intro e
  change c e • F e = Measure.pi (fun i => K i e)
  rw [hF e]
  have : ∀ i, IsFiniteMeasure (K i e) :=
    fun i => ⟨lt_top_iff_ne_top.mpr (hfinite i e)⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, Measure.pi_pi]
  change (∏ i, max 1 (K i e Set.univ)) * (∏ i, N i e (s i)) =
    ∏ i, K i e (s i)
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact (congrArg (fun μ : Measure P => μ (s i)) (hN_eq i e).2).symm

end SFLean.Full.W.SGW001
