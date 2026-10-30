module

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID325

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]

/-- Recover an action from its absolutely integrable pairings, using finite-set tests. -/
theorem action_of_pairing (K : α → α → ℂ) (v F : Lp ℂ 2 μ)
    (hint : ∀ u : Lp ℂ 2 μ, Integrable
      (fun Z : α × α => star (u Z.1) * K Z.1 Z.2 * v Z.2) (μ.prod μ))
    (hpair : ∀ u : Lp ℂ 2 μ,
      (∫ Z : α × α, star (u Z.1) * K Z.1 Z.2 * v Z.2 ∂μ.prod μ) = inner ℂ u F) :
    (fun X => ∫ Y, K X Y * v Y ∂μ) =ᵐ[μ] F := by
  have hlocal (s : Set α) (hs : MeasurableSet s) (hμs : μ s < ∞) :
      IntegrableOn (fun X => ∫ Y, K X Y * v Y ∂μ) s μ ∧
      (∫ X in s, (∫ Y, K X Y * v Y ∂μ) ∂μ) = ∫ X in s, F X ∂μ := by
    let u : Lp ℂ 2 μ := indicatorConstLp 2 hs hμs.ne 1
    have hu : u =ᵐ[μ] s.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
    have he : (fun X => ∫ Y, star (u X) * K X Y * v Y ∂μ) =ᵐ[μ]
        s.indicator (fun X => ∫ Y, K X Y * v Y ∂μ) := by
      filter_upwards [hu] with X hX
      rw [hX]
      by_cases hXs : X ∈ s <;> simp [hXs]
    refine ⟨(integrable_indicator_iff hs).mp ((hint u).integral_prod_left.congr he), ?_⟩
    calc
      _ = ∫ X, (∫ Y, star (u X) * K X Y * v Y ∂μ) ∂μ := by
        rw [← integral_indicator hs]
        exact integral_congr_ae he.symm
      _ = inner ℂ u F := (integral_prod _ (hint u)).symm.trans (hpair u)
      _ = ∫ X in s, F X ∂μ := by
        rw [L2.inner_def, ← integral_indicator hs]
        apply integral_congr_ae
        filter_upwards [hu] with X hX
        rw [hX]
        by_cases hXs : X ∈ s <;> simp [hXs, RCLike.inner_apply]
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s hs hμs => (hlocal s hs hμs).1)
    (fun s _ hμs => ?_) (fun s hs hμs => (hlocal s hs hμs).2)
  exact integrableOn_Lp_of_measure_ne_top F (by norm_num) hμs.ne

/-- Absolute pairings also give integrable fibers outside a single null set. -/
theorem fibers_of_pairing (K : α → α → ℂ) (v : Lp ℂ 2 μ)
    (hint : ∀ u : Lp ℂ 2 μ, Integrable
      (fun Z : α × α => star (u Z.1) * K Z.1 Z.2 * v Z.2) (μ.prod μ)) :
    ∀ᵐ X ∂μ, Integrable (fun Y => K X Y * v Y) μ := by
  have hn (n : ℕ) : ∀ᵐ X ∂μ, X ∈ spanningSets μ n →
      Integrable (fun Y => K X Y * v Y) μ := by
    let u : Lp ℂ 2 μ := indicatorConstLp 2 (measurableSet_spanningSets μ n)
      (measure_spanningSets_lt_top μ n).ne 1
    filter_upwards [(hint u).prod_right_ae,
      (indicatorConstLp_coeFn : u =ᵐ[μ] (spanningSets μ n).indicator (fun _ => (1 : ℂ)))]
      with X hX hu hmem
    change u X = _ at hu
    simpa only [hu, Set.indicator_of_mem hmem, star_one, one_mul] using hX
  filter_upwards [ae_all_iff.mpr hn] with X hX
  obtain ⟨n, hn⟩ := mem_iUnion.mp (iUnion_spanningSets μ ▸ mem_univ X)
  exact hX n hn

end SFLean.Full.W.RESID325
