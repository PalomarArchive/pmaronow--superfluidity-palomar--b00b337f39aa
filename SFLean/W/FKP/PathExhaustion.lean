module

public import SFLean.Full.Contrib.FKP.InnerResolvent
public import OAI.Analysis.HardSphere.Geometry.NormSqIntegral

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace SFLean.Full.W.FKP

/-- Compact path ranges are eventually contained in every compact exhaustion. -/
theorem path_stays_iff_exists_inner
    {T E : Type*} [TopologicalSpace T] [CompactSpace T] [TopologicalSpace E]
    (G : Set E) (D : ℕ → Set E) (hsub : ∀ n, D n ⊆ G)
    (hexh : ∀ K : Set E, IsCompact K → K ⊆ G → ∀ᶠ n in atTop, K ⊆ D n)
    (x : C(T, E)) :
    (∀ s, x s ∈ G) ↔ ∃ n, ∀ s, x s ∈ D n := by
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := (hexh (range x) (isCompact_range x.continuous)
      (by rintro _ ⟨s, rfl⟩; exact hx s)).exists
    exact ⟨n, fun s => hn (mem_range_self s)⟩
  · rintro ⟨n, hn⟩ s
    exact hsub n (hn s)

/-- Strong convergence of survival multipliers uses only compactness and measurability. -/
theorem survival_multipliers_tendsto
    {T E : Type*} [TopologicalSpace T] [CompactSpace T] [TopologicalSpace E]
    [MeasurableSpace C(T, E)] (μ : Measure C(T, E))
    (G : Set E) (D : ℕ → Set E) (hsub : ∀ n, D n ⊆ G) (hmono : Monotone D)
    (hexh : ∀ K : Set E, IsCompact K → K ⊆ G → ∀ᶠ n in atTop, K ⊆ D n)
    (hD : ∀ n, MeasurableSet {x : C(T, E) | ∀ s, x s ∈ D n})
    (hG : MeasurableSet {x : C(T, E) | ∀ s, x s ∈ G}) (f : Lp ℂ 2 μ) :
    Tendsto (fun n => ((Lp.memLp f).indicator (hD n)).toLp
      ({x : C(T, E) | ∀ s, x s ∈ D n}.indicator f)) atTop
      (𝓝 (((Lp.memLp f).indicator hG).toLp
        ({x : C(T, E) | ∀ s, x s ∈ G}.indicator f))) := by
  have he : (⋃ n, {x : C(T, E) | ∀ s, x s ∈ D n}) =
      {x : C(T, E) | ∀ s, x s ∈ G} := by
    ext x
    simpa only [mem_iUnion, mem_ofPred_eq] using
      (path_stays_iff_exists_inner G D hsub hexh x).symm
  have hm : Monotone (fun n => {x : C(T, E) | ∀ s, x s ∈ D n}) := by
    intro n m hnm x hx s
    exact hmono hnm (hx s)
  simpa only [he] using OAI.IndicatorStrong.indicator_tendsto hD hm f

end SFLean.Full.W.FKP
