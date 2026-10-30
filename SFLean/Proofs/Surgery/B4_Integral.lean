module

public import SFLean.Proofs.Surgery.B4_Union

@[expose] public section

/-!
# Lemma 7.3(2): one-row block integral

The finite union estimate is integrated only over individually permitted opponents.
-/

noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery

variable {I J Cell Grp P : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

theorem b4_measurable_block (F : Fiber I J P) (hF : FiberLaws F) (W X : Finset I) :
    MeasurableSet (F.passBlock W X) := by
  have heq : F.passBlock W X =
      (⋂ i ∈ W, ⋂ k ∈ W, ⋂ (_ : k ≠ i),
        (fun ω : I → P => (ω i, ω k)) ⁻¹' F.ok i k) ∩
      (⋂ i ∈ W, ⋂ k ∈ X, (fun ω : I → P => (ω i, ω k)) ⁻¹' F.ok i k) := by
    ext ω; simp [Fiber.passBlock]
  have hp : ∀ i k, MeasurableSet ((fun ω : I → P => (ω i, ω k)) ⁻¹' F.ok i k) :=
    fun i k => ((measurable_pi_apply i).prodMk (measurable_pi_apply k)) (hF.2.2.2.1 i k)
  rw [heq]
  apply MeasurableSet.inter
  · exact MeasurableSet.biInter (Set.to_countable _) fun i _ =>
      MeasurableSet.biInter (Set.to_countable _) fun k _ => MeasurableSet.iInter fun _ => hp i k
  · exact MeasurableSet.biInter (Set.to_countable _) fun i _ =>
      MeasurableSet.biInter (Set.to_countable _) fun k _ => hp i k

theorem b4_pass_insert (F : Fiber I J P) (hF : FiberLaws F)
    (W X : Finset I) (i : I) (hiW : i ∉ W) (hiX : i ∉ X) (ξ : I → P) (x : P) :
    Function.update ξ i x ∈ F.passBlock (insert i W) X ↔
      ξ ∈ F.passBlock W X ∧ ∀ k ∈ W ∪ X, (x, ξ k) ∈ F.ok i k := by
  constructor
  · intro h
    constructor
    · constructor
      · intro j hj k hk hkj
        have hji : j ≠ i := ne_of_mem_of_not_mem hj hiW
        have hki : k ≠ i := ne_of_mem_of_not_mem hk hiW
        simpa [hji, hki] using h.1 j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) hkj
      · intro j hj k hk
        have hji : j ≠ i := ne_of_mem_of_not_mem hj hiW
        have hki : k ≠ i := ne_of_mem_of_not_mem hk hiX
        simpa [hji, hki] using h.2 j (mem_insert_of_mem hj) k hk
    · intro k hk
      rcases mem_union.mp hk with hk | hk
      · have hki : k ≠ i := ne_of_mem_of_not_mem hk hiW
        simpa [hki] using h.1 i (mem_insert_self _ _) k (mem_insert_of_mem hk) hki
      · have hki : k ≠ i := ne_of_mem_of_not_mem hk hiX
        simpa [hki] using h.2 i (mem_insert_self _ _) k hk
  · rintro ⟨hW, hT⟩
    constructor
    · intro j hj k hk hkj
      by_cases hji : j = i
      · subst j
        have hkW : k ∈ W := mem_of_mem_insert_of_ne hk hkj
        simpa [hkj] using hT k (mem_union_left _ hkW)
      · have hjW : j ∈ W := mem_of_mem_insert_of_ne hj hji
        by_cases hki : k = i
        · subst k
          have hjT := hT j (mem_union_left _ hjW)
          simpa [hji] using (hF.2.2.2.2 i j x (ξ j)).1 hjT
        · have hkW : k ∈ W := mem_of_mem_insert_of_ne hk hki
          simpa [hji, hki] using hW.1 j hjW k hkW hkj
    · intro j hj k hk
      have hki : k ≠ i := ne_of_mem_of_not_mem hk hiX
      by_cases hji : j = i
      · subst j
        simpa [hki] using hT k (mem_union_right _ hk)
      · have hjW : j ∈ W := mem_of_mem_insert_of_ne hj hji
        simpa [hji, hki] using hW.2 j hjW k hk

/-- Removing one integrated row costs at most the local failed-check mass. -/
theorem b4_block_step (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (p : ComparisonData) (hF : FiberLaws F)
    (h1 : H1at G D F p.Rint) (h31 : H31at G D F p.η1)
    (τ : I ≃ J) (O W X : Finset I) (ω : I → P) (i : I) (N : ℕ)
    (hiW : i ∉ W) (hiX : i ∉ X) (hX : F.PermittedOn τ X ω)
    (hcross : crossed G D i (τ i))
    (hcount : #{k ∈ W ∪ X | k ≠ i ∧ G.dist (D.anch i) (D.anch k) ≤ p.Rint} ≤ N)
    (hhalf : F.K i (τ i) Set.univ ≤ 2 * F.zhat τ O ω i) :
    ((1 - 2 * (N : ℝ≥0) * p.η1 : ℝ≥0) : ℝ≥0∞) * F.zhat τ O ω i *
      F.ZBlock τ O W X ω ≤ F.ZBlock τ O (insert i W) X ω := by
  haveI : ∀ k, IsFiniteMeasure (F.K k (τ k)) := fun k => hF.1 k (τ k)
  let μ := fun k => F.absorbed τ O ω k
  haveI : ∀ k, IsFiniteMeasure (μ k) := fun k => by
    dsimp [μ, Fiber.absorbed]
    infer_instance
  let c : ℝ≥0∞ := ((1 - 2 * (N : ℝ≥0) * p.η1 : ℝ≥0) : ℝ≥0∞) * F.zhat τ O ω i
  let f := (F.passBlock (insert i W) X).indicator (1 : (I → P) → ℝ≥0∞)
  let g := (F.passBlock W X).indicator (1 : (I → P) → ℝ≥0∞)
  have hf : Measurable f := measurable_one.indicator (b4_measurable_block F hF _ _)
  have hg : Measurable g := measurable_one.indicator (b4_measurable_block F hF _ _)
  change c * lmarginal μ W g ω ≤ lmarginal μ (insert i W) f ω
  rw [lmarginal_insert' f hf hiW]
  have hconst : c * lmarginal μ W g ω = lmarginal μ W (fun ξ => c * g ξ) ω := by
    exact (lintegral_const_mul c (hg.comp measurable_updateFinset)).symm
  rw [hconst]
  apply lintegral_mono_ae
  have hall : ∀ᵐ y ∂(Measure.pi fun k : W => μ k), ∀ k : W, y k ∈ F.permitted k (τ k) := by
    rw [ae_all_iff]
    intro k
    have hk : ∀ᵐ x ∂μ k, x ∈ F.permitted k (τ k) := by
      rw [ae_iff]
      exact le_antisymm ((Measure.restrict_le_self _).trans_eq (hF.2.2.1 k (τ k))) bot_le
    exact (Measure.tendsto_eval_ae_ae (μ := fun j : W => μ j)).eventually hk
  filter_upwards [hall] with y hy
  let ξ := updateFinset ω W y
  have hperm : F.PermittedOn τ (W ∪ X) ξ := by
    intro k hk
    rcases mem_union.mp hk with hk | hk
    · simpa [ξ, updateFinset, hk] using hy ⟨k, hk⟩
    · by_cases hkW : k ∈ W
      · simpa [ξ, updateFinset, hkW] using hy ⟨k, hkW⟩
      · simpa [ξ, updateFinset, hkW] using hX k hk
  have hinner := b4_local_union G D F p hF h1 h31 τ O (W ∪ X) ω ξ i N
    hcross (by simp [hiW, hiX]) hperm hcount hhalf
  change c * g ξ ≤ ∫⁻ x, f (Function.update ξ i x) ∂μ i
  by_cases hξ : ξ ∈ F.passBlock W X
  · have heq : (fun x => f (Function.update ξ i x)) =
        {x | ∀ k ∈ W ∪ X, (x, ξ k) ∈ F.ok i k}.indicator (1 : P → ℝ≥0∞) := by
      funext x
      have he := b4_pass_insert F hF W X i hiW hiX ξ x
      by_cases hx : ∀ k ∈ W ∪ X, (x, ξ k) ∈ F.ok i k
      · dsimp only [f]
        rw [Set.indicator_of_mem (he.mpr ⟨hξ, hx⟩), Set.indicator_of_mem (show x ∈ {x | ∀ k ∈ W ∪ X, (x, ξ k) ∈ F.ok i k} from hx)]
        rfl
      · dsimp only [f]
        rw [Set.indicator_of_notMem (fun h => hx (he.mp h).2), Set.indicator_of_notMem (show x ∉ {x | ∀ k ∈ W ∪ X, (x, ξ k) ∈ F.ok i k} from hx)]
    rw [heq, lintegral_indicator (b4_measurable_checks F hF i _ ξ)]
    simpa [g, hξ, c, μ] using hinner
  · simp [g, hξ]

end SFLean.Surgery
