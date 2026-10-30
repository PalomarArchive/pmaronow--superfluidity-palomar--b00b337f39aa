module

public import SFLean.Statements.Surgery.Nodes

@[expose] public section

/-! Lemma 7.6(2): measurable tests and normalization at the named fiber law. -/
noncomputable section
open MeasureTheory Finset Function
open scoped NNReal ENNReal Classical
namespace SFLean.Surgery.B7
variable {I J Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

lemma measurable_state {β : Type*} [MeasurableSpace β]
    {f : (I ≃ J) → (I → P) → β} (hf : ∀ τ, Measurable (f τ)) :
    Measurable (fun x : State I J P => f x.matching x.paths) := by
  have h := @measurable_from_prod_countable_right (I ≃ J) (I → P) β ⊤
    inferInstance inferInstance inferInstance inferInstance
    (fun z => f z.1 z.2) hf
  exact h.comp (comap_measurable _)

lemma measurable_phi (F : Fiber I J P) (hF : FiberLaws F) (S : Finset I) :
    Measurable (F.Φ S) := by
  have hs : F.passSet S = ⋂ i ∈ S, ⋂ k, ⋂ (_ : k ≠ i),
      (fun ω : I → P => (ω i, ω k)) ⁻¹' F.ok i k := by
    ext ω; simp [Fiber.passSet]
  refine measurable_one.indicator ?_
  rw [hs]
  exact MeasurableSet.biInter (Set.to_countable _) fun i _ =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      ((measurable_pi_apply i).prodMk (measurable_pi_apply k)) (hF.2.2.2.1 i k)

lemma measurable_zs (F : Fiber I J P) (hF : FiberLaws F) (τ : I ≃ J) (S : Finset I) :
    Measurable (F.ZS τ S) := by
  letI (i : I) (j : J) : IsFiniteMeasure (F.K i j) := hF.1 i j
  exact (measurable_phi F hF S).lmarginal _

lemma measurable_incoming (D : RowData I J Cell Grp) (F : Fiber I J P)
    (hF : FiberLaws F) {G : CellGeom Cell} (RM : RouteMap G Skel)
    {a : Grp} (u : LabeledRoute G D a) (Γ : Skel) :
    Measurable (fun x : State I J P => incoming D F RM u Γ x.matching x.paths) := by
  apply measurable_state
  intro τ
  exact (measurable_const.mul (measurable_zs F hF _ _)).div (measurable_zs F hF _ _)

lemma measurable_qact (F : Fiber I J P) (hF : FiberLaws F) (S : Finset I)
    (π : Equiv.Perm I) (rt : (I ≃ J) → ℝ≥0∞)
    {f : (I ≃ J) → (I → P) → ℝ≥0∞} (hf : ∀ τ, Measurable (f τ)) (σ : I ≃ J) :
    Measurable (F.qAct S π rt f σ) := by
  letI (i : I) (j : J) : IsFiniteMeasure (F.K i j) := hF.1 i j
  exact measurable_const.mul
    (((measurable_phi F hF S).mul (hf _)).lmarginal _ |>.div (measurable_zs F hF _ _))

lemma normalized_reverse (F : Fiber I J P) (hM : FiberMeasureStatement F)
    (hRev : ReverseDensityStatement F) (hF : FiberBase F)
    (S : Finset I) (π : Equiv.Perm I) (hπ : ∀ i ∉ S, π i = i)
    (rt : (I ≃ J) → ℝ≥0∞) (f : (I ≃ J) → (I → P) → ℝ≥0∞)
    (hf : ∀ τ, Measurable (f τ)) :
    F.mean (F.qAct S π rt f) = F.mean (fun τ ω => F.cDens S π rt τ ω * f τ ω) := by
  have hc (τ : I ≃ J) : Measurable (F.cDens S π rt τ) :=
    (measurable_const.mul (measurable_zs F hF.1 _ _)).div (measurable_zs F hF.1 _ _)
  rw [(hM hF).2.2.1 _ (measurable_qact F hF.1 S π rt hf),
    (hM hF).2.2.1 (fun τ ω => F.cDens S π rt τ ω * f τ ω)
      (fun τ => (hc τ).mul (hf τ))]
  rcases isEmpty_or_nonempty (I → P) with h | ⟨⟨x⟩⟩
  · simp [Fiber.pathMeasure, lintegral_of_isEmpty]
  · rw [hRev hF.1 S π hπ rt f hf x]

lemma marginal_mul_indep {μ : I → Measure P} {S : Finset I}
    {g f : (I → P) → ℝ≥0∞}
    (hg : ∀ x y : I → P, (∀ i ∉ S, x i = y i) → g x = g y)
    (hf : Measurable f) (x : I → P) :
    lmarginal μ S (fun z => g z * f z) x = g x * lmarginal μ S f x := by
  simp only [lmarginal]
  have hx (y : (i : S) → P) : g (updateFinset x S y) = g x := by
    apply hg
    intro i hi
    simp [updateFinset, hi]
  simp_rw [hx]
  exact lintegral_const_mul _ (hf.comp measurable_updateFinset)

lemma zs_pos_ae (F : Fiber I J P) (hM : FiberMeasureStatement F) (hF : FiberBase F)
    (S : Finset I) : ∀ᵐ x ∂F.μE, 0 < F.ZS x.matching S x.paths := by
  let g : (I ≃ J) → (I → P) → ℝ≥0∞ := fun τ =>
    {ω | F.ZS τ S ω = 0}.indicator 1
  have hg (τ : I ≃ J) : Measurable (g τ) :=
    measurable_one.indicator ((measurable_zs F hF.1 τ S) (measurableSet_singleton 0))
  have hzero : F.mean g = 0 := by
    rw [(hM hF).2.2.1 g hg]
    suffices (∑ τ : I ≃ J, ∫⁻ ω, F.Φ univ ω * g τ ω ∂F.pathMeasure τ) = 0 by
      rw [this, mul_zero]
    apply Finset.sum_eq_zero
    intro τ _
    letI (i : I) (j : J) : IsFiniteMeasure (F.K i j) := hF.1.1 i j
    have hlocal : lmarginal (fun i => F.K i (τ i)) S
        (fun ω => g τ ω * F.Φ S ω) = 0 := by
      funext ω
      rw [marginal_mul_indep (fun x y hxy => by
        have h := lmarginal_congr (fun i => F.K i (τ i)) (F.Φ S) hxy
        change F.ZS τ S x = F.ZS τ S y at h
        simp only [g, Set.indicator_apply, Set.mem_setOf_eq]
        rw [h]; rfl) (measurable_phi F hF.1 S)]
      change g τ ω * F.ZS τ S ω = 0
      by_cases hz : F.ZS τ S ω = 0 <;> simp [g, hz]
    have htotal : (∫⁻ ω, g τ ω * F.Φ S ω ∂F.pathMeasure τ) = 0 := by
      have ht := lintegral_eq_of_lmarginal_eq (μ := fun i => F.K i (τ i)) S
        ((hg τ).mul (measurable_phi F hF.1 S)) (g := fun _ => 0)
        measurable_const (by
          change lmarginal (fun i => F.K i (τ i)) S (fun ω => g τ ω * F.Φ S ω) = _
          rw [hlocal]
          funext x
          simp [lmarginal])
      simpa [Fiber.pathMeasure] using ht
    apply le_antisymm _ bot_le
    change (∫⁻ ω, F.Φ univ ω * g τ ω ∂F.pathMeasure τ) ≤ (0 : ℝ≥0∞)
    rw [← htotal]
    apply lintegral_mono
    intro ω
    change F.Φ univ ω * g τ ω ≤ g τ ω * F.Φ S ω
    rw [mul_comm (g τ ω)]
    gcongr
    unfold Fiber.Φ
    by_cases hu : ω ∈ F.passSet univ
    · have hs : ω ∈ F.passSet S := fun i _ k hk => hu i (mem_univ i) k hk
      simp [Set.indicator_of_mem, hu, hs]
    · simp [Set.indicator_of_notMem, hu]
  have hae := (lintegral_eq_zero_iff (measurable_state hg)).1 hzero
  filter_upwards [hae] with x hx
  by_contra hn
  have hz : F.ZS x.matching S x.paths = 0 := le_antisymm (not_lt.mp hn) bot_le
  simpa [g, hz] using hx

lemma reverse_part2 (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
    (RM : RouteMap G Skel) (p : ComparisonData)
    (hIdx : ActiveRouteIndexStatement G D) (hM : FiberMeasureStatement F)
    (hRev : ReverseDensityStatement F) : LemSurgeryReversePart2Statement G D F RM p := by
  intro hGood a u Γ
  have hF : FiberBase F := hGood.1.2.2
  refine ⟨measurable_incoming D F hF.1 RM u Γ, ?_, ?_⟩
  · filter_upwards [zs_pos_ae F hM hF u.selected] with x hx
    exact ⟨hx, (hM hF).2.1 _ _ _⟩
  · intro f hf
    apply normalized_reverse F hM hRev hF u.selected u.perm _ _ f hf
    intro i hi
    have hs : u.perm.support = u.selected := hIdx.2.2 a u.1.toRoute u.2
    exact Equiv.Perm.notMem_support.mp (by rwa [hs])

end SFLean.Surgery.B7
