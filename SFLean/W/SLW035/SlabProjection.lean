module

public import SFLean.W.SLW035.ProductProjection

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW035

open SFLean.Full.Slabs SFLean.Full.Defs.Paths OAI.HardSphere.Comparison

theorem configurationLebesgue_sigmaFinite (N : ℕ) : SigmaFinite (configurationLebesgue N) := by
  have : SigmaFinite euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
  unfold configurationLebesgue
  infer_instance

theorem startLaw_finite (N : ℕ) (L : Length) : IsFiniteMeasure (startLaw N L) := by
  let K : Set (Fin N → Fin 3 → ℝ) :=
    Set.pi univ (fun _ => Set.pi univ (fun _ => Icc 0 L.val))
  let f : (Fin N → Fin 3 → ℝ) → Start N := fun y i => WithLp.toLp 2 (y i)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hf : Continuous f := by unfold f; fun_prop
  have hsub : fundamentalCube N L ⊆ f '' K := by
    intro y hy
    refine ⟨fun i c => y i c, ?_, ?_⟩
    · intro i _ c _
      exact ⟨(hy i c).1, (hy i c).2.le⟩
    · rfl
  have : IsFiniteMeasureOnCompacts euclideanLebesgue := by
    unfold euclideanLebesgue
    infer_instance
  have : SigmaFinite (configurationLebesgue N) := configurationLebesgue_sigmaFinite N
  have : IsFiniteMeasureOnCompacts (configurationLebesgue N) := by
    unfold configurationLebesgue
    infer_instance
  constructor
  change ((configurationLebesgue N).restrict (fundamentalCube N L)) univ < ⊤
  rw [Measure.restrict_apply_univ]
  exact (measure_mono hsub).trans_lt (hK.image hf).measure_lt_top

theorem torusLebesgue_finite (N : ℕ) (L : Length) : IsFiniteMeasure (torusLebesgue N L) := by
  have := startLaw_finite N L
  unfold torusLebesgue
  infer_instance

theorem torus_cutLaw_sfinite (N : ℕ) (L : Length) (a : ℝ) (β δ : Duration) :
    SFinite (cutLaw (torusGas N L a) β δ) := by
  have := torusLebesgue_finite N L
  have : IsFiniteMeasure (cutMeasure (torusGas N L a)) := by
    dsimp only [cutMeasure, torusGas]
    infer_instance
  unfold cutLaw cutBase
  infer_instance

theorem container_cutLaw_sfinite (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (x₀ : R3) (β δ : Duration) : SFinite (cutLaw (containerGas N L a Ω x₀) β δ) := by
  have := configurationLebesgue_sigmaFinite N
  have : SigmaFinite (cutMeasure (containerGas N L a Ω x₀)) := by
    dsimp only [cutMeasure, containerGas]
    infer_instance
  unfold cutLaw cutBase
  infer_instance

theorem pairFactorization_at
    {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (G : Gas N X) (hm : SlabKernelMeasurable G) (β δ : Duration)
    [SFinite (cutLaw G β δ)]
    (hc : ∀ j : Fin (fullCount β δ), Measurable (fullCuts (N := N) (X := X) β δ j))
    (hdis : decomposedLaw G β δ = (cutLaw G β δ).bind (fun c =>
      (conditionalProduct G β δ c).map (fun p => (c, p)))) :
    let P := decomposedLaw G β δ
    let ν := conditionalKernel G hm δ
    (∀ j, P.map (fun w => (w.1, fullPiece β δ j w)) =
      P.map Prod.fst ⊗ₘ ν.comap (fullCuts β δ j) (hc j)) ∧
    (∀ j k, j ≠ k → P.map (fun w => ((w.1, fullPiece β δ k w), fullPiece β δ j w)) =
      P.map (fun w => (w.1, fullPiece β δ k w)) ⊗ₘ
        (ν.comap (fullCuts β δ j) (hc j)).prodMkRight (Slab N X)) ∧
    (∀ j, P.map (fun w => ((w.1, remainderPiece β δ w), fullPiece β δ j w)) =
      P.map (fun w => (w.1, remainderPiece β δ w)) ⊗ₘ
        (ν.comap (fullCuts β δ j) (hc j)).prodMkRight (Unit ⊕ Slab N X)) := by
  let μ := cutLaw G β δ
  let κ : Fin (slabCount β δ) → Kernel (Cuts N X β δ) (Slab N X) := fun i =>
    (conditionalKernel G hm (slabDuration β δ i)).comap (adjacentCuts β δ i)
      (by unfold adjacentCuts; fun_prop)
  have : ∀ i, IsMarkovKernel (κ i) := fun i =>
    ⟨fun c => slabLaw_probability G (slabDuration β δ i) (adjacentCuts β δ i c)⟩
  have hκ (j : Fin (fullCount β δ)) : κ (fullIndex β δ j) =
      (conditionalKernel G hm δ).comap (fullCuts β δ j) (hc j) := by
    have ht : slabDuration β δ (fullIndex β δ j) = δ := by
      simp [slabDuration, fullIndex]
    dsimp only [κ]
    rw [ht]
    rfl
  have hP : decomposedLaw G β δ = μ ⊗ₘ finiteKernelPi κ := by
    rw [hdis]
    convert bind_attach_eq_compProd μ (finiteKernelPi κ) using 1
    congr 1
    funext c
    rw [finiteKernelPi_apply]
    rfl
  have hfst : (μ ⊗ₘ finiteKernelPi κ).map Prod.fst = μ :=
    Measure.fst_compProd μ (finiteKernelPi κ)
  dsimp only
  rw [hP, hfst]
  refine ⟨?_, ?_, ?_⟩
  · intro j
    simpa only [fullPiece, hκ j] using
      compProd_single_projection μ κ (fullIndex β δ j)
  · intro j k hjk
    have hidx : fullIndex β δ j ≠ fullIndex β δ k := by
      intro heq
      exact hjk (Fin.ext (congrArg (fun i : Fin (slabCount β δ) => i.val) heq))
    simpa only [fullPiece, hκ j] using
      compProd_distinct_projection μ κ (fullIndex β δ j) (fullIndex β δ k) hidx
  · intro j
    by_cases hr : 0 < remainder β δ
    · let k : Fin (slabCount β δ) := ⟨fullCount β δ, by simp [slabCount, hr]⟩
      have hidx : fullIndex β δ j ≠ k := by
        intro heq
        have heqv := congrArg Fin.val heq
        exact (ne_of_lt j.isLt) heqv
      simpa only [remainderPiece, hr, dite_true, fullPiece, hκ j, k] using
        compProd_distinct_map_projection μ κ (fullIndex β δ j) k hidx
          (Sum.inr : Slab N X → Unit ⊕ Slab N X) measurable_inr
    · simpa only [remainderPiece, hr, dite_false, fullPiece, hκ j] using
        compProd_constant_projection μ κ (fullIndex β δ j)
          (Sum.inl () : Unit ⊕ Slab N X)

theorem pairFactorization_of_disintegration (hdis : ProductDisintegrationStatement) :
    PairFactorizationStatement := by
  constructor
  · intro N L a hs hm β δ hlt hc
    have := torus_cutLaw_sfinite N L a β δ
    exact pairFactorization_at _ hm β δ hc (hdis.1 N L a hs β δ hlt.le)
  · intro N L a Ω x₀ hs hm β δ hlt hc
    have := container_cutLaw_sfinite N L a Ω x₀ β δ
    exact pairFactorization_at _ hm β δ hc (hdis.2 N L a Ω x₀ hs β δ hlt.le)

theorem PairProjectionNodeStatement_holds : SFLean.Full.Slabs.PairProjectionNodeStatement := by
  intro _ _ hdis
  exact pairFactorization_of_disintegration hdis

end SFLean.Full.W.SLW035
