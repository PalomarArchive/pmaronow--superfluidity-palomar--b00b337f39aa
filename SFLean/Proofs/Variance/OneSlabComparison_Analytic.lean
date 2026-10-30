module

public import SFLean.Statements.Variance.Nodes
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

/-! Analytic helpers for the cut-fibre proof of Proposition 5.6. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance

lemma comparison_density_memLp {X : Type} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] (hac : ν ≪ μ)
    (hfin : chiSq ν μ < ∞) : MemLp (fun x => (ν.rnDeriv μ x).toReal) 2 μ := by
  have hm := (Measure.measurable_rnDeriv ν μ).ennreal_toReal
  have hs : Integrable (fun x => ((ν.rnDeriv μ x).toReal - 1) ^ 2) μ := by
    refine ⟨(hm.sub measurable_const).pow_const 2 |>.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg _)]
    simpa [chiSq, hac] using hfin
  have hL := (memLp_two_iff_integrable_sq
    ((hm.sub measurable_const).aestronglyMeasurable)).2 hs
  simpa using hL.add (memLp_const (1 : ℝ))

/-- A single piece on the joint law of a cut and a full marked state. -/
def comparisonSlab {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure Y) (κ : Kernel Y X) (f : X → ℝ) :
    SlabData (Y × X) Y Unit 1 (fun _ => X) where
  P := ρ ⊗ₘ κ
  C := Prod.fst
  S _ := Prod.snd
  R _ := ()
  ν _ := κ
  O _ z := f z.2
  OR _ := 0

lemma comparisonSlab_regular {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (κ : Kernel Y X) [IsMarkovKernel κ]
    (f : X → ℝ) (hf : Measurable f) : SlabRegular (comparisonSlab ρ κ f) := by
  unfold SlabRegular comparisonSlab
  dsimp only
  refine ⟨inferInstance, measurable_fst, fun _ => measurable_snd, measurable_const,
    fun _ => inferInstance, ?_, fun _ => hf.comp measurable_snd, measurable_const⟩
  intro j
  change (ρ ⊗ₘ κ).map (fun z => (z.1, z.2)) = (ρ ⊗ₘ κ).map Prod.fst ⊗ₘ κ
  rw [show (fun z : Y × X => (z.1, z.2)) = id from rfl, Measure.map_id]
  rw [← Measure.fst, Measure.fst_compProd]

lemma comparisonSlab_l2 {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (κ : Kernel Y X) [IsMarkovKernel κ]
    (f : X → ℝ) (hf : MemLp f 2 (κ ∘ₘ ρ)) :
    SlabL2 (comparisonSlab ρ κ f) := by
  constructor
  · intro j
    exact hf.comp_measurePreserving ⟨measurable_snd, Measure.snd_compProd ρ κ⟩
  · change MemLp (fun _ : Y × X => (0 : ℝ)) 2 (ρ ⊗ₘ κ)
    exact memLp_const 0

lemma comparison_integral_comp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure Y) [SFinite ρ] (κ : Kernel Y X) [IsSFiniteKernel κ]
    (f : X → ℝ) (hf : Integrable f (κ ∘ₘ ρ)) :
    Integrable (fun y => ∫ x, f x ∂(κ y)) ρ ∧
    (∫ x, f x ∂(κ ∘ₘ ρ)) = ∫ y, ∫ x, f x ∂(κ y) ∂ρ := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  exact ⟨hf.integral_comp, Kernel.integral_comp hf⟩

lemma comparison_fiber_hcr {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (hGain : GeneralGainStatement) (hHcr : PieceHcrStatement)
    (μ : Measure X) [IsProbabilityMeasure μ] (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (κ : Kernel Y X) [IsMarkovKernel κ] (hκ : κ ∘ₘ ρ = μ)
    (Q : Kernel X X) [IsMarkovKernel Q] (f : X → ℝ) (hfm : Measurable f)
    (hf : MemLp f 2 μ) (hac : Q ∘ₘ μ ≪ μ) (hfin : chiSq (Q ∘ₘ μ) μ < ∞)
    (hdens : ∀ᵐ y ∂ρ, Q ∘ₘ κ y =
      (κ y).withDensity ((Q ∘ₘ μ).rnDeriv μ)) :
    Integrable f (Q ∘ₘ μ) ∧
    meanGain μ Q f ^ 2 ≤ (chiSq (Q ∘ₘ μ) μ).toReal *
      expCondVar ρ κ (fun z => f z.2) := by
  let L := (Q ∘ₘ μ).rnDeriv μ
  have hLm : Measurable L := Measure.measurable_rnDeriv _ _
  have hgi := hGain μ Q f hac hf (comparison_density_memLp μ (Q ∘ₘ μ) hac hfin)
  refine ⟨hgi.2.1, ?_⟩
  let T := comparisonSlab ρ κ f
  let B : SlabMoves T :=
    { Q := fun _ => Q.comap Prod.snd measurable_snd
      L := fun _ _ => L }
  have hfst : (ρ ⊗ₘ κ).map Prod.fst = ρ := Measure.fst_compProd ρ κ
  have hdiv : hDiv (T.P.map T.C) κ (fun _ => L) = chiSq (Q ∘ₘ μ) μ := by
    change (∫⁻ y, ∫⁻ x, ENNReal.ofReal (((L x).toReal - 1) ^ 2) ∂(κ y)
      ∂((ρ ⊗ₘ κ).map Prod.fst)) = _
    rw [hfst]
    calc
      _ = ∫⁻ x, ENNReal.ofReal (((L x).toReal - 1) ^ 2) ∂(κ ∘ₘ ρ) :=
        (Measure.lintegral_bind κ.aemeasurable
          ((hLm.ennreal_toReal.sub measurable_const).pow_const 2).ennreal_ofReal.aemeasurable).symm
      _ = chiSq (Q ∘ₘ μ) μ := by rw [hκ]; simp [chiSq, hac, L]
  have hB : SlabMovesRegular T B := by
    intro j
    refine ⟨?_, hLm.comp measurable_snd, ?_, ?_⟩
    · change IsMarkovKernel (Q.comap Prod.snd measurable_snd)
      infer_instance
    · change ∀ᵐ y ∂((ρ ⊗ₘ κ).map Prod.fst),
        (Q.comap Prod.snd measurable_snd).sectR y ∘ₘ κ y = (κ y).withDensity L
      rw [hfst]
      have hs : ∀ y : Y, (B.Q j).sectR y = Q := by
        intro y
        ext x s hs
        rfl
      change ∀ᵐ y ∂ρ, (B.Q j).sectR y ∘ₘ κ y = (κ y).withDensity L
      simpa only [hs] using hdens
    · exact hdiv ▸ hfin
  have ht := hHcr T (comparisonSlab_regular ρ κ f hfm)
    (comparisonSlab_l2 ρ κ f (by rwa [hκ])) B hB (0 : Fin 1)
  have hmp : MeasurePreserving Prod.snd (ρ ⊗ₘ κ) μ :=
    ⟨measurable_snd, (Measure.snd_compProd ρ κ).trans hκ⟩
  have hif := (comparison_integral_comp μ Q f hgi.2.1).1
  have heq := (comparison_integral_comp μ Q f hgi.2.1).2
  have hpg : pieceGain T.P T.C (T.S (0 : Fin 1)) (T.O 0) (B.Q 0) =
      meanGain μ Q f := by
    change (∫ z, (∫ x, f x ∂(Q z.2)) - f z.2 ∂(ρ ⊗ₘ κ)) = _
    have hi₁ : Integrable (fun z : Y × X => ∫ x, f x ∂(Q z.2)) (ρ ⊗ₘ κ) := by
      simpa only [Function.comp_def] using hmp.integrable_comp_of_integrable hif
    have hi₂ : Integrable (fun z : Y × X => f z.2) (ρ ⊗ₘ κ) := by
      simpa only [Function.comp_def] using hmp.integrable_comp_of_integrable hgi.1
    rw [integral_sub hi₁ hi₂]
    have hi (v : X → ℝ) (hv : Integrable v μ) :
        (∫ z, v z.2 ∂(ρ ⊗ₘ κ)) = ∫ x, v x ∂μ := by
      calc
        _ = ∫ x, v x ∂((ρ ⊗ₘ κ).map Prod.snd) :=
          (integral_map measurable_snd.aemeasurable
            (by rw [hmp.map_eq]; exact hv.aestronglyMeasurable)).symm
        _ = _ := by rw [hmp.map_eq]
    rw [hi _ hif, hi _ hgi.1]
    exact congrArg (fun a => a - ∫ x, f x ∂μ) heq.symm
  have hh := ht.2.2.2
  rw [hpg] at hh
  change meanGain μ Q f ^ 2 ≤ (hDiv (T.P.map T.C) κ (fun _ => L)).toReal *
    expCondVar ((ρ ⊗ₘ κ).map Prod.fst) κ (fun z => f z.2) at hh
  rwa [hdiv, hfst] at hh

end SFLean.Variance
