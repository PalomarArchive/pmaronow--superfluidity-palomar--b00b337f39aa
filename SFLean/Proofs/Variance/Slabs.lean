module

public import SFLean.Statements.Variance.Nodes
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

/-!
# Integrated slab variance bounds

Source: `04-variance.tex:122–157`, Lemma 5.5 (`lem:var-slabs`), `eq:var-slabs`.
The four dependencies of N14 remain explicit. All integrations use the stated laws.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SFLean.Variance

/-- Cauchy–Schwarz on the joint cut/piece law gives integrated HCR. -/
theorem piece_hcr_of_moments (hCS : NodeCauchySchwarzStatement)
    (hMoments : ConditionalMomentsStatement) (hGain : PieceGainIdentityStatement) :
    PieceHcrStatement := by
  intro Ω CSpace RSpace _ _ _ m E _ A hreg hL2 B hmove j
  have : IsProbabilityMeasure A.P := hreg.1
  have : IsMarkovKernel (A.ν j) := hreg.2.2.2.2.1 j
  have hC : Measurable A.C := hreg.2.1
  have hS : Measurable (A.S j) := hreg.2.2.1 j
  have hO : Measurable (A.O j) := hreg.2.2.2.2.2.2.1 j
  have hlaw := hreg.2.2.2.2.2.1 j
  let f : CSpace × E j → ℝ :=
    fun z => A.O j z - conditionalMean (A.ν j) (A.O j) z.1
  let g : CSpace × E j → ℝ := fun z => (B.L j z.1 z.2).toReal - 1
  have hmean : Measurable (conditionalMean (A.ν j) (A.O j)) :=
    hO.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hf : Measurable f := hO.sub (hmean.comp measurable_fst)
  have hfLp : MemLp f 2 (A.P.map A.C ⊗ₘ A.ν j) := by
    rw [← hlaw]
    exact (memLp_map_measure_iff hf.aestronglyMeasurable
      (hC.prodMk hS).aemeasurable).mpr (((hMoments A hreg hL2).2.2 j).2.1)
  obtain ⟨hnorm, hgLp, hinner, houter, hprod, hidentity⟩ :=
    hGain A hreg hL2 B hmove j
  have hCSdata := hCS (A.P.map A.C ⊗ₘ A.ν j) f g hfLp hgLp
  have hvariance : (∫ z, f z ^ 2 ∂(A.P.map A.C ⊗ₘ A.ν j)) =
      expCondVar (A.P.map A.C) (A.ν j) (A.O j) :=
    Measure.integral_compProd hCSdata.2.1
  have hg : Measurable g := (hmove j).2.1.ennreal_toReal.sub measurable_const
  have hdiv : (∫ z, g z ^ 2 ∂(A.P.map A.C ⊗ₘ A.ν j)) =
      (hDiv (A.P.map A.C) (A.ν j) (B.L j)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun z => sq_nonneg (g z))
      hCSdata.2.2.1.aestronglyMeasurable]
    rw [Measure.lintegral_compProd (hg.pow_const 2).ennreal_ofReal]
    rfl
  have hbound : (pieceGain A.P A.C (A.S j) (A.O j) (B.Q j)) ^ 2 ≤
      (hDiv (A.P.map A.C) (A.ν j) (B.L j)).toReal *
        expCondVar (A.P.map A.C) (A.ν j) (A.O j) := by
    rw [hidentity]
    simpa only [hvariance, hdiv, mul_comm] using hCSdata.2.2.2
  refine ⟨hinner, houter, ?_, hbound⟩
  intro hz
  apply sq_eq_zero_iff.mp
  exact le_antisymm (by simpa only [hz, ENNReal.toReal_zero, zero_mul] using hbound)
    (sq_nonneg _)

/-- Sum the one-piece bounds, including vanishing divergence and empty families. -/
theorem slabs_core_of_piece_hcr (hTotal : TotalVarianceStatement)
    (hPiece : PieceHcrStatement) : LemVarSlabsCoreStatement := by
  intro Ω CSpace RSpace _ _ _ m E _ A hreg hL2 hind B hmove
  obtain ⟨hOLp, htotal⟩ := hTotal A hreg hL2 hind
  have hp := hPiece A hreg hL2 B hmove
  have hvnonneg (j : Fin m) : 0 ≤ expCondVar (A.P.map A.C) (A.ν j) (A.O j) := by
    exact integral_nonneg fun c => integral_nonneg fun s => sq_nonneg _
  have hquotient (j : Fin m) :
      (pieceGain A.P A.C (A.S j) (A.O j) (B.Q j)) ^ 2 /
          (hDiv (A.P.map A.C) (A.ν j) (B.L j)).toReal ≤
        expCondVar (A.P.map A.C) (A.ν j) (A.O j) := by
    by_cases hz : hDiv (A.P.map A.C) (A.ν j) (B.L j) = 0
    · simpa only [hz, ENNReal.toReal_zero, div_zero] using hvnonneg j
    · have hdpos := ENNReal.toReal_pos hz (ne_of_lt (hmove j).2.2.2)
      exact (div_le_iff₀ hdpos).mpr (by simpa only [mul_comm] using (hp j).2.2.2)
  refine ⟨hOLp, (fun j => ⟨(hp j).1, (hp j).2.1, (hp j).2.2.1⟩), htotal,
    Finset.sum_le_sum (fun j _ => hquotient j), ?_⟩
  intro g h hg hgain hdiv
  by_cases hm : m = 0
  · subst m
    simp
  have hh : 0 < h := by
    by_contra hnot
    let j : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    have hz : hDiv (A.P.map A.C) (A.ν j) (B.L j) = 0 := by
      apply le_antisymm
      · simpa only [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hnot)] using hdiv j
      · exact bot_le
    have hgainzero := (hp j).2.2.1 hz
    have := hgain j
    rw [hgainzero] at this
    exact (not_le_of_gt hg) this
  have hterm (j : Fin m) : g ^ 2 / h ≤
      expCondVar (A.P.map A.C) (A.ν j) (A.O j) := by
    apply (div_le_iff₀ hh).mpr
    calc
      g ^ 2 ≤ (pieceGain A.P A.C (A.S j) (A.O j) (B.Q j)) ^ 2 :=
        pow_le_pow_left₀ hg.le (hgain j) 2
      _ ≤ (hDiv (A.P.map A.C) (A.ν j) (B.L j)).toReal *
          expCondVar (A.P.map A.C) (A.ν j) (A.O j) := (hp j).2.2.2
      _ ≤ h * expCondVar (A.P.map A.C) (A.ν j) (A.O j) :=
        mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hh.le (hdiv j))
          (hvnonneg j)
      _ = expCondVar (A.P.map A.C) (A.ν j) (A.O j) * h := mul_comm _ _
  calc
    (m : ℝ) * g ^ 2 / h = ∑ _j : Fin m, g ^ 2 / h := by simp [mul_div_assoc]
    _ ≤ ∑ j, expCondVar (A.P.map A.C) (A.ν j) (A.O j) :=
      Finset.sum_le_sum fun j _ => hterm j
    _ ≤ variance (slabObservable A) A.P := htotal

/-- N14: the integrated one-piece inequality and the full slab variance core. -/
theorem node_slabs : NodeSlabsStatement := by
  intro hCS hMoments hTotal hGain
  have hPiece : PieceHcrStatement := piece_hcr_of_moments hCS hMoments hGain
  exact ⟨hPiece, slabs_core_of_piece_hcr hTotal hPiece⟩

end SFLean.Variance
