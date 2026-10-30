module

public import SFLean.Statements.Variance.FixesV2
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Proposition 5.6: the repaired one-slab variance bound

Source: `04-variance.tex:173–192`, Proposition 5.6 (`eq:var-one-slab`).
The three dependencies in N18V2 are explicit arguments. The cut space has
measurable singletons, as required by the repaired disintegration and comparison.
The comparison on each marked slab is summed on the unmarked decomposition law.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SFLean.Variance

/-- Positive gain and a finite divergence bound give a positive denominator
and the corresponding lower bound on a nonnegative conditional variance. -/
theorem one_slab_comparison_bound_v2 {g gain h v : ℝ} {d : ℝ≥0∞}
    (hg : 0 < g) (hgain : g ≤ gain) (hd : d ≤ ENNReal.ofReal h)
    (hv : 0 ≤ v) (hcomp : gain ^ 2 ≤ d.toReal * v) :
    0 < h ∧ g ^ 2 / h ≤ v := by
  have hsq : g ^ 2 ≤ gain ^ 2 := pow_le_pow_left₀ hg.le hgain 2
  have hbound : g ^ 2 ≤ d.toReal * v := hsq.trans hcomp
  have hh : 0 < h := by
    by_contra hnot
    have hd0 : d = 0 := le_antisymm
      (by simpa [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hnot)] using hd) bot_le
    rw [hd0, ENNReal.toReal_zero, zero_mul] at hbound
    exact (not_le_of_gt (sq_pos_of_pos hg)) hbound
  have hdreal : d.toReal ≤ h := by
    simpa [ENNReal.toReal_ofReal hh.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
  refine ⟨hh, (div_le_iff₀ hh).2 ?_⟩
  calc
    g ^ 2 ≤ d.toReal * v := hbound
    _ ≤ h * v := mul_le_mul_of_nonneg_right hdreal hv
    _ = v * h := mul_comm _ _

/-- N18V2, Proposition 5.6 (`eq:var-one-slab`): sum the slab comparisons and
transfer the total observable through the concatenation law. -/
theorem node_one_slab_v2 : NodeOneSlabStatementV2 := by
  intro htotal hmarked hcomparison Ω CSpace RSpace Cut D M Path
    _ _ _ _ _ _ _ _ _ _ _ n hn A hinputs Q g h hmove
  obtain ⟨hc, _, hpart3, _, hpart5⟩ := hinputs.2
  obtain ⟨_, hμδ, _, _, hmark, _, _, _, _, hCat, _, hO, _⟩ :=
    hinputs.1
  have : IsProbabilityMeasure A.μδ := hμδ
  have : IsMarkovKernel A.marking := hmark
  have : IsProbabilityMeasure (markedLaw A) := by
    unfold markedLaw
    infer_instance
  obtain ⟨_, _, _, hreduction⟩ := hmarked n hn A hinputs
  obtain ⟨hsregular, hsL2, hspairwise, _⟩ := hreduction hc
  let S := slabReduction A hc
  obtain ⟨hsumL2, hsumvariance⟩ := htotal S hsregular hsL2 hspairwise
  obtain ⟨hφL2, hφQ, hfinite, hcompare⟩ := hcomparison n hn A hinputs Q g h hmove
  obtain ⟨_, _, _, hg, hgain, hchi⟩ := hmove
  have hnonneg (j : Fin n) :
      0 ≤ expCondVar (A.Pbar.map A.C) (S.ν j) (S.O j) :=
    integral_nonneg fun c => integral_nonneg fun s => sq_nonneg _
  have hpiece (j : Fin n) :
      0 < h ∧ g ^ 2 / h ≤ expCondVar (A.Pbar.map A.C) (S.ν j) (S.O j) :=
    one_slab_comparison_bound_v2 hg hgain hchi (hnonneg j) (hcompare hc j)
  have hh : 0 < h := (hpiece ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩).1
  have hadd : (fun ω => A.O (A.Cat ω)) =ᵐ[A.Pbar] slabObservable S := hpart5.1
  have hcompL2 : MemLp (A.O ∘ A.Cat) 2 A.Pbar := hsumL2.ae_eq hadd.symm
  have hOL2 : MemLp A.O 2 A.μ := by
    rw [← hpart3]
    exact (memLp_map_measure_iff hO.aestronglyMeasurable hCat.aemeasurable).2 hcompL2
  have hvariance : variance (slabObservable S) A.Pbar = variance A.O A.μ := by
    calc
      variance (slabObservable S) A.Pbar = variance (A.O ∘ A.Cat) A.Pbar :=
        variance_congr hadd.symm
      _ = variance A.O (A.Pbar.map A.Cat) :=
        (variance_map hO.aemeasurable hCat.aemeasurable).symm
      _ = variance A.O A.μ := by rw [hpart3]
  refine ⟨hOL2, hφL2.integrable (by norm_num), hφQ, hh, ?_⟩
  calc
    (n : ℝ) * g ^ 2 / h = ∑ _j : Fin n, g ^ 2 / h := by simp [mul_div_assoc]
    _ ≤ ∑ j, expCondVar (A.Pbar.map A.C) (S.ν j) (S.O j) :=
      Finset.sum_le_sum fun j _ => (hpiece j).2
    _ ≤ variance (slabObservable S) A.Pbar := hsumvariance
    _ = variance A.O A.μ := hvariance

end SFLean.Variance
