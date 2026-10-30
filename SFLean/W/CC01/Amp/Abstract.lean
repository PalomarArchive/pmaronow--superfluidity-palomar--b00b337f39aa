module

public import SFLean.Proofs.Variance.Final
public import SFLean.Proofs.Variance.PieceGain
public import SFLean.Proofs.Variance.OneSlabComparison_Moments

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SFLean.Full.W.CC01.Amp
open SFLean.Variance

variable {Ω C R K D M P : Type} [MeasurableSpace Ω] [MeasurableSpace C]
  [MeasurableSpace R] [MeasurableSpace K] [MeasurableSpace D]
  [MeasurableSpace M] [MeasurableSpace P] {n : ℕ}

def cutMean (A : OneSlabData Ω C R K D M P n) (c : K × K) : ℝ :=
  ∫ d, A.φ (c, d) ∂A.νδ c

def slabEnergy (A : OneSlabData Ω C R K D M P n) : ℝ :=
  ∫ z, (A.φ z - cutMean A z.1)^2 ∂A.μδ

theorem measurable_cutMean (A : OneSlabData Ω C R K D M P n)
    (hI : OneSlabInputs A) : Measurable (cutMean A) := by
  have : IsMarkovKernel A.νδ := hI.1.2.2.2.1
  exact hI.1.2.2.2.2.2.2.2.2.2.2.1.stronglyMeasurable.integral_kernel_prod_right'.measurable

/-- The optimal cut predictor is square integrable on the common slab law. -/
theorem cutMean_memLp (hn : 1 ≤ n) (A : OneSlabData Ω C R K D M P n)
    (hI : OneSlabInputs A) : MemLp (fun z => cutMean A z.1) 2 A.μδ := by
  have : IsProbabilityMeasure A.μδ := hI.1.2.1
  have : IsMarkovKernel A.νδ := hI.1.2.2.2.1
  have hlaw := marked_v2_unmarked_law hn A hI
  have hφ := one_slab_unmarked_memLp A hI (⟨0, by omega⟩ : Fin n)
  rw [hlaw] at hφ ⊢
  exact piece_mean_memLp node_cauchy_schwarz _ _ A.φ
    hI.1.2.2.2.2.2.2.2.2.2.2.1 hφ

/-- The conditional energy has the ordinary squared-residual expression. -/
theorem slabEnergy_eq (hn : 1 ≤ n) (A : OneSlabData Ω C R K D M P n)
    (hI : OneSlabInputs A) :
    slabEnergy A = expCondVar (A.μδ.map Prod.fst) A.νδ A.φ := by
  have : IsProbabilityMeasure A.μδ := hI.1.2.1
  have : IsMarkovKernel A.νδ := hI.1.2.2.2.1
  have hφ := one_slab_unmarked_memLp A hI (⟨0, by omega⟩ : Fin n)
  have hsq := (hφ.sub (cutMean_memLp hn A hI)).integrable_sq
  unfold slabEnergy
  conv_lhs => rw [marked_v2_unmarked_law hn A hI]
  rw [marked_v2_unmarked_law hn A hI] at hsq
  exact Measure.integral_compProd hsq

/-- The same conditional energy is contributed by every full slab. -/
theorem slabEnergy_eq_piece (hn : 1 ≤ n) (A : OneSlabData Ω C R K D M P n)
    (hI : OneSlabInputs A) (hc : ∀ j, Measurable (A.cutPair j)) (j : Fin n) :
    slabEnergy A = expCondVar (A.Pbar.map A.C) ((slabReduction A hc).ν j)
      ((slabReduction A hc).O j) := by
  have hm := marked_v2_cut_marginal A hI j
  have : IsMarkovKernel A.νδ := hI.1.2.2.2.1
  have hφ : Measurable A.φ := hI.1.2.2.2.2.2.2.2.2.2.2.1
  let V : K × K → ℝ := fun c => ∫ d, (A.φ (c,d) - cutMean A c)^2 ∂A.νδ c
  have hV : Measurable V :=
    ((hφ.sub ((measurable_cutMean A hI).comp measurable_fst)).pow_const 2).stronglyMeasurable.integral_kernel_prod_right'.measurable
  rw [slabEnergy_eq hn A hI]
  change (∫ c, V c ∂A.μδ.map Prod.fst) = _
  rw [← hm]
  change (∫ c, V c ∂A.Pbar.map (A.cutPair j ∘ A.C)) = _
  rw [← Measure.map_map (hc j) hI.1.2.2.2.2.2.1,
    integral_map (hc j).aemeasurable hV.aestronglyMeasurable]
  rfl

/-- Amplification needs no move, gain, or divergence estimate. -/
theorem amplify_energy (hn : 1 ≤ n) (A : OneSlabData Ω C R K D M P n)
    (hI : OneSlabInputs A) :
    MemLp A.O 2 A.μ ∧ (n : ℝ) * slabEnergy A ≤ variance A.O A.μ := by
  classical
  obtain ⟨hc, _, hcat, _, h5⟩ := hI.2
  obtain ⟨hr, hL2, hp⟩ := marked_v2_slab_reduction A hI hc
  let S := slabReduction A hc
  have hMom : ConditionalMomentsStatement := node_conditional_moments node_integral_comp
  obtain ⟨hsum, hv⟩ := node_total_variance hMom
    (node_conditional_orthogonality hMom) S hr hL2 hp
  have hadd : (fun w => A.O (A.Cat w)) =ᵐ[A.Pbar] slabObservable S := h5.1
  have hO : Measurable A.O := hI.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hCat : Measurable A.Cat := hI.1.2.2.2.2.2.2.2.2.2.1
  have hOL2 : MemLp A.O 2 A.μ := by
    rw [← hcat]
    exact (memLp_map_measure_iff hO.aestronglyMeasurable hCat.aemeasurable).2
      (hsum.ae_eq hadd.symm)
  have hvar : variance (slabObservable S) A.Pbar = variance A.O A.μ := by
    calc
      _ = variance (A.O ∘ A.Cat) A.Pbar := variance_congr hadd.symm
      _ = variance A.O (A.Pbar.map A.Cat) :=
        (variance_map hO.aemeasurable hCat.aemeasurable).symm
      _ = variance A.O A.μ := by rw [hcat]
  refine ⟨hOL2, ?_⟩
  calc
    (n : ℝ) * slabEnergy A = ∑ _j : Fin n, slabEnergy A := by simp
    _ = ∑ j, expCondVar (A.Pbar.map A.C) (S.ν j) (S.O j) :=
      Finset.sum_congr rfl (fun j _ => slabEnergy_eq_piece hn A hI hc j)
    _ ≤ variance (slabObservable S) A.Pbar := hv
    _ = variance A.O A.μ := hvar

end SFLean.Full.W.CC01.Amp
