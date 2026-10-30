module

public import SFLean.W.ARW051.Symmetry

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.ARW051

open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem noise3Law_probability : IsProbabilityMeasure noise3Law := by
  have : IsProbabilityMeasure noiseLaw := by
    unfold noiseLaw
    infer_instance
  unfold noise3Law
  infer_instance

theorem headCoordinates_measurable (m : ℕ) : Measurable (headCoordinates m) := by
  unfold headCoordinates
  fun_prop

theorem detailCoordinates_measurable (m : ℕ) : Measurable (detailCoordinates m) := by
  unfold detailCoordinates coefficient
  fun_prop

theorem IncrementHeadOrthogonalityStatement_holds :
    SFLean.Full.Area.IncrementHeadOrthogonalityStatement := by
  intro hmom hchord hblocks hcoarse hgrid hinc hmid hseries hid m g hg hgp i
  have hLp := (hmom hblocks hcoarse hgrid hinc hmid hseries hid hchord m).1
  have hint := (hLp.eval_piLp i).integrable_mul hgp
  refine ⟨hint, ?_⟩
  obtain ⟨F, hF, hFae⟩ := hcoarse hgrid hseries m
  let f : (Head m → ℝ) × (Fin (2^m) → R3) → ℝ :=
    fun p => blockIncrement m F p i * g p.1
  have hf : Measurable f := by
    apply Measurable.mul
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable).comp
        (blockIncrement_measurable m F hF)
    · exact hg.comp measurable_fst
  have heq : (fun ξ => areaIncrement m 0 (seriesPath ξ) i *
      g (headCoordinates m ξ)) =ᵐ[noise3Law]
      (fun ξ => f (headCoordinates m ξ, detailCoordinates m ξ)) := by
    filter_upwards [hinc hmid hseries hid, hFae] with ξ hI hC
    change areaIncrement m 0 (seriesPath ξ) i * g (headCoordinates m ξ) =
      ((amplitude m / 2) • ∑ k : Fin (2^m),
        cross3 (coefficient ξ (.inr ⟨m, k⟩)) (F (headCoordinates m ξ) k)) i *
        g (headCoordinates m ξ)
    rw [hI.2 m, hC]
  have hp := (headCoordinates_measurable m).prodMk (detailCoordinates_measurable m)
  have := noise3Law_probability
  have hfi : Integrable f ((noise3Law.map (headCoordinates m)).prod (detailLaw m)) := by
    rw [← hblocks m]
    exact (integrable_map_measure hf.aestronglyMeasurable hp.aemeasurable).2
      (hint.congr heq)
  calc
    (∫ ξ, areaIncrement m 0 (seriesPath ξ) i * g (headCoordinates m ξ) ∂noise3Law) =
        ∫ ξ, f (headCoordinates m ξ, detailCoordinates m ξ) ∂noise3Law :=
      integral_congr_ae heq
    _ = ∫ p, f p ∂noise3Law.map
        (fun ξ => (headCoordinates m ξ, detailCoordinates m ξ)) :=
      (integral_map hp.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ p, f p ∂(noise3Law.map (headCoordinates m)).prod (detailLaw m) := by
      rw [hblocks m]
    _ = 0 := by
      apply integral_odd_detail (noise3Law.map (headCoordinates m)) m f hfi
      intro h d
      dsimp [f]
      rw [blockIncrement_odd]
      simp only [PiLp.neg_apply, neg_mul]

end SFLean.Full.W.ARW051
