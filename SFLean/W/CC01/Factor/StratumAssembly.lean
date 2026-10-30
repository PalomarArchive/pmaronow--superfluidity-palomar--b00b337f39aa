module

public import SFLean.Full.Contrib.CC01.Factor.FrozenStrata
public import SFLean.W.CC01.Factor.Rectangles

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.CC01.Factor
open SFLean.Full.NCRI SFLean.Full.NCRI.Local
open SFLean.Full.W.CC01.Dens (finiteClass)
open SFLean.Full.Contrib.CC01.Factor

/-- The literal normalization distributes over the original permutation sum. -/
theorem ordinarySlab_eq_sum_permutations (p : Parameters) :
    ordinarySlab p = Measure.sum (permutationSlab p) := by
  change _ • Measure.sum (fun π : Equiv.Perm (Row p) =>
    ((SFLean.Full.Defs.Paths.configurationLebesgue p.N).prod (SFLean.Full.Defs.Paths.configurationLebesgue p.N)).bind
      (slabComponent p π)) =
    Measure.sum (fun π => _ •
      ((SFLean.Full.Defs.Paths.configurationLebesgue p.N).prod (SFLean.Full.Defs.Paths.configurationLebesgue p.N)).bind
        (slabComponent p π))
  rw [Measure.sum_fintype, Measure.sum_fintype, Finset.smul_sum]

/-- Test-integral formula for a fixed allocation atom and a full permutation. -/
theorem lintegral_allocationComponent (p : Parameters) (L : Allocation p)
    (π : Equiv.Perm (Row p)) (f : Marked p → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂allocationComponent p L π) =
      ∫⁻ s, f (s, L) * allocationWeight p s L ∂(permutationSlab p π) := by
  have hpair : Measurable (fun s : SlabSample p => (s, L)) :=
    measurable_id.prodMk measurable_const
  have hfun : Measurable (fun s : SlabSample p => f (s, L)) := hf.comp hpair
  rw [allocationComponent, lintegral_map hf hpair,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_allocationWeight p L) hfun]
  exact lintegral_congr fun s => mul_comm _ _

/-- Allocation atoms and permutation components exhaust the actual marked law. -/
theorem lintegral_markedSlab_components (p : Parameters)
    (f : Marked p → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂markedSlab p) =
      ∑' L : Allocation p, ∑ π : Equiv.Perm (Row p),
        ∫⁻ z, f z ∂allocationComponent p L π := by
  letI := SFLean.Full.W.LNX041.labelList_countable p
  have hm (L : Allocation p) : Measurable
      (fun s : SlabSample p => f (s, L) * allocationWeight p s L) :=
    (hf.comp (measurable_id.prodMk measurable_const)).mul (measurable_allocationWeight p L)
  calc
    _ = ∫⁻ s, ∫⁻ L, f (s, L) ∂(allocationLaw p s) ∂(ordinarySlab p) := by
      rw [markedSlab, Measure.lintegral_bind
        (SFLean.Full.W.LNX034.markedKernel_measurable p).aemeasurable hf.aemeasurable]
      exact lintegral_congr fun s => lintegral_map hf measurable_prodMk_left
    _ = ∫⁻ s, ∑' L : Allocation p, f (s, L) * allocationWeight p s L ∂ordinarySlab p := by
      simp_rw [lintegral_allocationLaw]
    _ = ∑' L : Allocation p, ∫⁻ s, f (s, L) * allocationWeight p s L ∂ordinarySlab p :=
      lintegral_tsum fun L => (hm L).aemeasurable
    _ = _ := by
      apply tsum_congr
      intro L
      rw [ordinarySlab_eq_sum_permutations, lintegral_sum_measure, tsum_fintype]
      exact Finset.sum_congr rfl fun π _ => (lintegral_allocationComponent p L π f hf).symm

/-- The inverse class cardinality prevents repeated counting of a frozen injection. -/
theorem markedSlab_eq_sum_frozenStrata (p : Parameters) :
    markedSlab p = Measure.sum (fun L : Allocation p =>
      Measure.sum (frozenStratum p L)) := by
  letI := SFLean.Full.W.LNX041.labelList_countable p
  ext V hV
  have htest := lintegral_markedSlab_components p (V.indicator 1)
    (measurable_const.indicator hV)
  simp only [lintegral_indicator_one hV] at htest
  calc
    markedSlab p V = ∑' L : Allocation p, ∑ π, allocationComponent p L π V := htest
    _ = ∑' L : Allocation p, ∑ σ, frozenStratum p L σ V := by
      apply tsum_congr
      intro L
      simp only [frozenStratum, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
      exact (frozen_permutation_average p L (fun π => allocationComponent p L π V)).symm
    _ = _ := by
      rw [Measure.sum_apply _ hV]
      apply tsum_congr
      intro L
      rw [Measure.sum_apply _ hV, tsum_fintype]

/-- Summing the fixed-list, fixed-frozen-assignment leaves supplies the global reference. -/
theorem exposureRectangles_of_frozenStrata
    (hstrata : FrozenStratumRectanglesStatement) : ExposureRectanglesStatement := by
  intro p hs
  letI := SFLean.Full.W.LNX041.labelList_countable p
  have hlocal := hstrata p hs
  choose ν hν using hlocal
  refine ⟨Measure.sum (fun L => Measure.sum (ν L)), ?_⟩
  intro U hU V hV
  have hB : MeasurableSet ((expose p ⁻¹' U) ∩ V) := (SFLean.Full.W.LNX035.measurable_expose p hU).inter hV
  have hrhs : (∫⁻ E in U, matchingRaw p E V
      ∂(Measure.sum (fun L : Allocation p => Measure.sum (ν L)))) =
      ∑' L : Allocation p, ∑' σ : Equiv.Perm (Row p),
        ∫⁻ E in U, matchingRaw p E V ∂(ν L σ) := by
    rw [Measure.restrict_sum _ hU, lintegral_sum_measure]
    apply tsum_congr
    intro L
    rw [Measure.restrict_sum _ hU, lintegral_sum_measure]
  rw [markedSlab_eq_sum_frozenStrata, Measure.sum_apply _ hB, hrhs]
  apply tsum_congr
  intro L
  rw [Measure.sum_apply _ hB]
  exact tsum_congr fun σ => hν L σ U hU V hV

theorem referenceFactorization_of_frozenStrata
    (hstrata : SFLean.Full.Contrib.CC01.Factor.FrozenStratumRectanglesStatement) :
    SFLean.Full.NCRI.Local.ReferenceFactorizationStatement := by
  intro p hs
  obtain ⟨ν, hν⟩ := exposureRectangles_of_frozenStrata hstrata p hs
  exact ⟨ν, referenceFactorization_at_of_rectangles p hs ν hν⟩

end SFLean.Full.W.CC01.Factor
