module

public import SFLean.Full.Contrib.CCAL.Global

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CCAL61
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL

theorem gridCell_measurable (l : ℝ) (v : Site) : MeasurableSet (gridCell l v) := by
  simp only [gridCell, ofPred_forall]
  exact MeasurableSet.iInter fun c =>
    (measurableSet_le measurable_const (measurable_pi_apply c)).inter
      (measurableSet_lt (measurable_pi_apply c) measurable_const)

theorem gridIndex_eq_of_mem {l : ℝ} (hl : 0 < l) {v : Site} {x : Point}
    (hx : x ∈ gridCell l v) : gridIndex l x = v := by
  funext c
  apply Int.floor_eq_iff.mpr
  exact ⟨(le_div_iff₀ hl).2 (hx c).1, (div_lt_iff₀ hl).2 (hx c).2⟩

theorem gridCell_inter_pairwiseDisjoint (U : Set Point) {l : ℝ} (hl : 0 < l) :
    Pairwise (fun v w : Site => Disjoint (gridCell l v ∩ U) (gridCell l w ∩ U)) := by
  intro v w hvw
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hvw ((gridIndex_eq_of_mem hl hx.1).symm.trans (gridIndex_eq_of_mem hl hy.1))

theorem denseCells_finite {U : Set Point} (hU : IsOpen U)
    (hfinite : euclideanLaw U ≠ ⊤) {l : ℝ} (hl : 0 < l) :
    (denseCells U l).Finite := by
  have hthreshold : 0 < l ^ 3 / 2 := div_pos (pow_pos hl 3) (by norm_num)
  have hf := Measure.finite_const_le_meas_of_disjoint_iUnion euclideanLaw
    (ENNReal.ofReal_pos.mpr hthreshold)
    (fun v : Site => (gridCell_measurable l v).inter hU.measurableSet)
    (gridCell_inter_pairwiseDisjoint U hl)
    (ne_top_of_le_ne_top hfinite (measure_mono (iUnion_subset fun _ => inter_subset_right)))
  apply hf.subset
  intro v hv
  exact (ENNReal.ofReal_le_ofReal (le_of_lt hv)).trans ENNReal.ofReal_toReal_le

theorem denseCells_finset_bound {U : Set Point} (hU : IsOpen U)
    (hfinite : euclideanLaw U ≠ ⊤) {l : ℝ} (hl : 0 < l)
    (s : Finset Site) (hs : ∀ v ∈ s, v ∈ denseCells U l) :
    (s.card : ℝ) ≤ 2 * (euclideanLaw U).toReal / l ^ 3 := by
  have hsum : (s.card : ℝ) * (l ^ 3 / 2) ≤ (euclideanLaw U).toReal := by
    calc
      (s.card : ℝ) * (l ^ 3 / 2) = ∑ _v ∈ s, l ^ 3 / 2 := by simp
      _ ≤ ∑ v ∈ s, (euclideanLaw (gridCell l v ∩ U)).toReal :=
        Finset.sum_le_sum fun v hv => le_of_lt (hs v hv)
      _ = (euclideanLaw (⋃ v ∈ s, gridCell l v ∩ U)).toReal := by
        exact (measureReal_biUnion_finset
          (fun v _ w _ hvw => gridCell_inter_pairwiseDisjoint U hl hvw)
          (fun v _ => (gridCell_measurable l v).inter hU.measurableSet)
          (fun _ _ => ne_top_of_le_ne_top hfinite (measure_mono inter_subset_right))).symm
      _ ≤ (euclideanLaw U).toReal :=
        ENNReal.toReal_mono hfinite
          (measure_mono (iUnion_subset fun _ => iUnion_subset fun _ => inter_subset_right))
  apply (le_div_iff₀ (pow_pos hl 3)).mpr
  nlinarith

theorem DenseCellCountStatement_holds : SFLean.Full.Contrib.CCAL.DenseCellCountStatement := by
  intro U hU l hl
  have hopen : IsOpen U := hU.1.1
  have hfinite : euclideanLaw U ≠ ⊤ := hU.1.2.2.2.2
  have hd := denseCells_finite hopen hfinite hl
  refine ⟨hd, ?_⟩
  have hb := denseCells_finset_bound hopen hfinite hl hd.toFinset (by simp)
  simpa only [ncard_eq_toFinset_card _ hd, size] using hb

end SFLean.Full.W.CCAL61
