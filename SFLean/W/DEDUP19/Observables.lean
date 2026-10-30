module

public import SFLean.Full.Contrib.DEDUP.Spatial
public import SFLean.W.AFD36.Cells
public import SFLean.W.AFD39.Geometry
public import SFLean.W.THW051.TorusOrbital

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP19
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem cellTotal_le_weightedCount {j : ℕ} (g : Geometry) (hg : geometryValid g)
    (A : Finset Site) (X : Config j) :
    cellTotal g A X ≤ Real.exp 1 * weightedCount g A X := by
  by_cases hA : A = ∅
  · simp [hA, cellTotal, weightedCount]
  rw [AFD36.cellTotal_eq_labels, weightedCount, ite_eq_right hA, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  split_ifs with hm
  · rw [← Real.exp_add]
    apply Real.one_le_exp_iff.mpr
    have hd := (AFD36.distanceTo_le g A (X i) hm).trans
      (AFD39.cellIndex_distance g hg (X i))
    linarith
  · positivity

theorem SpatialObservablesStatement_holds :
    SFLean.Full.Contrib.DEDUP.SpatialObservablesStatement := by
  rintro ⟨C, _hC, hentropy⟩ p hg j A σ _hA hσ hk
  have hmass : pointLaw p.geometry (physicalRegion p.geometry ∩ univ) ≠ ⊤ := by
    simpa only [inter_univ] using (THW051.geometry_measure_of_valid p.geometry hg).1
  have he : finiteEntropy σ :=
    (hentropy (by norm_num) p.geometry hg (radius p) j univ σ
      isOpen_univ hmass hσ hk 1 zero_lt_one).1
  let : IsProbabilityMeasure (positionLaw σ) := THW023.positionLaw_probability σ hσ
  refine ⟨he, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact AFD36.integrable_of_bounded (THW056.measurable_weightedCount _ _)
      (AFD36.weightedCount_bounds _ _)
  · exact AFD36.integrable_of_bounded (THW056.measurable_cellTotal _ _)
      (AFD36.cellTotal_bounds _ _)
  · exact AFD36.integrable_of_bounded (AFD36.measurable_weightedPairs _ _)
      (AFD36.weightedPairs_bounds _ _)
  · intro b
    apply AFD36.integrable_of_bounded (THW056.measurable_localizedClose _ _ _)
      (M := (j : ℝ))
    intro X
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hn := Finset.card_filter_le (s := Finset.univ)
      (fun i : Fin j => distanceTo p.geometry A (X i) ≤ 6 ∧
        ∃ k : Fin j, k ≠ i ∧ distance p.geometry (X i) (X k) ≤ 2 * scale p b)
    unfold localizedClose
    norm_cast
    simpa only [Finset.card_univ, Fintype.card_fin] using hn
  · intro W hW
    have hm : Measurable (particleSum (j := j) W) :=
      Finset.measurable_sum _ (fun i _ => hW.1.comp (measurable_pi_apply i))
    apply AFD36.integrable_of_bounded hm
    intro X
    refine ⟨Finset.sum_nonneg (fun i _ => (hW.2 (X i)).1), ?_⟩
    simpa [particleSum] using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => (hW.2 (X i)).2)
  · intro X
    exact ⟨(AFD36.weightedCount_bounds _ _ X).1,
      cellTotal_le_weightedCount p.geometry hg A X⟩

end SFLean.Full.W.DEDUP19
