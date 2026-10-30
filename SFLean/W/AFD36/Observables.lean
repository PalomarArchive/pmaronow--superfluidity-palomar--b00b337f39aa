module

public import SFLean.W.AFD36.Cells
public import SFLean.W.THW051.TorusOrbital

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD36
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.AFD

theorem SpatialObservablesStatement_holds :
    SFLean.Full.Contrib.AFD.SpatialObservablesStatement := by
  rintro ⟨C, _hC, hentropy⟩ q hp _hg j A σ _hA hσ hk
  have hmass : pointLaw (energy q).geometry
      (physicalRegion (energy q).geometry ∩ univ) ≠ ⊤ := by
    simp [energy, physicalRegion, THW051.torus_pointLaw_univ]
  have he : finiteEntropy σ :=
    (hentropy (by norm_num) (energy q).geometry hp.1 (radius (energy q)) j univ σ
      isOpen_univ hmass hσ hk 1 zero_lt_one).1
  let : IsProbabilityMeasure (positionLaw σ) := THW023.positionLaw_probability σ hσ
  refine ⟨he, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact integrable_of_bounded (THW056.measurable_weightedCount _ _)
      (weightedCount_bounds _ _)
  · exact integrable_of_bounded (THW056.measurable_cellTotal _ _)
      (cellTotal_bounds _ _)
  · exact integrable_of_bounded (measurable_weightedPairs _ _)
      (weightedPairs_bounds _ _)
  · intro b
    apply integrable_of_bounded (THW056.measurable_localizedClose _ _ _) (M := (j : ℝ))
    intro X
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hn := Finset.card_filter_le (s := Finset.univ)
      (fun i : Fin j => distanceTo (energy q).geometry A (X i) ≤ 6 ∧
        ∃ k : Fin j, k ≠ i ∧ distance (energy q).geometry (X i) (X k) ≤
          2 * scale (energy q) b)
    unfold localizedClose
    norm_cast
    simpa only [Finset.card_univ, Fintype.card_fin] using hn
  · intro W hW
    have hm : Measurable (particleSum (j := j) W) :=
      Finset.measurable_sum _ (fun i _ => hW.1.comp (measurable_pi_apply i))
    apply integrable_of_bounded hm
    intro X
    refine ⟨Finset.sum_nonneg (fun i _ => (hW.2 (X i)).1), ?_⟩
    simpa [particleSum] using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => (hW.2 (X i)).2)
  · intro X
    exact ⟨(weightedCount_bounds _ _ X).1,
      cellTotal_le_weightedCount (SFLean.Full.Contrib.SUPT.length q) rfl A X⟩

end SFLean.Full.W.AFD36
