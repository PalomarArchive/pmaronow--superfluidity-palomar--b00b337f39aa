module

public import SFLean.Full.Contrib.AMM.Dict

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace SFLean.Full.W.DEDUP2
open SFLean.Full.Contrib

theorem countable_of_heatRegular {H I : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Thermal.Sandwich.Hamiltonian H I) (hK : Thermal.Sandwich.HeatRegular K) :
    Countable I := by
  have hc := (hK.2 1 zero_lt_one).countable_support
  simpa only [Function.support, Real.exp_ne_zero, ne_eq, not_false_eq_true,
    Set.ofPred_true, Set.countable_univ_iff] using hc

theorem SectorSpectrumStatement_of_PathSectorConstructionStatementV2
    (h : ∀ P : Fix2.SAND.PathJob, Fix2.SAND.PathSectorConstructionStatementV2 P) :
    AMM.SectorSpectrumStatement := by
  intro a ha
  obtain ⟨D, hD⟩ := h a.pathJob ha.2.2
  exact ⟨D, fun σ => countable_of_heatRegular (D.K σ) (hD.1 σ), hD⟩

theorem PathSectorConstructionStatementV2_of_SectorSpectrumStatement
    (h : AMM.SectorSpectrumStatement) (a : AMM.Application)
    (hs : SUPT.GoodSpatial a.s) (hq : SUPT.InRange a.s 3 a.q) :
    Fix2.SAND.PathSectorConstructionStatementV2 a.pathJob := by
  intro ha
  obtain ⟨D, _, hD⟩ := h a ⟨hs, hq, ha⟩
  exact ⟨D, hD⟩

theorem SectorFKDictionaryStatement_of_CanonicalSectorHeatBindingStatementV2
    (h : ∀ (P : Fix2.SAND.PathJob) (D : Fix2.SAND.SectorData (d := 3) P.geometry),
      Fix2.SAND.CanonicalSectorHeatBindingStatementV2 P D.K) :
    AMM.SectorFKDictionaryStatement := by
  intro _ a ha D hD u hu σ
  exact h a.pathJob D ha.2.2 hD
    (fun σ t _ => Filter.Eventually.of_forall fun xy =>
      F2SAN009.sectorENN_ne_top a.pathJob t σ xy.1 xy.2) σ u hu

theorem CanonicalSectorHeatBindingStatementV2_of_SectorFKDictionaryStatement
    (h : AMM.SectorFKDictionaryStatement) (hfk : SUPT.ScalarFKStatement)
    (a : AMM.Application) (hs : SUPT.GoodSpatial a.s)
    (hq : SUPT.InRange a.s 3 a.q)
    (D : Fix2.SAND.SectorData (d := 3) a.pathJob.geometry) :
    Fix2.SAND.CanonicalSectorHeatBindingStatementV2 a.pathJob D.K := by
  intro ha hD _ σ u hu
  exact h hfk a ⟨hs, hq, ha⟩ D hD u hu σ

end SFLean.Full.W.DEDUP2
