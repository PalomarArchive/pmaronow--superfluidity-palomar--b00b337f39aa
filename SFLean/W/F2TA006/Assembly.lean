module

public import SFLean.Full.Fix2.THM1.Families
public import SFLean.Full.Fix2.THM1.Penalty
public import SFLean.W.THW045.CellEnergy
public import SFLean.W.THW046.NearEnergy
public import SFLean.W.THW049.Temperature
public import SFLean.W.THW063.Count

@[expose] public section

namespace SFLean.Full.W.F2TA006

open Thermal.Energy Thermal.Spatial Fix2.THM1

theorem spatialRegime_threshold (alpha0 b : ℝ) (ha0 : 2 ≤ alpha0)
    (hb : 0 < b) (hb1 : b < 1) :
    ∃ D : ℝ, 1 < D ∧ ∀ (p : Parameters) (w : Window), parametersValid p →
      alphaWindow p alpha0 → D ≤ density p → temperatureWindow w p alpha0 →
      spatialRegime p b := by
  obtain ⟨D, hD, hh⟩ := THW049.TemperatureThresholdStatement_holds alpha0 1 1 1 b
    ha0 (by norm_num) (by norm_num) (by norm_num) hb hb1
  exact ⟨D, hD, fun p w hp ha hd ht => (hh p w hp ha hd ht).2.1⟩

theorem penaltyNodeFamilyAt_of_estimates
    (alpha0 Cinc b a B E C : ℝ) (ha0 : 2 ≤ alpha0) (hinc : 0 < Cinc)
    (hb : 0 < b) (hb1 : b < 1) (ha : 0 < a) (hB : 0 < B)
    (hE : 0 < E) (hC : 0 < C)
    (hobs : ∀ p : Parameters, SpatialObservablesStatementV2 p)
    (hav : ∀ p : Parameters, spatialRegime p b →
      EnergyTargetStatement p (lowerConstant p.geometry) Cinc →
      AveragedPenaltyStatement p b a B E)
    (hsq : ∀ p : Parameters, parametersValid p → 1 ≤ density p →
      ExpectedSquareStatement p a B E C) :
    PenaltyNodeFamilyAtStatementV2 alpha0 Cinc b a B E C := by
  refine ⟨ha0, hinc, hb, hb1, ha, hB, hE, hC, ?_⟩
  obtain ⟨D, hD, hh⟩ := spatialRegime_threshold alpha0 b ha0 hb hb1
  refine ⟨D, hD, ?_⟩
  intro p w hp haw hd htw d _ he _ _
  have hreg := hh p w hp haw hd htw
  exact ⟨hobs p hp.1, hav p hreg he, hsq p hp (le_of_lt (hD.trans_le hd))⟩

theorem penaltyNodeFamily_of_estimates (Cinc : ℝ)
    (hshell : ShellPenaltyStatementV2 Cinc)
    (haverage : AveragedPenaltyStatementV2)
    (hsquare : ExpectedSquareStatementV2)
    (hobs : ∀ p : Parameters, SpatialObservablesStatementV2 p)
    (hcolor : ∀ p : Parameters, parametersValid p → TwoColorStatement p) :
    PenaltyNodeFamilyStatementV2 Cinc := by
  intro hinc
  obtain ⟨a, B, E, Cmask, Centropy, ha, hB, hE, hmask, _, _, hs⟩ := hshell hinc
  obtain ⟨anew, Bnew, Enew, hanew, _, hBnew, hEnew, hav⟩ :=
    haverage a B E Cmask ha hB hE hmask
  obtain ⟨C, hC, hsq⟩ := hsquare anew Bnew Enew hanew
  refine ⟨2, anew, Bnew, Enew, C, le_rfl, hanew, hB.trans_le hBnew,
    hE.trans_le hEnew, hC, ?_⟩
  intro alpha0 ha0 b hb hb1
  apply penaltyNodeFamilyAt_of_estimates alpha0 Cinc b anew Bnew Enew C
    ha0 hinc hb hb1 hanew (hB.trans_le hBnew) (hE.trans_le hEnew) hC hobs
  · intro p hreg he
    exact hav p b hreg (hs p b hreg he (hcolor p hreg.1)
      (THW063.ColorCountStatement_holds p) THW045.CellEnergyStatement_holds
      THW046.NearEnergyStatement_holds)
  · exact hsq

end SFLean.Full.W.F2TA006
