module

public import SFLean.Full.Thermal.Spatial.QuantumLeaves

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Thermal.Spatial
open Energy

def SpatialNodeFamilyStatement
    (alpha0 Cinc b _ell _theta a B E C alow Bclose C0 : ℝ) : Prop :=
  ∃ D2 : ℝ, 1 < D2 ∧ ∀ (p : Parameters) (w : Window), parametersValid p →
    alphaWindow p alpha0 → D2 ≤ density p → temperatureWindow w p alpha0 →
    ∀ d : ThermalData p.geometry, MinmaxBasisStatement p d →
    EnergyTargetStatement p (lowerConstant p.geometry) Cinc →
    GibbsStateStatement p d → GibbsEqualityStatement p d →
    ∃ profile : Finset Site → Point → ℝ,
      SpatialObservablesStatement p ∧ AveragedPenaltyStatement p b a B E ∧
      ExpectedSquareStatement p a B E C ∧ LowProfileSupplyStatement p profile ∧
      (∀ A, interiorSites p.geometry A → LowMomentStatement p d A (profile A) alow) ∧
      CloseComparisonStatement p b C0 ∧ CloseGradientStatement p b Bclose ∧
      ∀ A, sitesValid p.geometry A → CloseMomentStatement p d b Bclose A


def PenaltyNodeFamilyStatement (alpha0 Cinc b a B E C : ℝ) : Prop :=
  ∃ D2 : ℝ, 1 < D2 ∧ ∀ (p : Parameters) (w : Window), parametersValid p →
    alphaWindow p alpha0 → D2 ≤ density p → temperatureWindow w p alpha0 →
    ∀ d : ThermalData p.geometry, MinmaxBasisStatement p d →
    EnergyTargetStatement p (lowerConstant p.geometry) Cinc →
    GibbsStateStatement p d → GibbsEqualityStatement p d →
      SpatialObservablesStatement p ∧ AveragedPenaltyStatement p b a B E ∧ ExpectedSquareStatement p a B E C

def LowNodeFamilyStatement (alpha0 Cinc ell alow : ℝ) : Prop :=
  0 < ell ∧ 2*ell < alow ∧ ∃ D3 : ℝ, 1 < D3 ∧
    ∀ (p : Parameters) (w : Window), parametersValid p → alphaWindow p alpha0 →
    D3 ≤ density p → temperatureWindow w p alpha0 →
    ∀ d : ThermalData p.geometry, MinmaxBasisStatement p d →
    EnergyTargetStatement p (lowerConstant p.geometry) Cinc →
    GibbsStateStatement p d → GibbsEqualityStatement p d →
    ∃ profile : Finset Site → Point → ℝ,
      LowProfileSupplyStatement p profile ∧
      ∀ A, interiorSites p.geometry A → LowMomentStatement p d A (profile A) alow

def CloseNodeFamilyStatement (alpha0 Cinc b a C Bclose C0 : ℝ) : Prop :=
  ∃ D4 : ℝ, 1 < D4 ∧ ∀ (p : Parameters) (w : Window), parametersValid p →
    alphaWindow p alpha0 → D4 ≤ density p → temperatureWindow w p alpha0 →
    ∀ d : ThermalData p.geometry, MinmaxBasisStatement p d →
    EnergyTargetStatement p (lowerConstant p.geometry) Cinc →
    GibbsStateStatement p d → GibbsEqualityStatement p d →
    LocalPenaltyStatement p d b a C →
      CloseComparisonStatement p b C0 ∧ CloseGradientStatement p b Bclose ∧
      ∀ A, sitesValid p.geometry A → CloseMomentStatement p d b Bclose A

theorem spatialNodeFamily_assembly
    (alpha0 Cinc b ell theta a B E C alow Bclose C0 : ℝ)
    (hp : PenaltyNodeFamilyStatement alpha0 Cinc b a B E C)
    (hl : LowNodeFamilyStatement alpha0 Cinc ell alow)
    (hc : CloseNodeFamilyStatement alpha0 Cinc b a C Bclose C0) :
    SpatialNodeFamilyStatement alpha0 Cinc b ell theta a B E C alow Bclose C0 := by
  obtain ⟨D2, hD2, hpenalty⟩ := hp
  obtain ⟨_, _, D3, hD3, hlow⟩ := hl
  obtain ⟨D4, hD4, hclose⟩ := hc
  refine ⟨max D2 (max D3 D4), lt_max_of_lt_left hD2, ?_⟩
  intro p w hp haw hD hTw d hspec he hg heq
  have hd2 := (le_max_left D2 (max D3 D4)).trans hD
  have hd3 := (le_max_left D3 D4).trans ((le_max_right D2 (max D3 D4)).trans hD)
  have hd4 := (le_max_right D3 D4).trans ((le_max_right D2 (max D3 D4)).trans hD)
  obtain ⟨ho, hav, hsq⟩ := hpenalty p w hp haw hd2 hTw d hspec he hg heq
  obtain ⟨profile, hprofile, hmoment⟩ := hlow p w hp haw hd3 hTw d hspec he hg heq
  obtain ⟨hgeom, hgrad, hcmoment⟩ := hclose p w hp haw hd4 hTw d hspec he hg heq
    (penalty_assembly p d b a B E C ho hav hsq)
  exact ⟨profile, ho, hav, hsq, hprofile, hmoment, hgeom, hgrad, hcmoment⟩

end SFLean.Full.Thermal.Spatial
