module

public import SFLean.Full.Fix2.THM1.EnergyAssembly
public import SFLean.Full.Thermal.Spatial.Uniform

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Fix2.THM1
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def PenaltyNodeFamilyAtStatementV2 (alpha0 Cinc b a B E C : ℝ) : Prop :=
  2 ≤ alpha0 ∧ 0 < Cinc ∧ 0 < b ∧ b < 1 ∧ 0 < a ∧ 0 < B ∧ 0 < E ∧ 0 < C ∧
    PenaltyNodeFamilyStatement alpha0 Cinc b a B E C

def LowNodeFamilyAtStatementV2 (alpha0 Cinc ell alow : ℝ) : Prop :=
  2 ≤ alpha0 ∧ 0 < Cinc ∧ 0 < ell ∧ 2*ell < alow ∧ alow ≤ 1 ∧
    ∃ D3 : ℝ, 1 < D3 ∧
    ∀ (p : Parameters) (w : Window), parametersValid p → alphaWindow p alpha0 →
    D3 ≤ density p → temperatureWindow w p alpha0 →
    ∀ d : ThermalData p.geometry, MinmaxBasisStatement p d →
    EnergyTargetStatement p (lowerConstant p.geometry) Cinc →
    GibbsStateStatement p d → GibbsEqualityStatement p d →
    ∃ profile : Finset Site → Point → ℝ,
      LowProfileSupplyStatementV2 p profile ∧
      ∀ A, interiorSites p.geometry A → LowMomentStatement p d A (profile A) alow

def CloseNodeFamilyAtStatementV2 (alpha0 Cinc b a C Bmean C0 : ℝ) : Prop :=
  2 ≤ alpha0 ∧ 0 < Cinc ∧ 0 < b ∧ b < 1 ∧ 0 < a ∧ 0 < C ∧ 0 < Bmean ∧ 0 < C0 ∧
    2*(2*Bmean+1)*b^3 ≤ a ∧
    ∃ D4 : ℝ, 1 < D4 ∧ ∀ (p : Parameters) (w : Window), parametersValid p →
    alphaWindow p alpha0 → D4 ≤ density p → temperatureWindow w p alpha0 →
    ∀ d : ThermalData p.geometry, MinmaxBasisStatement p d →
    EnergyTargetStatement p (lowerConstant p.geometry) Cinc →
    GibbsStateStatement p d → GibbsEqualityStatement p d →
    LocalPenaltyStatement p d b a C →
      CloseComparisonStatement p b C0 ∧ CloseGradientStatement p b (2*Bmean) ∧
      ∀ A, sitesValid p.geometry A → CloseMomentAtStatementV2 p d b Bmean A

/-- Penalty constants are selected before b; the alpha threshold may depend on Cinc. -/
def PenaltyNodeFamilyStatementV2 (Cinc : ℝ) : Prop :=
  0 < Cinc → ∃ alphaMin a B E C : ℝ,
    2 ≤ alphaMin ∧ 0 < a ∧ 0 < B ∧ 0 < E ∧ 0 < C ∧
    ∀ alpha0 : ℝ, alphaMin ≤ alpha0 → ∀ b : ℝ, 0 < b → b < 1 →
      PenaltyNodeFamilyAtStatementV2 alpha0 Cinc b a B E C

def LowNodeFamilyStatementV2 (Cinc : ℝ) : Prop :=
  0 < Cinc → ∃ alphaMin ell alow : ℝ,
    2 ≤ alphaMin ∧ 0 < ell ∧ 2*ell < alow ∧ alow ≤ 1 ∧
    ∀ alpha0 : ℝ, alphaMin ≤ alpha0 → LowNodeFamilyAtStatementV2 alpha0 Cinc ell alow

/-- The lattice constant is selected, then the mean constant and the absorption radius. -/
def CloseNodeFamilyStatementV2 (Cinc : ℝ) : Prop :=
  0 < Cinc → ∃ C0 : ℝ, 0 < C0 ∧
    ∀ alpha0 a C : ℝ, 2 ≤ alpha0 → 0 < a → 0 < C →
    ∃ Bmean bmax : ℝ, 0 < Bmean ∧ 0 < bmax ∧ bmax < 1 ∧
      2*C/a ≤ Bmean ∧ 2*(2*Bmean+1)*bmax^3 ≤ a ∧
      ∀ b : ℝ, 0 < b → b ≤ bmax →
        CloseNodeFamilyAtStatementV2 alpha0 Cinc b a C Bmean C0

def SpatialNodeFamilyAtStatementV2
    (alpha0 Cinc b _ell _theta a B E C alow Bmean C0 : ℝ) : Prop :=
  ∃ D2 : ℝ, 1 < D2 ∧ ∀ (p : Parameters) (w : Window), parametersValid p →
    alphaWindow p alpha0 → D2 ≤ density p → temperatureWindow w p alpha0 →
    ∀ d : ThermalData p.geometry, MinmaxBasisStatement p d →
    EnergyTargetStatement p (lowerConstant p.geometry) Cinc →
    GibbsStateStatement p d → GibbsEqualityStatement p d →
    ∃ profile : Finset Site → Point → ℝ,
      SpatialObservablesStatement p ∧ AveragedPenaltyStatement p b a B E ∧
      ExpectedSquareStatement p a B E C ∧ LowProfileSupplyStatementV2 p profile ∧
      (∀ A, interiorSites p.geometry A → LowMomentStatement p d A (profile A) alow) ∧
      CloseComparisonStatement p b C0 ∧ CloseGradientStatement p b (2*Bmean) ∧
      ∀ A, sitesValid p.geometry A → CloseMomentAtStatementV2 p d b Bmean A

def SpatialProviderChoicesStatementV2 (Cinc : ℝ) : Prop :=
  ∃ alpha0 ell a B E C alow Bmean C0 : ℝ,
    2 ≤ alpha0 ∧ 0 < ell ∧ 0 < a ∧ 0 < C ∧ 2*ell < alow ∧ 0 < C0 ∧
    ∀ theta : ℝ, 0 < theta → ∃ b : ℝ, 0 < b ∧ b < 1 ∧ (2*Bmean)*b^3 ≤ theta/C0 ∧
      PenaltyNodeFamilyAtStatementV2 alpha0 Cinc b a B E C ∧
      LowNodeFamilyAtStatementV2 alpha0 Cinc ell alow ∧
      CloseNodeFamilyAtStatementV2 alpha0 Cinc b a C Bmean C0

theorem lowNodeFamily_forget_v2 (alpha0 Cinc ell alow : ℝ)
    (h : LowNodeFamilyAtStatementV2 alpha0 Cinc ell alow) :
    LowNodeFamilyStatement alpha0 Cinc ell alow := by
  obtain ⟨_, _, hell, hgap, _, D3, hD3, hh⟩ := h
  refine ⟨hell, hgap, D3, hD3, ?_⟩
  intro p w hp haw hD hTw d hs he hg heq
  obtain ⟨profile, hprofile, hm⟩ := hh p w hp haw hD hTw d hs he hg heq
  exact ⟨profile, lowProfileSupply_forget_v2 p profile hprofile, hm⟩

theorem closeNodeFamily_forget_v2 (alpha0 Cinc b a C Bmean C0 : ℝ)
    (h : CloseNodeFamilyAtStatementV2 alpha0 Cinc b a C Bmean C0) :
    CloseNodeFamilyStatement alpha0 Cinc b a C (2*Bmean) C0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, D4, hD4, hh⟩ := h
  refine ⟨D4, hD4, ?_⟩
  intro p w hp haw hD hTw d hs he hg heq hpen
  obtain ⟨hgeom, hgrad, hm⟩ := hh p w hp haw hD hTw d hs he hg heq hpen
  exact ⟨hgeom, hgrad, fun A hA => (hm A hA).2.2⟩

theorem spatialNodeFamily_assembly_v2 (alpha0 Cinc b ell theta a B E C alow Bmean C0 : ℝ)
    (hp : PenaltyNodeFamilyAtStatementV2 alpha0 Cinc b a B E C)
    (hl : LowNodeFamilyAtStatementV2 alpha0 Cinc ell alow)
    (hc : CloseNodeFamilyAtStatementV2 alpha0 Cinc b a C Bmean C0) :
    SpatialNodeFamilyAtStatementV2 alpha0 Cinc b ell theta a B E C alow Bmean C0 := by
  obtain ⟨_, _, _, _, _, _, _, _, D2, hD2, hpenalty⟩ := hp
  obtain ⟨_, _, _, _, _, D3, hD3, hlow⟩ := hl
  obtain ⟨_, _, _, _, _, _, _, _, _, D4, hD4, hclose⟩ := hc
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

theorem spatialNodeFamily_forget_v2 (alpha0 Cinc b ell theta a B E C alow Bmean C0 : ℝ)
    (h : SpatialNodeFamilyAtStatementV2 alpha0 Cinc b ell theta a B E C alow Bmean C0) :
    SpatialNodeFamilyStatement alpha0 Cinc b ell theta a B E C alow (2*Bmean) C0 := by
  obtain ⟨D2, hD2, hh⟩ := h
  refine ⟨D2, hD2, ?_⟩
  intro p w hp haw hD hTw d hs he hg heq
  obtain ⟨profile, ho, hav, hsq, hprofile, hlow, hgeom, hgrad, hclose⟩ :=
    hh p w hp haw hD hTw d hs he hg heq
  exact ⟨profile, ho, hav, hsq, lowProfileSupply_forget_v2 p profile hprofile,
    hlow, hgeom, hgrad, fun A hA => (hclose A hA).2.2⟩

theorem smallCloseScale_v2 (theta C0 B bmax : ℝ)
    (ht : 0 < theta) (hC0 : 0 < C0) (hB : 0 < B) (hmax : 0 < bmax) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ b ≤ bmax ∧ (2*B)*b^3 ≤ theta/C0 := by
  let b := min bmax (min (1/2) (theta/(C0*(2*B+1))))
  have hb : 0 < b := lt_min hmax (lt_min (by norm_num) (by positivity))
  have hbm : b ≤ bmax := min_le_left _ _
  have hbhalf : b ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hbt : b ≤ theta/(C0*(2*B+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hpaid := (le_div_iff₀ (show 0 < C0*(2*B+1) by positivity)).1 hbt
  have hb3 : b^3 ≤ b := by nlinarith [sq_nonneg b, mul_nonneg hb.le (sq_nonneg (b-1))]
  refine ⟨b, hb, by linarith, hbm, (le_div_iff₀ hC0).2 ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hb3 (show 0 ≤ 2*B*C0 by positivity)]

theorem spatialProviderChoices_assembly_v2 (Cinc : ℝ) (hinc : 0 < Cinc)
    (hp : PenaltyNodeFamilyStatementV2 Cinc) (hl : LowNodeFamilyStatementV2 Cinc)
    (hc : CloseNodeFamilyStatementV2 Cinc) : SpatialProviderChoicesStatementV2 Cinc := by
  obtain ⟨ap, a, B, E, C, hap, ha, hB, hE, hC, hpen⟩ := hp hinc
  obtain ⟨al, ell, alow, hal, hell, hgap, hrate, hlow⟩ := hl hinc
  obtain ⟨C0, hC0, hclose⟩ := hc hinc
  let alpha0 := max ap al
  have ha0 : 2 ≤ alpha0 := hap.trans (le_max_left _ _)
  obtain ⟨Bmean, bmax, hmean, hbmax, hbmax1, _, _, hcloseFamily⟩ := hclose alpha0 a C ha0 ha hC
  refine ⟨alpha0, ell, a, B, E, C, alow, Bmean, C0, ha0, hell, ha, hC, hgap, hC0, ?_⟩
  intro theta htheta
  obtain ⟨b, hb, hb1, hbm, hsmall⟩ := smallCloseScale_v2 theta C0 Bmean bmax htheta hC0 hmean hbmax
  exact ⟨b, hb, hb1, hsmall, hpen alpha0 (le_max_left _ _) b hb hb1,
    hlow alpha0 (le_max_right _ _), hcloseFamily b hb hbm⟩

theorem spatialConstants_from_providers_v2 (Cinc : ℝ) (h : SpatialProviderChoicesStatementV2 Cinc) :
    SpatialConstantsStatement Cinc := by
  obtain ⟨alpha0, ell, a, B, E, C, alow, Bmean, C0, ha0, hell, ha, hC, hgap, hC0, hh⟩ := h
  refine ⟨alpha0, ell, a, B, E, C, alow, 2*Bmean, C0, ha0, hell, ha, hC, hgap, hC0, ?_⟩
  intro theta htheta
  obtain ⟨b, hb, hb1, hsmall, hp, hl, hc⟩ := hh theta htheta
  exact ⟨b, hb, hb1, hsmall, spatialNodeFamily_forget_v2 alpha0 Cinc b ell theta a B E C alow Bmean C0
    (spatialNodeFamily_assembly_v2 alpha0 Cinc b ell theta a B E C alow Bmean C0 hp hl hc)⟩

end SFLean.Full.Fix2.THM1
