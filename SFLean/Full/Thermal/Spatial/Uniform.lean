module

public import SFLean.Full.Thermal.Spatial.NodeFamilies

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Thermal.Spatial
open Energy

def SpatialConstantsStatement (Cinc : ℝ) : Prop :=
  ∃ alpha0 ell a B E C alow Bclose C0 : ℝ,
    2 ≤ alpha0 ∧ 0 < ell ∧ 0 < a ∧ 0 < C ∧ 2*ell < alow ∧ 0 < C0 ∧
    ∀ theta : ℝ, 0 < theta → ∃ b : ℝ, 0 < b ∧ b < 1 ∧
      Bclose*b^3 ≤ theta/C0 ∧
      SpatialNodeFamilyStatement alpha0 Cinc b ell theta a B E C alow Bclose C0

def SpatialProviderChoicesStatement (Cinc : ℝ) : Prop :=
  ∃ alpha0 ell a B E C alow Bclose C0 : ℝ,
    2 ≤ alpha0 ∧ 0 < ell ∧ 0 < a ∧ 0 < C ∧ 2*ell < alow ∧ 0 < C0 ∧
    ∀ theta : ℝ, 0 < theta → ∃ b : ℝ, 0 < b ∧ b < 1 ∧ Bclose*b^3 ≤ theta/C0 ∧
      PenaltyNodeFamilyStatement alpha0 Cinc b a B E C ∧
      LowNodeFamilyStatement alpha0 Cinc ell alow ∧
      CloseNodeFamilyStatement alpha0 Cinc b a C Bclose C0

theorem spatialConstants_from_providers (Cinc : ℝ) (h : SpatialProviderChoicesStatement Cinc) :
    SpatialConstantsStatement Cinc := by
  obtain ⟨alpha0, ell, a, B, E, C, alow, Bclose, C0, ha0, hell, ha, hC, hgap, hC0, hchoices⟩ := h
  refine ⟨alpha0, ell, a, B, E, C, alow, Bclose, C0, ha0, hell, ha, hC, hgap, hC0, ?_⟩
  intro theta htheta
  obtain ⟨b, hb, hb1, hsmall, hp, hl, hc⟩ := hchoices theta htheta
  exact ⟨b, hb, hb1, hsmall,
    spatialNodeFamily_assembly alpha0 Cinc b ell theta a B E C alow Bclose C0 hp hl hc⟩

def UniformPackageStatement (Cins : ℝ) : Prop :=
  ∃ alpha0 ell a C alow C0 : ℝ,
    2 ≤ alpha0 ∧ 0 < ell ∧ 0 < a ∧ 0 < C ∧ 2*ell < alow ∧ 0 < C0 ∧
    ∀ theta : ℝ, 0 < theta → ∃ b D0 : ℝ, 0 < b ∧ b < 1 ∧ 1 < D0 ∧
      ∀ (p : Parameters) (w : Window), parametersValid p → alphaWindow p alpha0 →
      D0 ≤ density p → temperatureWindow w p alpha0 → VolumeOrbitalStatement p →
      ∃ d : ThermalData p.geometry,
        PackageTargetStatement p d (lowerConstant p.geometry) (Cins+5/4) b ell theta a C alow C0

theorem uniformPackage_assembly (Cins Cf Centropy Ccut : ℝ)
    (hCf : 0 < Cf) (hCe : 0 < Centropy) (hCut : 0 < Ccut)
    (hEnergy : RawEnergyFamilyStatement Cins Cf Centropy Ccut)
    (hTemperature : ∀ alpha0 b, TemperatureThresholdStatement alpha0 Centropy Cf Ccut b)
    (hSpatial : SpatialConstantsStatement (Cins+5/4)) (hLaw : StateLawStatement) :
    UniformPackageStatement Cins := by
  obtain ⟨alpha0, ell, a, B, E, C, alow, Bclose, C0, ha0, hell, ha, hC, hgap, hC0, hchoices⟩ := hSpatial
  refine ⟨alpha0, ell, a, C, alow, C0, ha0, hell, ha, hC, hgap, hC0, ?_⟩
  intro theta htheta
  obtain ⟨b, hb, hb1, hsmall, D2, hD2, hnodes⟩ := hchoices theta htheta
  obtain ⟨D1, hD1, htemperature⟩ := hTemperature alpha0 b ha0 hCe hCf hCut hb hb1
  refine ⟨b, max D1 D2, hb, hb1, lt_max_of_lt_left hD1, ?_⟩
  intro p w hp haw hD hTw horb
  have htmp := htemperature p w hp haw ((le_max_left D1 D2).trans hD) hTw
  obtain ⟨d, hspec, hn, hg, heq, hv, he, hl, hi⟩ := hEnergy p hp htmp.2.1.2.1 htmp.2.2.2.2 horb
  have henergy := energy_assembly p d (lowerConstant p.geometry) Centropy Cins Cf hp htmp.2.1.2.1
    hn hg heq hv he hl htmp.2.2.1 hi htmp.2.2.2.1
  obtain ⟨profile, ho, hav, hsq, hprofile, hlow, hgeom, hgrad, hclose⟩ :=
    hnodes p w hp haw ((le_max_right D1 D2).trans hD) hTw d hspec henergy hg heq
  have hprob : IsProbabilityMeasure (equilibriumLaw p d) :=
    (hLaw p.geometry (radius p) p.N univ (gibbs p d p.N (fun _ => 0))
      (hg p.N (hn p.N (by omega)) (fun _ => 0) zeroField_bounded).2.1).1
  exact ⟨d, hspec, hprob, henergy,
    spatial_assembly p d profile b ell theta a B E C alow Bclose C0 hp hb ha.le hC0 hsmall
      hn hg heq ho hav hsq hprofile hlow hgeom hgrad hclose⟩

def UniformTorusStatement (Cins : ℝ) : Prop :=
  ∃ alpha0 ell a C alow C0 : ℝ,
    2 ≤ alpha0 ∧ 0 < ell ∧ 0 < a ∧ 0 < C ∧ 2*ell < alow ∧ 0 < C0 ∧
    ∀ theta : ℝ, 0 < theta → ∃ b D0 : ℝ, 0 < b ∧ b < 1 ∧ 1 < D0 ∧
      ∀ (p : Parameters) (w : Window), parametersValid p → alphaWindow p alpha0 →
      D0 ≤ density p → temperatureWindow w p alpha0 →
      (∃ L, p.geometry = .torus L) → ∃ d : ThermalData p.geometry,
        PackageTargetStatement p d (lowerConstant p.geometry) (Cins+5/4) b ell theta a C alow C0

theorem uniformTorus_assembly (Cins : ℝ) (h : UniformPackageStatement Cins)
    (ho : TorusOrbitalSupplyStatement) : UniformTorusStatement Cins := by
  obtain ⟨alpha0, ell, a, C, alow, C0, ha0, hell, ha, hC, hgap, hC0, hchoices⟩ := h
  refine ⟨alpha0, ell, a, C, alow, C0, ha0, hell, ha, hC, hgap, hC0, ?_⟩
  intro theta htheta
  obtain ⟨b, D0, hb, hb1, hD0, hfamily⟩ := hchoices theta htheta
  refine ⟨b, D0, hb, hb1, hD0, ?_⟩
  intro p w hp haw hD hTw htorus
  obtain ⟨L, hL⟩ := htorus
  exact hfamily p w hp haw hD hTw (ho p hp L hL)

end SFLean.Full.Thermal.Spatial

namespace SFLean.Full.Thermal.Spatial
open Energy

def containerParameters (Omega : Set Point) (K : ℝ) (N : ℕ) (alpha T : ℝ) : Parameters :=
  ⟨.container ((fun x : Point => K • x) '' Omega), N, alpha, T⟩

def UniformContainerStatement (Cins : ℝ) : Prop :=
  ∃ alpha0 ell a C alow C0 : ℝ,
    2 ≤ alpha0 ∧ 0 < ell ∧ 0 < a ∧ 0 < C ∧ 2*ell < alow ∧ 0 < C0 ∧
    ∀ theta : ℝ, 0 < theta → ∃ b D0 : ℝ, 0 < b ∧ b < 1 ∧ 1 < D0 ∧
      ∀ Omega : Set Point, IsOpen Omega → Bornology.IsBounded Omega → Omega.Nonempty →
      ∃ KOmega : ℝ, 1 ≤ KOmega ∧ ∀ K : ℝ, KOmega ≤ K → ∀ N alpha T (w : Window),
        let p := containerParameters Omega K N alpha T
        0 < N → 0 < T → alphaWindow p alpha0 → D0 ≤ density p → temperatureWindow w p alpha0 →
        ∃ d : ThermalData p.geometry,
          PackageTargetStatement p d (lowerConstant p.geometry) (Cins+5/4) b ell theta a C alow C0

theorem uniformContainer_assembly (Cins : ℝ) (h : UniformPackageStatement Cins)
    (ho : ContainerOrbitalSupplyStatement) (hGeometry : ContainerGeometryStatement) : UniformContainerStatement Cins := by
  obtain ⟨alpha0, ell, a, C, alow, C0, ha0, hell, ha, hC, hgap, hC0, hchoices⟩ := h
  refine ⟨alpha0, ell, a, C, alow, C0, ha0, hell, ha, hC, hgap, hC0, ?_⟩
  intro theta htheta
  obtain ⟨b, D0, hb, hb1, hD0, hfamily⟩ := hchoices theta htheta
  refine ⟨b, D0, hb, hb1, hD0, ?_⟩
  intro Omega hO hbounded hnonempty
  obtain ⟨KOmega, hKOmega, horb⟩ := ho Omega hO hbounded hnonempty
  refine ⟨KOmega, hKOmega, ?_⟩
  intro K hK N alpha T w p hN hT haw hD hTw
  have hg : geometryValid p.geometry := hGeometry Omega hO hbounded hnonempty K (by linarith)
  have hp : parametersValid p := parametersValid_of_geometry p hg hN (by
    change 0 < alpha
    have hh := haw.1
    change alpha0/2 ≤ alpha at hh
    linarith) hT
  obtain ⟨orb, hv, hbound, hcost⟩ := horb K hK
  exact hfamily p w hp haw hD hTw ⟨orb, hv, hbound, hcost⟩

def ThermalBlueprintStatement : Prop :=
  ∃ Cins : ℝ, 0 < Cins ∧ UniformTorusStatement Cins ∧ UniformContainerStatement Cins

theorem thermalBlueprint_assembly
    (hRaw : RawEnergyNodeConstantsStatement)
    (hTemperature : ∀ alpha0 C Cf Ccut b, TemperatureThresholdStatement alpha0 C Cf Ccut b)
    (hSpatial : ∀ Cinc : ℝ, 0 < Cinc → SpatialProviderChoicesStatement Cinc)
    (hLaw : StateLawStatement) (hTorus : TorusOrbitalSupplyStatement)
    (hContainer : ContainerOrbitalSupplyStatement) (hGeometry : ContainerGeometryStatement) : ThermalBlueprintStatement := by
  obtain ⟨Cins, Cf, C, Ccut, hi, hf, hc, hcut, hnodes⟩ := hRaw
  have he := rawEnergyFamily_assembly Cins Cf C Ccut hnodes
  have hs := spatialConstants_from_providers (Cins+5/4) (hSpatial (Cins+5/4) (by linarith))
  have hu := uniformPackage_assembly Cins Cf C Ccut hf hc hcut he
    (fun alpha0 b => hTemperature alpha0 C Cf Ccut b) hs hLaw
  exact ⟨Cins, hi, uniformTorus_assembly Cins hu hTorus, uniformContainer_assembly Cins hu hContainer hGeometry⟩

end SFLean.Full.Thermal.Spatial
