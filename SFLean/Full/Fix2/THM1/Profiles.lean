module

public import SFLean.Full.Fix2.THM1.Insertion
public import SFLean.Full.Thermal.Spatial.QuantumLeaves

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Fix2.THM1
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def CentralBumpStatementV2 (chi : ℝ → ℝ) : Prop :=
  ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) chi ∧
    (∀ t, 0 ≤ chi t ∧ chi t ≤ 1) ∧
    (∀ t, |t| ≤ 1/3 → chi t = 1) ∧ (∀ t, 5/12 ≤ |t| → chi t = 0)

def centralRootV2 (g : Geometry) (A : Finset Site) (chi : ℝ → ℝ) (x : Point) : ℝ :=
  ∑ v ∈ A, ∏ c : Fin 3, chi (coordinateDistance g x (sitePoint v) c)

def centralProfileV2 (g : Geometry) (A : Finset Site) (chi : ℝ → ℝ) (x : Point) : ℝ :=
  (centralRootV2 g A chi x)^2

def removalAngleV2 (g : Geometry) (v : Site) (x : Point) : ℝ :=
  (Real.pi/2) * min 1 (max 0 (12*(‖fun c => coordinateDistance g x (sitePoint v) c‖-1/4)))

def removalMasksV2 (g : Geometry) (A : Finset Site) : Masks where
  inside := fun x => ∑ v ∈ A, Real.cos (removalAngleV2 g v x)
  outside := fun x => Real.sqrt (1-(∑ v ∈ A, Real.cos (removalAngleV2 g v x))^2)

/-- A prescribed squared central bump, with the removal masks used by the filling proof. -/
def ShortageProfileStatementV2 (p : Parameters) (A : Finset Site)
    (phi : Point → ℝ) (C : ℝ) : Prop :=
  0 < C ∧ ∃ chi : ℝ → ℝ, CentralBumpStatementV2 chi ∧
    phi = centralProfileV2 p.geometry A chi ∧
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (centralRootV2 p.geometry A chi) ∧
    ShortageProfileStatement p A phi C ∧
    (∀ v ∈ A, ∀ x : Point,
      (∀ c, coordinateDistance p.geometry x (sitePoint v) c ≤ 1/3) → phi x = 1) ∧
    tsupport phi ⊆ centralRegion p.geometry A (1/2) ∧
    masksValid p.geometry (centralRegion p.geometry A (1/2)) (removalMasksV2 p.geometry A) ∧
    (∀ x ∈ centralRegion p.geometry A (1/4), (removalMasksV2 p.geometry A).inside x = 1) ∧
    (∀ x, (removalMasksV2 p.geometry A).inside x ^ 2 +
      maskCost (removalMasksV2 p.geometry A) x ≤ C*phi x)

/-- One bump and one cost constant are selected before the site set. -/
def LowProfileSupplyStatementV2 (p : Parameters) (profile : Finset Site → Point → ℝ) : Prop :=
  ∃ chi : ℝ → ℝ, ∃ C : ℝ, CentralBumpStatementV2 chi ∧ 0 < C ∧
    (∀ A, profile A = centralProfileV2 p.geometry A chi) ∧
    ∀ A, interiorSites p.geometry A → ShortageProfileStatementV2 p A (profile A) C ∧
      Measurable (particleSum (j:=p.N) (profile A))

def LowProfileConstructionStatementV2 : Prop :=
  ∃ chi : ℝ → ℝ, ∃ C : ℝ, CentralBumpStatementV2 chi ∧ 0 < C ∧
    ∀ p : Parameters, geometryValid p.geometry → ∀ A, interiorSites p.geometry A →
      ShortageProfileStatementV2 p A (centralProfileV2 p.geometry A chi) C ∧
      Measurable (particleSum (j:=p.N) (centralProfileV2 p.geometry A chi))

def FillingVectorStatementV2 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Parameters) (eta : ℝ),
    parametersValid p → 0 < eta → eta < 1 →
    C*eta*p.alpha^3/(density p)^2 ≤ 1/4 → FillingVectorStatement p eta C

/-- The filling fraction, energy cost, rate, and absorption thresholds are selected jointly. -/
def ShortagePenaltyStatementV2 (Cinc : ℝ) : Prop :=
  0 < Cinc → ∃ alphaMin eta Cfill Csmall a B D0 : ℝ,
    2 ≤ alphaMin ∧ 0 < eta ∧ eta < 1 ∧ 0 < Cfill ∧ 0 < Csmall ∧
    0 < a ∧ 0 < B ∧ 1 < D0 ∧
    ∀ p : Parameters, parametersValid p → alphaMin ≤ p.alpha → D0 ≤ density p →
    p.T ≤ 1 → radius p < 1/32 → Csmall*eta*p.alpha^3/(density p)^2 ≤ 1/4 →
    EnergyTargetStatement p (lowerConstant p.geometry) Cinc →
    FillingVectorStatement p eta Cfill →
    (∀ A k ψ, FillingIsometryStatement p A k ψ) →
    ∀ A phi Cphi, interiorSites p.geometry A → ShortageProfileStatementV2 p A phi Cphi →
      ShortagePenaltyStatement p A phi a B

def ShortageDifferentialStatementV2 (p : Parameters) (d : ThermalData p.geometry)
    (A : Finset Site) (phi : Point → ℝ) (apenalty B a Cphi : ℝ) : Prop :=
  parametersValid p → IsProbabilityMeasure (equilibriumLaw p d) →
    interiorSites p.geometry A → ShortageProfileStatementV2 p A phi Cphi →
    0 < a → 0 < apenalty → 0 < B →
    a*(B*p.alpha+Cphi+p.T) ≤ apenalty*p.alpha →
    ShortagePenaltyStatement p A phi apenalty B → DiagonalTiltStatement p d →
    (∀ lambda ∈ Icc (0 : ℝ) 1,
      Integrable (fun X => Real.exp (-2*lambda*particleSum phi X)) (equilibriumLaw p d) ∧
      0 < (∫ X, Real.exp (-2*lambda*particleSum phi X) ∂equilibriumLaw p d)) ∧
    ShortageDifferentialStatement p d A phi a

def LowMomentStatementV2 (p : Parameters) (d : ThermalData p.geometry)
    (A : Finset Site) (phi : Point → ℝ) (a Cphi : ℝ) : Prop :=
  parametersValid p → IsProbabilityMeasure (equilibriumLaw p d) →
    interiorSites p.geometry A → ShortageProfileStatementV2 p A phi Cphi → 0 < a →
    ShortageDifferentialStatement p d A phi a → DifferentialBarrierStatement →
    (∀ lambda ∈ Icc (0 : ℝ) 1,
      Integrable (fun X => Real.exp (-2*lambda*particleSum phi X)) (equilibriumLaw p d) ∧
      0 < (∫ X, Real.exp (-2*lambda*particleSum phi X) ∂equilibriumLaw p d)) →
    LowMomentStatement p d A phi a

theorem shortageProfile_forget_v2 (p : Parameters) (A : Finset Site) (phi : Point → ℝ) (C : ℝ)
    (h : ShortageProfileStatementV2 p A phi C) : ShortageProfileStatement p A phi C := by
  obtain ⟨_, chi, _, _, _, hs, _⟩ := h
  exact hs

theorem lowProfileSupply_forget_v2 (p : Parameters) (profile : Finset Site → Point → ℝ)
    (h : LowProfileSupplyStatementV2 p profile) : LowProfileSupplyStatement p profile := by
  obtain ⟨chi, C, _, _, _, hh⟩ := h
  intro A hA
  exact ⟨C, shortageProfile_forget_v2 p A (profile A) C (hh A hA).1, (hh A hA).2⟩

theorem lowProfileConstruction_v2 (p : Parameters) (hp : geometryValid p.geometry)
    (h : LowProfileConstructionStatementV2) :
    ∃ profile, LowProfileSupplyStatementV2 p profile := by
  obtain ⟨chi, C, hchi, hC, hh⟩ := h
  exact ⟨fun A => centralProfileV2 p.geometry A chi, chi, C, hchi, hC, fun _ => rfl, hh p hp⟩

theorem centralProfile_empty_v2 (g : Geometry) (chi : ℝ → ℝ) :
    centralProfileV2 g ∅ chi = fun _ => 0 := by
  funext x
  simp [centralProfileV2, centralRootV2]

theorem lowTail_from_certified_bound_v2 (p : Parameters) (d : ThermalData p.geometry)
    (A : Finset Site) (phi : Point → ℝ) (ell a C : ℝ)
    (hprofile : ShortageProfileStatementV2 p A phi C)
    (hmoment : LowMomentStatement p d A phi a)
    (hQ : Measurable (particleSum (j:=p.N) phi)) : lowTail p d ell (a-2*ell) A :=
  lowTail_from_moment p d A phi ell a C (shortageProfile_forget_v2 p A phi C hprofile) hmoment hQ

end SFLean.Full.Fix2.THM1
