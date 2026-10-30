module

public import SFLean.Full.Routes.ProbabilityNodes

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Routes

def WindingClosureStatement : Prop :=
  ∀ K, 20 ≤ K → ∀ ω : WindingSeed K,
    closed (winding K ω) ∧ K ≤ (winding K ω).length ∧ (winding K ω).length ≤ 3*K

def WindingHomologyStatement : Prop :=
  ∀ K, 20 ≤ K → ∀ ω : WindingSeed K, ∀ i : Fin 3,
    homology (winding K ω) i = if i = 0 then 1 else 0

def WindingLevelsStatement : Prop :=
  ∀ K, 20 ≤ K → ∀ ω : WindingSeed K,
    (∀ t : ZMod K, ((winding K ω).filter fun z => z.coord 0 = t).length ≤ 3) ∧
    (∀ z ∈ windingLift K ω, ∃ t ≤ K, intCoord z 0 = t ∧ dist z (windingBase K ω t) ≤ 1)

def AreaClosureStatement : Prop :=
  ∀ H, 2^14 ≤ H → ∀ x (ω : AreaSeed H),
    closed (polygon H x ω) ∧ (polygon H x ω).length ≤ 20*(H/64) ∧
    (∀ b : Fin 4, anchor H x ω b ∈ polygon H x ω) ∧
    [anchor H x ω 0, anchor H x ω 1, anchor H x ω 2, anchor H x ω 3].Sublist (polygon H x ω)

def AreaSimplicityStatement : Prop :=
  ∀ H, 2^14 ≤ H → ∀ x (ω : AreaSeed H), (polygon H x ω).Nodup

def AreaLevelsStatement : Prop :=
  ∀ H, 2^14 ≤ H → ∀ x (ω : AreaSeed H),
    (∀ t : ℤ, ((polygon H x ω).filter fun z => intCoord z 0 = t).length ≤ 10) ∧
    (∀ b : Fin 4, ∀ s < H/64, ∀ z ∈ (refine (areaBase H ω b s)
      (areaBase H ω b (s+1))).drop 1, dist z (areaBase H ω b (s+1)) ≤ 3)

def AreaNominalAreaStatement : Prop :=
  ∀ H, 2^14 ≤ H → ∀ x (ω : AreaSeed H),
    (63:ℝ)/16 * (H/64:ℕ)^2 - 4*(H/64:ℕ) ≤ area (polygon H x ω)

def AreaMarginStatement : Prop :=
  ∀ H, 2^14 ≤ H → ∀ x (ω : AreaSeed H),
    ∀ z ∈ polygon H x ω, ∀ y, y ∉ cube H x → (H:ℝ)/4 ≤ dist z y

def NominalGeometryStatement : Prop :=
  (∀ K, 20 ≤ K → ∀ ω, windingGeometry K ω) ∧
  (∀ H, 2^14 ≤ H → ∀ x ω, areaGeometry H x ω)

theorem nominalGeometry (hw : WindingClosureStatement) (hh : WindingHomologyStatement)
    (hl : WindingLevelsStatement) (ha : AreaClosureStatement) (hs : AreaSimplicityStatement)
    (hal : AreaLevelsStatement) (har : AreaNominalAreaStatement) (hm : AreaMarginStatement) :
    NominalGeometryStatement := by
  constructor
  · intro K hK ω
    obtain ⟨hc,hlo,hhi⟩ := hw K hK ω
    exact ⟨hc,hlo,hhi,hh K hK ω,(hl K hK ω).1,(hl K hK ω).2⟩
  · intro H hH x ω
    obtain ⟨hc,hlen,hanchors,horder⟩ := ha H hH x ω
    exact ⟨hc,hs H hH x ω,hlen,hanchors,horder,(hal H hH x ω).1,
      (hal H hH x ω).2,har H hH x ω,hm H hH x ω⟩

def levelTestBounds {K : ℕ} (R Rc : ℕ) (P : List (Cell K))
    (b : ℝ) : Prop :=
  (∀ z, 0 ≤ hardTest R P z ∧ hardTest R P z ≤ b*(2*(R:ℝ)+1)) ∧
  (∀ z, 0 ≤ softTest Rc P z ∧ softTest Rc P z ≤ 2*b*((Rc:ℝ)+1))

def WindingPointwiseTestsStatement : Prop :=
  ∀ R Rc K, 1 ≤ Rc → 20 ≤ K → ∀ ω : WindingSeed K,
    levelTestBounds (R+1) Rc (winding K ω) 3 ∧
    ∀ t : ZMod K,
    (∑ w : Fin 2 → Fin K, hardTest (R+1) (winding K ω)
      ⟨![t,((w 0).val : ZMod K),((w 1).val : ZMod K)]⟩) ≤ 3*(2*(R:ℝ)+3)^3

def AreaPointwiseTestsStatement : Prop :=
  ∀ R Rc H, 1 ≤ Rc → 2^14 ≤ H → ∀ x (ω : AreaSeed H),
    levelTestBounds (R+3) Rc (polygon H x ω) 10 ∧
    ∀ t : ℤ,
    Summable (fun w : Fin 2 → ℤ => hardTest (R+3) (polygon H x ω) (ofInt ![t,w 0,w 1])) ∧
    (∑' w : Fin 2 → ℤ, hardTest (R+3) (polygon H x ω) (ofInt ![t,w 0,w 1])) ≤
      10*(2*(R:ℝ)+7)^3

def SoftTestSummationStatement : Prop :=
  ∀ Rc, 1 ≤ Rc → ∃ C : ℝ, 0 ≤ C ∧
    (∀ K, 20 ≤ K → ∀ ω : WindingSeed K, ∀ t : ZMod K,
      (∑ w : Fin 2 → Fin K, softTest Rc (winding K ω) ⟨![t,((w 0).val : ZMod K),((w 1).val : ZMod K)]⟩) ≤ C) ∧
    (∀ H, 2^14 ≤ H → ∀ x (ω : AreaSeed H), ∀ t : ℤ,
      Summable (fun w : Fin 2 → ℤ => softTest Rc (polygon H x ω) (ofInt ![t,w 0,w 1])) ∧
      (∑' w : Fin 2 → ℤ, softTest Rc (polygon H x ω) (ofInt ![t,w 0,w 1])) ≤ C)

def WindingConditionalStepStatement : Prop :=
  ∀ R Rc, 1 ≤ Rc → ∃ C : ℝ, 0 ≤ C ∧ ∀ K, 20 ≤ K →
    let T := windingTests K R Rc
    let μ := (windingLaw K).prod (windingLaw K)
    ∀ u v, u < v → v ≤ T.horizon → ∀ᵐ z ∂μ,
      condExp (T.past u) μ (T.hard v) z + condExp (T.past u) μ (T.soft v) z ≤
        C*((v-u:ℕ):ℝ)^(-(3:ℝ)/2)

def AreaConditionalStepStatement : Prop :=
  ∀ R Rc, 1 ≤ Rc → ∃ C : ℝ, 0 ≤ C ∧ ∀ H, 2^14 ≤ H → ∀ x,
    let T := areaTests H R Rc x
    let μ := (areaLaw H).prod (areaLaw H)
    ∀ u v, u < v → v ≤ T.horizon → ∀ᵐ z ∂μ,
      condExp (T.past u) μ (T.hard v) z + condExp (T.past u) μ (T.soft v) z ≤
        C*((v-u:ℕ):ℝ)^(-(3:ℝ)/2)

def WindingFutureAssemblyStatement : Prop :=
  WindingPointwiseTestsStatement → SoftTestSummationStatement →
    WindingConditionalStepStatement → WindingTestFutureStatement

def AreaFutureAssemblyStatement : Prop :=
  AreaPointwiseTestsStatement → SoftTestSummationStatement →
    AreaConditionalStepStatement → AreaTestFutureStatement

def NominalAssemblyStatement : Prop :=
  ExcessStatement → TestTransferStatement → SeedLawsStatement → StatisticsMeasurableStatement →
    WindingTestDominanceStatement → AreaTestDominanceStatement →
    WindingTestFutureStatement → AreaTestFutureStatement →
    WindingRootMeanStatement → AreaRootMeanStatement → NominalMomentsStatement

def PropRoutesNominalStatement : Prop := NominalGeometryStatement ∧ NominalMomentsStatement

theorem propRoutesNominal (hg : NominalGeometryStatement) (hp : NominalMomentsStatement) :
    PropRoutesNominalStatement := ⟨hg,hp⟩

end SFLean.Full.Routes
