module

public import SFLean.Full.Routes.StabilityNodes
public import Mathlib.Topology.Order.Basic

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped ENNReal BigOperators Classical Topology
namespace SFLean.Full.Routes

def pointDistance {K : ℕ} (x : Cell K) (Q : List (Cell K)) : ℕ :=
  (Q.map (dist x)).foldl min (dist x (atCell Q 0))

def admissible {K : ℕ} (Rc : ℕ) (P Q : List (Cell K)) (F : Finset (Cell K)) : Prop :=
  connected Rc (F : Set (Cell K)) ∧
    (∃ x ∈ F, x ∈ near Rc (cells P)) ∧ (∃ x ∈ F, x ∈ near Rc (cells Q))

def activity {K : ℕ} (Rc : ℕ) (P Q : List (Cell K)) (p c : ℝ)
    (F : Finset (Cell K)) : ℝ :=
  if admissible Rc P Q F then (p*Real.exp c)^F.card else 0

def ComponentExpansionStatement : Prop :=
  ∀ K Rc (P Q : List (Cell K)) (V : Finset (Cell K)) (c : ℝ),
    validPeriod K → 1 ≤ Rc → 0 ≤ c →
    ENNReal.ofReal (Real.exp (c * overlap Rc V P Q)) ≤
      ∑' fs : Finset (Finset (Cell K)),
        if (∀ F ∈ fs, admissible Rc P Q F) ∧
            (fs : Set (Finset (Cell K))).Pairwise (fun F G => Disjoint F G) ∧
            (fs.biUnion id) ⊆ V then
          ∏ F ∈ fs, ENNReal.ofReal (Real.exp (c*F.card)) else 0

def DisjointRarityExpectationStatement : Prop :=
  ∀ K Rc (P Q : List (Cell K)) (ν : Measure (Finset (Cell K))) (p c : ℝ),
    IsProbabilityMeasure ν → 0 ≤ p → 0 ≤ c → rare ν p →
    (∫⁻ V, (∑' fs : Finset (Finset (Cell K)),
        if (∀ F ∈ fs, admissible Rc P Q F) ∧
            (fs : Set (Finset (Cell K))).Pairwise (fun F G => Disjoint F G) ∧
            (fs.biUnion id) ⊆ V then
          ∏ F ∈ fs, ENNReal.ofReal (Real.exp (c*F.card)) else 0) ∂ν) ≤
      ∑' fs : Finset (Finset (Cell K)),
        ∏ F ∈ fs, ENNReal.ofReal (activity Rc P Q p c F)

def CountableProductBoundStatement : Prop :=
  ∀ K Rc (P Q : List (Cell K)) (p c : ℝ), 0 ≤ p → 0 ≤ c →
    Summable (activity Rc P Q p c) →
    (∑' fs : Finset (Finset (Cell K)),
      ∏ F ∈ fs, ENNReal.ofReal (activity Rc P Q p c F)) ≤
        ENNReal.ofReal (Real.exp (∑' F, activity Rc P Q p c F))

def AnimalAssignmentStatement : Prop :=
  ∀ K Rc (P Q : List (Cell K)) (F : Finset (Cell K)),
    validPeriod K → 1 ≤ Rc → Q ≠ [] → admissible Rc P Q F →
    ∃ z ∈ P, ∃ x ∈ F, dist z x ≤ Rc ∧ pointDistance z Q ≤ Rc*(F.card+1)

def AnimalActivityCountStatement : Prop :=
  ∀ K Rc (P Q : List (Cell K)) (p c : ℝ),
    validPeriod K → 1 ≤ Rc → P ≠ [] → Q ≠ [] → 0 ≤ p → 0 ≤ c →
    qvalue Rc p c ≤ Real.exp (-2) →
    Summable (activity Rc P Q p c) ∧
    (∑' F, activity Rc P Q p c F) ≤
      (2*(Rc:ℝ)+1)^3 * (P.map fun z =>
        ∑' m : ℕ, if pointDistance z Q ≤ Rc*(m+2) then (qvalue Rc p c)^(m+1) else 0).sum

def SoftGeometricSeriesStatement : Prop :=
  ∀ Rc d (q : ℝ), 1 ≤ Rc → 0 ≤ q → q ≤ Real.exp (-2) →
    Summable (fun m : ℕ => if d ≤ Rc*(m+2) then q^(m+1) else (0:ℝ)) ∧
    (∑' m : ℕ, if d ≤ Rc*(m+2) then q^(m+1) else (0:ℝ)) ≤
      Real.exp 1 * Real.sqrt q / (1-Real.sqrt q) * Real.exp (-(d:ℝ)/Rc)

def ActivitySoftBoundStatement : Prop :=
  ∀ K Rc (P Q : List (Cell K)) (p c : ℝ),
    validPeriod K → 1 ≤ Rc → P ≠ [] → Q ≠ [] → 0 ≤ p → 0 ≤ c →
    qvalue Rc p c ≤ Real.exp (-2) →
    Summable (activity Rc P Q p c) ∧
    (∑' F, activity Rc P Q p c F) ≤ zeta Rc p c * softContact Rc P Q

def EnvironmentStatement : Prop :=
  ∀ K Rc (P Q : List (Cell K)) (ν : Measure (Finset (Cell K))) (p c : ℝ),
    validPeriod K → 1 ≤ Rc → closed P → closed Q → 0 < P.length → 0 < Q.length →
    IsProbabilityMeasure ν → 0 ≤ p → 0 ≤ c → rare ν p →
    qvalue Rc p c ≤ Real.exp (-2) →
    (∫⁻ V, ENNReal.ofReal (Real.exp (c*overlap Rc V P Q)) ∂ν) ≤
      ENNReal.ofReal (Real.exp (zeta Rc p c * softContact Rc P Q))

def EnvironmentAssemblyStatement : Prop :=
  ComponentExpansionStatement → DisjointRarityExpectationStatement →
    CountableProductBoundStatement → ActivitySoftBoundStatement → EnvironmentStatement

def ZetaLimitStatement : Prop :=
  ∀ Rc, 1 ≤ Rc → ∀ c : ℝ, 0 ≤ c →
    Tendsto (fun p : ℝ => zeta Rc p c) (nhdsWithin 0 (Set.Ici 0)) (𝓝 0)

def ZetaWindowStatement : Prop :=
  ∀ Rc, 1 ≤ Rc → ∀ c ξ : ℝ, 0 ≤ c → 0 < ξ →
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p, 0 ≤ p → p ≤ p₀ →
      qvalue Rc p c ≤ Real.exp (-2) ∧ 0 ≤ zeta Rc p c ∧ 2*zeta Rc p c ≤ ξ

def TiltAveragingStatement : Prop :=
  letI : (K : ℕ) → MeasurableSpace (List (Cell K)) := fun _ => ⊤
  EnvironmentStatement → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    K R Rc (P Q : Ω → List (Cell K)) (ν : Measure (Finset (Cell K))) (p c ε : ℝ),
    validPeriod K → 1 ≤ Rc → IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    Measurable P → Measurable Q →
    (∀ ω, closed (P ω) ∧ closed (Q ω) ∧ 0 < (P ω).length ∧ 0 < (Q ω).length) →
    0 ≤ p → 0 ≤ c → 0 ≤ ε → rare ν p → qvalue Rc p c ≤ Real.exp (-2) →
    (∫⁻ V, ∫⁻ ω, ENNReal.ofReal (Real.exp (ε*encounter R (P ω) (Q ω) +
      c*overlap Rc V (P ω) (Q ω))) ∂μ ∂ν) ≤
    ∫⁻ ω, ENNReal.ofReal (Real.exp (ε*encounter R (P ω) (Q ω) +
      zeta Rc p c * softContact Rc (P ω) (Q ω))) ∂μ

def MomentCauchyStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (J S : Ω → ℝ) (κ ξ C scale ε a : ℝ),
    IsProbabilityMeasure μ → Measurable J → Measurable S →
    (∀ ω, 0 ≤ J ω ∧ 0 ≤ S ω) → 0 < κ → 0 < ξ → 0 ≤ C → 0 < scale →
    0 ≤ ε → 0 ≤ a → 2*ε ≤ κ → 2*a ≤ ξ → momentBound μ J S κ ξ C scale →
    (∫⁻ ω, ENNReal.ofReal (Real.exp (ε*J ω+a*S ω)) ∂μ) ≤ ENNReal.ofReal (1+C/scale)

def commonMoments (R Rc : ℕ) (κ ξ C : ℝ) : Prop :=
  (∀ K, 20 ≤ K → momentBound ((windingLaw K).prod (windingLaw K))
    (fun z => encounter R (winding K z.1) (winding K z.2))
    (fun z => softContact Rc (winding K z.1) (winding K z.2)) κ ξ C K) ∧
  (∀ H, 2^14 ≤ H → ∀ x, momentBound ((areaLaw H).prod (areaLaw H))
    (fun z => encounter R (polygon H x z.1) (polygon H x z.2))
    (fun z => softContact Rc (polygon H x z.1) (polygon H x z.2)) κ ξ C H)

def finalConditions (R Rc : ℕ) (κ ξ C p c ε : ℝ) : Prop :=
  1 ≤ Rc ∧ κ ∈ Set.Ioc 0 1 ∧ ξ ∈ Set.Ioc 0 1 ∧ 0 ≤ C ∧
    commonMoments R Rc κ ξ C ∧ 0 ≤ p ∧ 0 ≤ c ∧ 0 ≤ ε ∧
    2*ε ≤ κ ∧ qvalue Rc p c ≤ Real.exp (-2) ∧ 2*zeta Rc p c ≤ ξ

def FinalRoutesStatement : Prop :=
  ∀ R Rc (κ ξ C p c ε : ℝ), finalConditions R Rc κ ξ C p c ε →
  (∀ K, 20 ≤ K → ∀ ν : Measure (Finset (Cell K)), IsProbabilityMeasure ν → rare ν p →
    (∫⁻ V, ∫⁻ z, ENNReal.ofReal (Real.exp (ε*encounter R (winding K z.1) (winding K z.2) +
      c*overlap Rc V (winding K z.1) (winding K z.2)))
      ∂((windingLaw K).prod (windingLaw K)) ∂ν) ≤ ENNReal.ofReal (1+C/K)) ∧
  (∀ H, 2^14 ≤ H → ∀ x (ν : Measure (Finset Vertex)), IsProbabilityMeasure ν → rare ν p →
    (∫⁻ V, ∫⁻ z, ENNReal.ofReal (Real.exp (ε*encounter R (polygon H x z.1) (polygon H x z.2) +
      c*overlap Rc V (polygon H x z.1) (polygon H x z.2)))
      ∂((areaLaw H).prod (areaLaw H)) ∂ν) ≤ ENNReal.ofReal (1+C/H))

def FinalAssemblyStatement : Prop :=
  EnvironmentStatement → TiltAveragingStatement → MomentCauchyStatement →
    SeedLawsStatement → NominalGeometryStatement → StatisticsMeasurableStatement → FinalRoutesStatement

end SFLean.Full.Routes
