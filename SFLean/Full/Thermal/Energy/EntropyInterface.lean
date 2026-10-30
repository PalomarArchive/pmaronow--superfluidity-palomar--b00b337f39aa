module

public import SFLean.Full.Thermal.Energy.Insertion

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Thermal.Energy

def regionSize (g : Geometry) (O : Set Point) : ℝ :=
  (pointLaw g (physicalRegion g ∩ O)).toReal

def OneParticleHeatStatement (a C : ℝ) : Prop :=
  0 < a → ∀ g, geometryValid g → ∀ O : Set Point, IsOpen O →
    pointLaw g (physicalRegion g ∩ O) ≠ ⊤ → ∀ t : ℝ, 0 < t →
      (∑' k, heatWeight t⁻¹
        (minmaxOn (formDomain g 0 1 O true) (fun u => a * kinetic u) k)) ≤
      ENNReal.ofReal (C * regionSize g O * (zeroMode g + Real.rpow t (-3/2 : ℝ)))

def idealHeatSum (g : Geometry) (O : Set Point) (a T : ℝ) : ℝ≥0∞ :=
  ∑' k, heatWeight T (minmaxOn (formDomain g 0 1 O true) (fun u => a*kinetic u) k)

def idealGrandTerm (g : Geometry) (O : Set Point) (a T : ℝ) (m : ℕ) : ℝ :=
  (Real.exp (-(m+1 : ℝ))/(m+1 : ℝ)) * (idealHeatSum g O a (T/(m+1 : ℝ))).toReal

def IdealGrandTraceStatement (a C : ℝ) : Prop :=
  0 < a → ∀ g, geometryValid g → ∀ O : Set Point, IsOpen O →
    pointLaw g (physicalRegion g ∩ O) ≠ ⊤ → ∀ T : ℝ, 0 < T →
    (∀ m : ℕ, idealHeatSum g O a (T/(m+1 : ℝ)) ≠ ⊤) ∧
    Summable (idealGrandTerm g O a T) ∧
    (∑' m, idealGrandTerm g O a T m) ≤
      C * regionSize g O * (zeroMode g + Real.rpow T (3/2 : ℝ))

def KineticEntropyStatement (a C : ℝ) : Prop :=
  0 < a → ∀ g, geometryValid g → ∀ r j O (σ : State g j), IsOpen O →
    pointLaw g (physicalRegion g ∩ O) ≠ ⊤ →
    stateValid r O σ → finiteKinetic σ → ∀ T : ℝ, 0 < T →
      finiteEntropy σ ∧
      -T*(j : ℝ) - C*T*regionSize g O*(zeroMode g + Real.rpow T (3/2 : ℝ)) ≤
        a*stateKinetic σ - T*entropy σ

def SSAStatement (p : Parameters) : Prop :=
  ∀ j m (hm : 1 ≤ m) (hmj : m < j), ∀ σ : State p.geometry j,
    stateValid (radius p) univ σ → finiteKinetic σ →
    ∀ (rhoLower : State p.geometry (m-1)) (ρ : State p.geometry m)
      (rhoUpper : State p.geometry (m+1)),
      coordinateMarginal (by omega : m-1 ≤ j) σ rhoLower →
      coordinateMarginal (by omega : m ≤ j) σ ρ →
      coordinateMarginal (by omega : m+1 ≤ j) σ rhoUpper →
      stateValid (radius p) univ rhoLower → stateValid (radius p) univ ρ →
      stateValid (radius p) univ rhoUpper →
      finiteEntropy rhoLower → finiteEntropy ρ → finiteEntropy rhoUpper →
        entropy rhoUpper + entropy rhoLower ≤ 2*entropy ρ

def EntropyPerParticleStatement (p : Parameters) : Prop :=
  ∀ j i (hi : i ≤ j), 0 < i → ∀ σ : State p.geometry j,
    stateValid (radius p) univ σ → finiteKinetic σ → finiteEntropy σ →
    ∃ ρ : State p.geometry i, stateValid (radius p) univ ρ ∧ finiteKinetic ρ ∧
      finiteEntropy ρ ∧ coordinateMarginal hi σ ρ ∧
      (j : ℝ)*stateKinetic ρ = (i : ℝ)*stateKinetic σ ∧
      (i : ℝ)*entropy σ ≤ (j : ℝ)*entropy ρ

end SFLean.Full.Thermal.Energy
