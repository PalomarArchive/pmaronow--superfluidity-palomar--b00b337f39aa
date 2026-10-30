module

public import SFLean.Full.Contrib.CCAL.Model

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.Contrib.CCAL
open SFLean.Full.Thermal.Energy

/-- Translated cells of side l, on the entire coordinate space. -/
def gridCell (l : ℝ) (v : Site) : Set Point :=
  {x | ∀ c, (v c : ℝ)*l ≤ x c ∧ x c < ((v c : ℝ)+1)*l}

def gridIndex (l : ℝ) (x : Point) : Site := fun c => ⌊x c/l⌋

def gridCount {j : ℕ} (l : ℝ) (I : Finset (Fin j)) (v : Site) (X : Config j) : ℕ :=
  (I.filter fun i => gridIndex l (X i) = v).card

def gridPairs {j : ℕ} (l : ℝ) (I : Finset (Fin j)) (X : Config j) : ℝ :=
  ∑' v : Site, (gridCount l I v X : ℝ)*((gridCount l I v X : ℝ)-1)

def denseCells (U : Set Point) (l : ℝ) : Set Site :=
  {v | l^3/2 < (euclideanLaw (gridCell l v ∩ U)).toReal}

def denseCount {j : ℕ} (U : Set Point) (l : ℝ) (X : Config j) : ℕ :=
  (Finset.univ.filter fun i => gridIndex l (X i) ∈ denseCells U l).card

def denseMean (p : Parameters) (U : Set Point) (u : Jet p.geometry p.N) : ℝ :=
  vectorExpect u (fun X => (denseCount U (Real.rpow p.alpha (-(1/2) : ℝ)) X : ℝ))

/-- The count uses disjoint full cubes and the volume of U alone. -/
def DenseCellCountStatement : Prop :=
  ∀ (U : Set Point), geometryValid (.container U) → ∀ l : ℝ, 0 < l →
    (denseCells U l).Finite ∧
      ((denseCells U l).ncard : ℝ) ≤ 2*size (.container U)/l^3

/-- Scaled full-cube restriction; cubes may cross every component of the wall. -/
def GridCellEnergyStatement : Prop :=
  ∀ (U : Set Point), geometryValid (.container U) → ∀ r l : ℝ, 0 < r → 0 < l →
    ∀ j (I : Finset (Fin j)) (u : Jet (.container U) j),
      u ∈ formDomain (.container U) r j univ false →
      Integrable (fun X => gridPairs l I X*‖u.1 X‖^2) (configLaw (.container U) j) ∧
      cubeConstant*r/l^3*vectorExpect u (gridPairs l I) ≤ selectedKinetic I u

/-- Sparse cubes spend their zero-extension mass in the Poincare inequality. -/
def SparseMassStatement : Prop :=
  SparseCubePoincareStatement → ∀ (p : Parameters) (U : Set Point),
    p.geometry = .container U → parametersValid p → 1 ≤ p.alpha →
    ∀ u : Jet p.geometry p.N, u ∈ formDomain p.geometry (radius p) p.N univ false →
      ‖u.1‖ = 1 →
      Integrable (fun X => (denseCount U (Real.rpow p.alpha (-(1/2) : ℝ)) X : ℝ)*‖u.1 X‖^2)
        (configLaw p.geometry p.N) ∧
      0 ≤ denseMean p U u ∧ denseMean p U u ≤ (p.N : ℝ) ∧
      p.alpha*((p.N : ℝ)-denseMean p U u) ≤ kinetic u

/-- The dense-cube pair energy and Jensen, before combination with the sparse bound. -/
def DenseEnergyStatement : Prop :=
  DenseCellCountStatement → GridCellEnergyStatement →
    ∀ (p : Parameters) (U : Set Point), p.geometry = .container U →
      parametersValid p → 1 ≤ p.alpha →
      ∀ u : Jet p.geometry p.N, u ∈ formDomain p.geometry (radius p) p.N univ false →
        ‖u.1‖ = 1 →
        cubeConstant*p.alpha/(2*(p.N : ℝ))*(denseMean p U u)^2 -
          cubeConstant*Real.rpow p.alpha (5/2 : ℝ)/density p*denseMean p U u ≤ kinetic u

def volumeKineticBound : Prop :=
  ∀ (p : Parameters) (U : Set Point), p.geometry = .container U →
    parametersValid p → 1 ≤ p.alpha →
    ∀ u : Jet p.geometry p.N, u ∈ formDomain p.geometry (radius p) p.N univ false →
      ‖u.1‖ = 1 → globalCoefficient p*(p.N : ℝ) ≤ kinetic u

def VolumeKineticVectorStatement : Prop :=
  SparseMassStatement → DenseEnergyStatement → DenseCellCountStatement →
    GridCellEnergyStatement → volumeKineticBound

def GlobalKineticStatement : Prop :=
  volumeKineticBound →
  ∀ (p : Parameters) (U : Set Point), p.geometry = .container U →
    SFLean.Full.Fix2.THM1.ContainerGlobalKineticStatementV2 p

end SFLean.Full.Contrib.CCAL
