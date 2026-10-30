module

public import SFLean.Full.Thermal.Energy.Foundations
public import OAI.Analysis.HardSphere.Geometry.CubeCell
public import OAI.Analysis.HardSphere.Geometry.GridActivePenalty

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Thermal.Energy

abbrev Site := Fin 3 → ℤ

def cubeConstant : ℝ := 1 / (64 * Real.sqrt 3)
def nearConstant : ℝ := 27 / (262144 * Real.sqrt 3)

def siteValid (g : Geometry) (v : Site) : Prop :=
  match g with
  | .torus L => ∀ c, 0 ≤ v c ∧ (v c : ℝ) < L.val
  | .container _ => True

def cellIndex (g : Geometry) (x : Point) : Site :=
  match g with
  | .torus L => fun c => ⌊x c + 1/2⌋ % ⌊L.val⌋
  | .container _ => fun c => ⌊x c + 1/2⌋

def sitePoint (v : Site) : Point := fun c => (v c : ℝ)

def cellCount {j : ℕ} (g : Geometry) (I : Finset (Fin j)) (v : Site) (X : Config j) : ℕ :=
  (I.filter (fun i => cellIndex g (X i) = v)).card

def pairCount {j : ℕ} (g : Geometry) (I : Finset (Fin j)) (X : Config j) : ℝ :=
  ∑' v : Site, (cellCount g I v X : ℝ) * ((cellCount g I v X : ℝ) - 1)

def nearCount {j : ℕ} (g : Geometry) (I : Finset (Fin j)) (s : ℝ) (X : Config j) : ℕ :=
  (I.filter (fun i => ∃ k ∈ I, k ≠ i ∧ distance g (X i) (X k) ≤ 2*s)).card

def vectorExpect {g : Geometry} {j : ℕ} (u : Jet g j) (f : Config j → ℝ) : ℝ :=
  ∫ X, f X * ‖u.1 X‖ ^ 2 ∂configLaw g j

def cube (c : Point) (l : ℝ) : Set Point :=
  {x | ∀ a, c a ≤ x a ∧ x a ≤ c a + l}

def cubeLaw (j : ℕ) (c : Point) (l : ℝ) : Measure (Config j) :=
  Measure.pi (fun _ => euclideanLaw.restrict (cube c l))

abbrev CubeScalar (j : ℕ) (c : Point) (l : ℝ) := Lp ℂ 2 (cubeLaw j c l)
abbrev CubeJet (j : ℕ) (c : Point) (l : ℝ) :=
  CubeScalar j c l × (Direction j → CubeScalar j c l)

def cubeH1 (j : ℕ) (c : Point) (l : ℝ) : Set (CubeJet j c l) :=
  closure {u | ∃ f : Config j → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f ∧
    ∃ hf : MemLp f 2 (cubeLaw j c l),
    ∃ hd : ∀ p, MemLp (derivative j f p) 2 (cubeLaw j c l),
      u = (hf.toLp f, fun p => (hd p).toLp (derivative j f p))}

def CubeRayStatement : Prop :=
  ∀ c l r, 0 < l → 0 < r → ∀ y ∈ cube c l, ∀ u : CubeJet 1 c l,
    u ∈ cubeH1 1 c l →
    (∀ᵐ X ∂cubeLaw 1 c l,
      distance (.container univ) (X 0) y ≤ r → u.1 X = 0) →
    ‖u.1‖ ^ 2 ≤ Real.sqrt 3 * l ^ 3 / r * ∑ p : Direction 1, ‖u.2 p‖ ^ 2

def CubeSubdivisionStatement : Prop :=
  ∀ j c l r, 0 < l → 0 < r → ∀ u : CubeJet j c l,
    u ∈ cubeH1 j c l →
    (∀ᵐ X ∂cubeLaw j c l, ∀ i k, i ≠ k →
      distance (.container univ) (X i) (X k) ≤ r → u.1 X = 0) →
    cubeConstant * r / l ^ 3 * (j : ℝ) * ((j : ℝ)-1) * ‖u.1‖ ^ 2 ≤
      ∑ p : Direction j, ‖u.2 p‖ ^ 2

def CellEnergyStatement : Prop :=
  ∀ g, geometryValid g → ∀ r j I (u : Jet g j), 0 < r →
    u ∈ formDomain g r j univ false →
    Integrable (fun X => pairCount g I X * ‖u.1 X‖ ^ 2) (configLaw g j) ∧
    cubeConstant * r * vectorExpect u (pairCount g I) ≤ selectedKinetic I u

def NearEnergyStatement : Prop :=
  ∀ g, geometryValid g → ∀ r s j I (u : Jet g j), 0 < r → r < s → s < 1 →
    u ∈ formDomain g r j univ false →
    Integrable (fun X => (nearCount g I s X : ℝ) * ‖u.1 X‖ ^ 2) (configLaw g j) ∧
    nearConstant * r / s ^ 3 * vectorExpect u (fun X => nearCount g I s X) ≤
      selectedKinetic I u

def TorusGlobalKineticStatement (p : Parameters) : Prop :=
  ∀ L, p.geometry = .torus L → ∀ σ : State p.geometry p.N,
    stateValid (radius p) univ σ → finiteKinetic σ →
    cubeConstant * p.alpha * (1 - (density p)⁻¹) * (p.N : ℝ) ≤ stateKinetic σ

def SparseCubePoincareStatement : Prop :=
  ∀ c l, 0 < l → ∀ E : Set (Config 1), MeasurableSet E →
    cubeLaw 1 c l univ / 2 ≤ cubeLaw 1 c l E →
    ∀ u : CubeJet 1 c l, u ∈ cubeH1 1 c l →
    (∀ᵐ X ∂(cubeLaw 1 c l).restrict E, u.1 X = 0) →
    ‖u.1‖ ^ 2 ≤ 3 * l ^ 2 / Real.pi ^ 2 * ∑ p : Direction 1, ‖u.2 p‖ ^ 2

def ContainerGlobalKineticStatement (p : Parameters) : Prop :=
  ∀ U, p.geometry = .container U → ∀ σ : State p.geometry p.N,
    stateValid (radius p) univ σ → finiteKinetic σ →
    (3 * cubeConstant / 16 * p.alpha - cubeConstant / 2 *
      Real.rpow p.alpha (5/2 : ℝ) / density p) * (p.N : ℝ) ≤ stateKinetic σ

def DonorCellStatement : Prop :=
  ∀ (n K : ℕ) (L : OAI.HardSphere.Length) (a : ℝ)
    (hL : L.val = (K : ℝ)), 0 < a → ∀ u : OAI.HardSphere.Jet n L,
    u ∈ OAI.HardSphere.dirichletDomain n L a →
    OAI.HardSphere.unitCellPenalty hL a u.1 ≤ OAI.HardSphere.energy u

theorem donorCell : DonorCellStatement := by
  intro n K L a hL ha u hu
  exact OAI.HardSphere.dirichlet_cell_energy hL ha u hu

end SFLean.Full.Thermal.Energy
