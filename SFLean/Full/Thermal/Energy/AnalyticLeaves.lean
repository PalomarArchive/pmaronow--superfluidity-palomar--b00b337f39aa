module

public import SFLean.Full.Thermal.Energy.Frame
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import OAI.Analysis.HardSphere.Operators.KilledTransitionFormHeat

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Thermal.Energy

def DerivativeClosabilityStatement : Prop :=
  ∀ g, geometryValid g → ∀ r j O b (u : ℕ → Jet g j) (v : Jet g j),
    (∀ n, u n ∈ smoothCore g r j O b) → Tendsto u atTop (𝓝 v) → v.1 = 0 → v.2 = 0

def LocalRellichStatement : Prop :=
  ∀ j c l, 0 < l → IsCompact (closure (Prod.fst ''
    {u : CubeJet j c l | u ∈ cubeH1 j c l ∧ ‖u.1‖^2 + ∑ p : Direction j, ‖u.2 p‖^2 ≤ 1}))

def ContainerRestrictionStatement : Prop :=
  ∀ U : Set Point, IsOpen U → Bornology.IsBounded U → ∀ r j,
    ∃ c : Point, ∃ l : ℝ, 0 < l ∧ U ⊆ cube c l ∧
      ∃ R : Jet (.container U) j →L[ℂ] CubeJet j c l,
        ∀ u ∈ formDomain (.container U) r j univ false,
          R u ∈ cubeH1 j c l ∧ ‖(R u).1‖ = ‖u.1‖ ∧
          (∑ p : Direction j, ‖(R u).2 p‖^2) = kinetic u

def TorusJetIdentificationStatement : Prop :=
  ∀ L : OAI.HardSphere.Length, ∀ r j,
    ∃ U : Scalar (.torus L) j ≃ₗᵢ[ℂ] OAI.HardSphere.ScalarL2 j L,
    ∃ J : Jet (.torus L) j ≃L[ℂ] OAI.HardSphere.Jet j L,
      (∀ u, (J u).1 = U u.1 ∧ OAI.HardSphere.energy (J u) = kinetic u) ∧
      ∀ u, u ∈ formDomain (.torus L) r j univ false ↔
        J u ∈ OAI.HardSphere.dirichletDomain j L r

structure SpectralWitness (g : Geometry) where
  value : (j : ℕ) → (Point → ℝ) → ℕ → ℝ
  vector : (j : ℕ) → (Point → ℝ) → ℕ → Jet g j

def WeakEigenbasisStatement (p : Parameters) (e : SpectralWitness p.geometry) : Prop :=
  ∀ j, 0 < j → nonzeroSector p.geometry (radius p) j → ∀ W, boundedField W →
    Monotone (e.value j W) ∧ Tendsto (e.value j W) atTop atTop ∧
    Orthonormal ℂ (fun k => (e.vector j W k).1) ∧
    closure (Submodule.span ℂ (Set.range (fun k => (e.vector j W k).1)) : Set (Scalar p.geometry j)) =
      scalarCarrier p.geometry (radius p) j true ∧
    ∀ k, weakEigenvector p.geometry (radius p) j W (e.value j W k) (e.vector j W k)

def MinmaxIdentificationStatement (p : Parameters) (e : SpectralWitness p.geometry) : Prop :=
  WeakEigenbasisStatement p e → ∀ j, 0 < j → nonzeroSector p.geometry (radius p) j →
    ∀ W, boundedField W → ∀ k,
      spectralLevel p.geometry (radius p) j W k = (e.value j W k : EReal)

def HeatComparisonStatement (p : Parameters) (C : ℝ) : Prop :=
  ∀ j W M, boundedField W → (∀ x, W x ≤ M) → 0 ≤ M →
    partition p j W ≤ ENNReal.ofReal (Real.exp ((j : ℝ)*M/p.T) *
      (C*size p.geometry*(zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ)))^j)

def WeightedHeatMomentStatement (p : Parameters) (e : SpectralWitness p.geometry) : Prop :=
  ∀ j, 0 < j → nonzeroSector p.geometry (radius p) j → ∀ W, boundedField W →
    Summable (fun k => Real.exp (-e.value j W k/p.T) * |e.value j W k|)

def StateOperatorStatement : Prop :=
  ∀ g r j O (σ : State g j), stateValid r O σ →
    ∃ A : OAI.HardSphere.Density.Operator (Scalar g j),
      ∀ u v : Scalar g j, inner ℂ u (A.toCLM v) = statePair σ u v

def hilbertCarrier (g : Geometry) (r : ℝ) (j : ℕ) : Submodule ℂ (Scalar g j) :=
  (Submodule.span ℂ (Prod.fst '' formDomain g r j univ true)).topologicalClosure

def HamiltonianStatement (p : Parameters) : Prop :=
  ∀ j W, boundedField W →
    let H := hilbertCarrier p.geometry (radius p) j
    letI : IsClosed (H : Set (Scalar p.geometry j)) := Submodule.isClosed_topologicalClosure _
    letI : CompleteSpace H := inferInstance
    ∃ A : H →ₗ.[ℂ] H, IsSelfAdjoint A ∧
      ∀ (u f : H), (∃ hu : u ∈ A.domain, A ⟨u, hu⟩ = f) ↔
        ∃ v ∈ formDomain p.geometry (radius p) j univ true, v.1 = u.val ∧
          ∀ w ∈ formDomain p.geometry (radius p) j univ true,
            formPair W w v = inner ℂ w.1 f.val

def PureSliceStatement (p : Parameters) : Prop :=
  ∀ j i (hi : i ≤ j) (u : Jet p.geometry j),
    u ∈ formDomain p.geometry (radius p) j univ true →
    ∃ v : Config (j-i) → Jet p.geometry i,
      AEStronglyMeasurable v (configLaw p.geometry (j-i)) ∧
      Integrable (fun Y => ‖(v Y).1‖^2) (configLaw p.geometry (j-i)) ∧
      Integrable (fun Y => kinetic (v Y)) (configLaw p.geometry (j-i)) ∧
      (∀ᵐ Y ∂configLaw p.geometry (j-i),
        v Y ∈ formDomain p.geometry (radius p) i univ true ∧
        ∀ᵐ X ∂configLaw p.geometry i, (v Y).1 X = u.1 (joinConfig hi X Y)) ∧
      (∫ Y, ‖(v Y).1‖^2 ∂configLaw p.geometry (j-i)) = ‖u.1‖^2 ∧
      (∫ Y, kinetic (v Y) ∂configLaw p.geometry (j-i)) =
        selectedKinetic (Finset.univ.filter (fun k : Fin j => k.val < i)) u

def DensityCompactnessStatement : Prop :=
  ∀ g j (A : OAI.HardSphere.Density.Operator (Scalar g j)), IsCompactOperator A.toCLM

def DensitySpectralizationStatement : Prop :=
  ∀ g j (A : OAI.HardSphere.Density.Operator (Scalar g j)),
    ∃ σ : State g j, spectralStateValid σ ∧
      ∀ u v : Scalar g j, statePair σ u v = inner ℂ u (A.toCLM v)

def DonorHeatIdentificationStatement : Prop :=
  ∀ (j : ℕ) (L : OAI.HardSphere.Length) (r t : ℝ), 0 < t →
    OAI.HardSphere.killedTransition j L r t = OAI.HardSphere.formHeat j L r t

theorem donorHeatIdentification : DonorHeatIdentificationStatement := by
  intro j L r t ht
  exact OAI.HardSphere.killedTransition_eq_formHeat j L r ht

end SFLean.Full.Thermal.Energy
