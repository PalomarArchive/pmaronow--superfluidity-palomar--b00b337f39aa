module

public import SFLean.Full.Thermal.Energy.States
public import OAI.Analysis.HardSphere.FormDomain.HilbertJet
public import OAI.Analysis.HardSphere.Density.DensityOperators

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Thermal.Energy

def FormLinearityStatement : Prop :=
  ∀ (g : Geometry) (r : ℝ) (j : ℕ) (O : Set Point) (b : Bool),
    ∃ E : Submodule ℂ (Jet g j), (E : Set (Jet g j)) = formDomain g r j O b

def ScalarInjectivityStatement : Prop :=
  ∀ (g : Geometry), geometryValid g → ∀ r j O b (u v : Jet g j),
    u ∈ formDomain g r j O b → v ∈ formDomain g r j O b → u.1 = v.1 → u = v

def scalarCarrier (g : Geometry) (r : ℝ) (j : ℕ) (b : Bool) : Set (Scalar g j) :=
  closure (Prod.fst '' formDomain g r j univ b)

def physicalScalar (g : Geometry) (r : ℝ) (j : ℕ) (b : Bool) : Set (Scalar g j) :=
  {f | (∀ᵐ X ∂configLaw g j, X ∉ allowed g r j univ → f X = 0) ∧
    (b = true → ∀ π : Equiv.Perm (Fin j),
      (fun X => f (fun i => X (π i))) =ᵐ[configLaw g j] f)}

def CarrierDensityStatement : Prop :=
  ∀ g, geometryValid g → ∀ r j b, scalarCarrier g r j b = physicalScalar g r j b

def CompactEmbeddingStatement : Prop :=
  ∀ g, geometryValid g → ∀ r j b,
    IsCompact (closure (Prod.fst ''
      {u : Jet g j | u ∈ formDomain g r j univ b ∧ ‖u.1‖ ^ 2 + kinetic u ≤ 1}))

def PotentialIntegrabilityStatement : Prop :=
  ∀ g j W, boundedField W → ∀ u : Jet g j,
    Integrable (fun X => particleSum W X * ‖u.1 X‖ ^ 2) (configLaw g j)

def FieldPairIntegrabilityStatement : Prop :=
  ∀ g j W, boundedField W → ∀ u v : Jet g j,
    Integrable (fun X => (particleSum W X : ℂ)*star (v.1 X)*u.1 X) (configLaw g j)

def ResolventRepresentationStatement : Prop :=
  ∀ g, geometryValid g → ∀ r j W M, boundedField W →
    (∀ x, W x ≤ M) → 0 ≤ M →
    ∃ R : Scalar g j →L[ℂ] Scalar g j, R.IsPositive ∧ IsCompactOperator R ∧
      ∀ f : Scalar g j, ∃ u ∈ formDomain g r j univ true,
        u.1 = R f ∧ ∀ v ∈ formDomain g r j univ true,
          formPair W v u + ((1 + (j : ℝ) * M : ℝ) : ℂ) * inner ℂ v.1 u.1 =
            inner ℂ v.1 f

def MinmaxBasisStatement (p : Parameters) (d : ThermalData p.geometry) : Prop :=
  ∀ j, 0 < j → nonzeroSector p.geometry (radius p) j → ∀ W, boundedField W →
    (∀ k, spectralLevel p.geometry (radius p) j W k ≠ ⊥ ∧
      spectralLevel p.geometry (radius p) j W k ≠ ⊤) ∧
    (∀ k, weakEigenvector p.geometry (radius p) j W
      (spectralLevel p.geometry (radius p) j W k).toReal (d.eigenjet j W k)) ∧
    Orthonormal ℂ (fun k => (d.eigenjet j W k).1) ∧
    closure (Submodule.span ℂ (Set.range (fun k => (d.eigenjet j W k).1)) : Set (Scalar p.geometry j)) =
      scalarCarrier p.geometry (radius p) j true

def HeatSummabilityStatement (p : Parameters) : Prop :=
  ∀ j, nonzeroSector p.geometry (radius p) j → ∀ W, boundedField W →
    partitionValid p j W

def StateLawStatement : Prop :=
  ∀ g r j O (σ : State g j), stateValid r O σ →
    IsProbabilityMeasure (positionLaw σ) ∧
    ∀ f : Config j → ℝ, Measurable f → (∃ C, ∀ X, |f X| ≤ C) →
      Integrable f (positionLaw σ) ∧
      expect σ f = ∑' k, σ.weight k *
        ∫ X, f X * ‖(σ.vector k).1 X‖ ^ 2 ∂configLaw g j

def GibbsStateStatement (p : Parameters) (d : ThermalData p.geometry) : Prop :=
  ∀ j, nonzeroSector p.geometry (radius p) j → ∀ W, boundedField W → gibbsValid p d j W

def GibbsEqualityStatement (p : Parameters) (d : ThermalData p.geometry) : Prop :=
  ∀ j W, boundedField W → gibbsValid p d j W →
    functional p W (gibbs p d j W) = freeEnergy p j W

def GibbsVariationStatement (p : Parameters) : Prop :=
  ∀ j W, boundedField W → partitionValid p j W → ∀ σ : State p.geometry j,
    stateValid (radius p) univ σ → finiteKinetic σ → finiteEntropy σ →
      Integrable (particleSum W) (positionLaw σ) →
      freeEnergy p j W ≤ functional p W σ

def stateKernel {g : Geometry} {j : ℕ} (σ : State g j) (X Y : Config j) : ℂ :=
  ∑' k, (σ.weight k : ℂ) * (σ.vector k).1 X * star ((σ.vector k).1 Y)

def joinConfig {i j : ℕ} (hi : i ≤ j) (X : Config i) (Y : Config (j-i)) : Config j :=
  Fin.append X Y ∘ Fin.cast (Nat.add_sub_of_le hi).symm

def coordinateMarginal {g : Geometry} {i j : ℕ} (hi : i ≤ j)
    (σ : State g j) (ρ : State g i) : Prop :=
  ∀ᵐ X ∂configLaw g i, ∀ᵐ Y ∂configLaw g i,
    Integrable (fun Z => stateKernel σ (joinConfig hi X Z) (joinConfig hi Y Z))
      (configLaw g (j-i)) ∧
    stateKernel ρ X Y = ∫ Z, stateKernel σ (joinConfig hi X Z) (joinConfig hi Y Z)
      ∂configLaw g (j-i)

def RetainedMarginalStatement (p : Parameters) : Prop :=
  ∀ j i (hi : i ≤ j), ∀ σ : State p.geometry j,
    stateValid (radius p) univ σ → finiteKinetic σ →
    ∃ ρ : State p.geometry i, stateValid (radius p) univ ρ ∧ finiteKinetic ρ ∧
      (j : ℝ) * stateKinetic ρ = (i : ℝ) * stateKinetic σ ∧ coordinateMarginal hi σ ρ


structure HeatKernelData (g : Geometry) where
  labelled : (r : ℝ) → (j : ℕ) → (Point → ℝ) → ℝ → Config j → Config j → ℝ

def splitKernel (g : Geometry) (h : HeatKernelData g) (r : ℝ) (j : ℕ)
    (W : Point → ℝ) (t : ℝ) (X Y : Config j) : ℝ :=
  ∫ Z, h.labelled r j W (t/2) X Z * h.labelled r j W (t/2) Z Y ∂configLaw g j

def KernelSemigroupStatement (g : Geometry) (h : HeatKernelData g) : Prop :=
  ∀ r j W s t, 0 < r → boundedField W → 0 < s → 0 < t →
    ∀ X Y : Config j,
      Integrable (fun Z => h.labelled r j W s X Z*h.labelled r j W t Z Y) (configLaw g j) ∧
      h.labelled r j W (s+t) X Y =
        ∫ Z, h.labelled r j W s X Z*h.labelled r j W t Z Y ∂configLaw g j

def KernelPositivityStatement (g : Geometry) (h : HeatKernelData g) : Prop :=
  ∀ r j W t, 0 < r → boundedField W → 0 < t →
    Measurable (Function.uncurry (h.labelled r j W t)) ∧
      ∀ X Y, 0 ≤ h.labelled r j W t X Y

def fixNewPermutation (j : ℕ) (hj : 1 ≤ j) (π : Equiv.Perm (Fin (j-1)))
    (X : Config j) : Config j :=
  fun i => if h0 : i.val = 0 then X i else
    X ⟨(π ⟨i.val-1, by omega⟩).val+1, by
      have hlt := (π ⟨i.val-1, by omega⟩).isLt
      omega⟩

def DistinguishedTraceStatement (p : Parameters) (h : HeatKernelData p.geometry)
    (Zdist : ℕ → (Point → ℝ) → ℝ≥0∞) : Prop :=
  ∀ j (hj : 1 ≤ j), ∀ W, boundedField W →
    Zdist j W = ENNReal.ofReal ((Nat.factorial (j-1) : ℝ)⁻¹) *
      ∑ π : Equiv.Perm (Fin (j-1)),
        ∫⁻ X : Config j, ENNReal.ofReal
          (splitKernel p.geometry h (radius p) j W p.T⁻¹ X (fixNewPermutation j hj π X))
          ∂configLaw p.geometry j

def SymmetricKernelTraceStatement (p : Parameters) (h : HeatKernelData p.geometry) : Prop :=
  ∀ j W, boundedField W → partition p j W =
    ENNReal.ofReal ((Nat.factorial j : ℝ)⁻¹) *
      ∑ π : Equiv.Perm (Fin j), ∫⁻ X : Config j,
        ENNReal.ofReal (splitKernel p.geometry h (radius p) j W p.T⁻¹ X (fun i => X (π i)))
          ∂configLaw p.geometry j

def symmetricKernel (g : Geometry) (h : HeatKernelData g) (r : ℝ) (j : ℕ)
    (W : Point → ℝ) (t : ℝ) (X Y : Config j) : ℝ :=
  (Nat.factorial j : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin j),
    splitKernel g h r j W t X (fun i => Y (π i))

def KernelHeatIdentificationStatement (p : Parameters) (d : ThermalData p.geometry)
    (h : HeatKernelData p.geometry) : Prop :=
  ∀ j, 0 < j → nonzeroSector p.geometry (radius p) j → ∀ W, boundedField W →
    ∀ t : ℝ, 0 < t → ∀ u v : Scalar p.geometry j,
    Integrable (fun Z : Config j × Config j => star (u Z.1) *
      (symmetricKernel p.geometry h (radius p) j W t Z.1 Z.2 : ℂ) * v Z.2)
      ((configLaw p.geometry j).prod (configLaw p.geometry j)) ∧
    Summable (fun k => (Real.exp (-t*(spectralLevel p.geometry (radius p) j W k).toReal) : ℂ) *
      inner ℂ u (d.eigenjet j W k).1 * inner ℂ (d.eigenjet j W k).1 v) ∧
    (∫ Z : Config j × Config j, star (u Z.1) *
      (symmetricKernel p.geometry h (radius p) j W t Z.1 Z.2 : ℂ) * v Z.2
      ∂((configLaw p.geometry j).prod (configLaw p.geometry j))) =
    ∑' k, (Real.exp (-t*(spectralLevel p.geometry (radius p) j W k).toReal) : ℂ) *
      inner ℂ u (d.eigenjet j W k).1 * inner ℂ (d.eigenjet j W k).1 v

end SFLean.Full.Thermal.Energy
