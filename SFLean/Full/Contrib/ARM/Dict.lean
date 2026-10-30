module

public import SFLean.Full.Contrib.SUPT.Residuals
public import SFLean.Full.Fix2.THM1.AdapterProofs
public import SFLean.W.THW003.Identification

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.Contrib.ARM
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.SUPT

def energyParameters (q : Job) : Parameters :=
  ⟨.torus (length q), q.N, q.alpha, q.T.val⟩

def toStart {j : ℕ} (X : Config j) : SFLean.Full.Defs.Paths.Start j :=
  fun i => WithLp.toLp 2 (X i)

/-- Fundamental-cell Haar transport, with its two named laws. -/
def StartLawStatement : Prop :=
  ∀ (L : SFLean.Full.Defs.Paths.Length) (j : ℕ),
    (configLaw (.torus L) j).map toStart = SFLean.Full.Defs.Paths.startLaw j L

/-- Quotient-law transport to the existing vendor law. -/
def QuotientLawStatement : Prop :=
  StartLawStatement → ∀ (L : SFLean.Full.Defs.Paths.Length) (j : ℕ),
    SFLean.Full.Defs.Paths.torusLebesgue j L =
      SFLean.Full.W.THW003.quotientLaw j L

/-- A torus restriction of the repaired supported weak spectral-basis node. -/
def TorusWeakBasisStatement : Prop :=
  ∀ q : Job, parametersValid (energyParameters q) →
    SFLean.Full.Fix2.THM1.WeakEigenbasisStatementV2 (energyParameters q)

/-- The free periodic comparison retains its constant spatial mode. -/
def TorusHeatComparisonStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ q : Job, parametersValid (energyParameters q) →
    HeatComparisonStatement (energyParameters q) C

def zeroKernel (L : SFLean.Full.Defs.Paths.Length) : HeatKernelData (.torus L) where
  labelled := fun r j _ u X Y =>
    (SFLean.Full.Thermal.Slab.labelledKernel (.torus L) j r u
      (toStart X) (toStart Y)).toReal

def nativeHeat (L : SFLean.Full.Defs.Paths.Length) (r : ℝ) (j : ℕ) (u : ℝ)
    (f : Scalar (.torus L) j) : Scalar (.torus L) j :=
  (SFLean.Full.W.THW003.scalarTransport j L).symm
    (OAI.HardSphere.killedTransition j L r u
      (SFLean.Full.W.THW003.scalarTransport j L f))

/-- Gaussian domination and measurable survival give a finite representative. -/
def NativeKernelBoundsStatement : Prop :=
  ∀ (L : SFLean.Full.Defs.Paths.Length) (r : ℝ) (j : ℕ) (u : ℝ),
    0 < r → 0 < u →
    (∀ X Y, SFLean.Full.Thermal.Slab.labelledKernel (.torus L) j r u
      (toStart X) (toStart Y) ≠ ⊤) ∧
    Measurable (Function.uncurry ((zeroKernel L).labelled r j (fun _ => 0) u)) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X Y, (zeroKernel L).labelled r j (fun _ => 0) u X Y ≤ B

/-- Disintegrate the literal bridge law and identify its labelled heat pairing. -/
def NativeHeatActionStatement : Prop :=
  NativeKernelBoundsStatement → StartLawStatement → ScalarFKStatement →
  ∀ (L : SFLean.Full.Defs.Paths.Length) (r : ℝ) (j : ℕ) (u : ℝ),
    0 < r → 0 < u →
    ∀ f g : Scalar (.torus L) j,
      Integrable (fun xy : Config j × Config j => star (f xy.1) *
        ((zeroKernel L).labelled r j (fun _ => 0) u xy.1 xy.2 : ℂ) * g xy.2)
        ((configLaw (.torus L) j).prod (configLaw (.torus L) j)) ∧
      (∫ xy : Config j × Config j, star (f xy.1) *
        ((zeroKernel L).labelled r j (fun _ => 0) u xy.1 xy.2 : ℂ) * g xy.2
        ∂((configLaw (.torus L) j).prod (configLaw (.torus L) j))) =
          inner ℂ f (nativeHeat L r j u g)

def fullTrace (q : Job) (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Nat.factorial j : ℝ)⁻¹) *
    ∑ π : Equiv.Perm (Fin j), ∫⁻ X : Config j,
      ENNReal.ofReal (splitKernel (.torus (length q)) (zeroKernel (length q))
        (radius (energyParameters q)) j (fun _ => 0) q.T.val⁻¹ X (fun i => X (π i)))
        ∂configLaw (.torus (length q)) j

def fixedTrace (q : Job) (j : ℕ) (hj : 1 ≤ j) : ℝ≥0∞ :=
  ENNReal.ofReal ((Nat.factorial (j-1) : ℝ)⁻¹) *
    ∑ π : Equiv.Perm (Fin (j-1)), ∫⁻ X : Config j,
      ENNReal.ofReal (splitKernel (.torus (length q)) (zeroKernel (length q))
        (radius (energyParameters q)) j (fun _ => 0) q.T.val⁻¹ X
        (fixNewPermutation j hj π X)) ∂configLaw (.torus (length q)) j

def PermutationSubsumStatement : Prop :=
  ∀ (q : Job) (n : ℕ), fixedTrace q (n+1) (by omega) ≤
    ((n+1 : ℕ) : ℝ≥0∞) * fullTrace q (n+1)

/-- Positive-time bridge splitting, including the one-dimensional vacuum. -/
def NativePartitionSplitStatement : Prop :=
  NativeKernelBoundsStatement → StartLawStatement →
  ∀ q : Job, parametersValid (energyParameters q) → ∀ j,
    SFLean.Full.Thermal.Slab.partitionAt (.torus (length q)) j
      (radius (energyParameters q)) q.T.val⁻¹ = fullTrace q j

/-- Restrict the labelled heat to the actual symmetric spectral carrier. -/
def SymmetricTraceStatement : Prop :=
  NativeHeatActionStatement → NativeKernelBoundsStatement →
  StartLawStatement → ScalarFKStatement → ProductTraceStatement →
  ∀ q : Job, parametersValid (energyParameters q) →
    (∃ d : ThermalData (energyParameters q).geometry,
      MinmaxBasisStatement (energyParameters q) d) →
    HeatSummabilityStatement (energyParameters q) →
    ∀ j, nonzeroSector (energyParameters q).geometry (radius (energyParameters q)) j →
      partition (energyParameters q) j (fun _ => 0) = fullTrace q j

/-- Spectral data on the concrete old-label symmetric form domain. -/
def DistinguishedBasis (q : Job) (n : ℕ) (E : ℕ → ℝ)
    (v : ℕ → Jet (energyParameters q).geometry (n+1)) : Prop :=
  Monotone E ∧ Tendsto E atTop atTop ∧
  Orthonormal ℂ (fun k => (v k).1) ∧
  closure (Submodule.span ℂ (range (fun k => (v k).1)) :
    Set (Scalar (energyParameters q).geometry (n+1))) =
      closure (Prod.fst '' distinguishedDomain (energyParameters q).geometry
        (radius (energyParameters q)) n) ∧
  (∀ k, v k ∈ distinguishedDomain (energyParameters q).geometry
      (radius (energyParameters q)) n ∧
    ∀ u ∈ distinguishedDomain (energyParameters q).geometry
      (radius (energyParameters q)) n,
        formPair (fun _ => 0) u (v k) = (E k : ℂ) * inner ℂ u.1 (v k).1)

def DistinguishedBasisStatement : Prop :=
  ∀ q : Job, parametersValid (energyParameters q) → ∀ n,
    nonzeroSector (energyParameters q).geometry (radius (energyParameters q)) (n+1) →
    ∃ E v, DistinguishedBasis q n E v

def DistinguishedMinmaxStatement : Prop :=
  ∀ q : Job, parametersValid (energyParameters q) → ∀ n E v,
    DistinguishedBasis q n E v → ∀ k,
      minmaxOn (distinguishedDomain (energyParameters q).geometry
        (radius (energyParameters q)) n) (fieldEnergy (fun _ => 0)) k = (E k : EReal)

def DistinguishedExpansionStatement : Prop :=
  ∀ q : Job, parametersValid (energyParameters q) → ∀ n E v,
    DistinguishedBasis q n E v →
    ∀ u ∈ distinguishedDomain (energyParameters q).geometry
      (radius (energyParameters q)) n, ‖u.1‖ = 1 →
      HasSum (fun k => ‖inner ℂ (v k).1 u.1‖^2) 1 ∧
      Summable (fun k => E k * ‖inner ℂ (v k).1 u.1‖^2) ∧
      (∑' k, E k * ‖inner ℂ (v k).1 u.1‖^2) = fieldEnergy (fun _ => 0) u

def DistinguishedTraceStatement : Prop :=
  NativeHeatActionStatement → NativeKernelBoundsStatement →
  StartLawStatement → ScalarFKStatement → ProductTraceStatement → DistinguishedMinmaxStatement →
  ∀ q : Job, parametersValid (energyParameters q) → ∀ n E v,
    DistinguishedBasis q n E v →
      distinguishedPartition (energyParameters q) (n+1) (fun _ => 0) =
        fixedTrace q (n+1) (by omega)

/-- Bounded attractive weights are compared before normalization. -/
def FieldWeightComparisonStatement : Prop :=
  ∀ q : Job, parametersValid (energyParameters q) → ∀ j W,
    SFLean.Full.Thermal.Slab.boundedField (native q).geometry W →
      SFLean.Full.Thermal.Slab.partitionAt (native q).geometry j
          (SFLean.Full.Thermal.Slab.radius (native q))
          (SFLean.Full.Thermal.Slab.beta (native q)) ≤
        SFLean.Full.Thermal.Slab.fieldPartition (native q) j W ∧
      SFLean.Full.Thermal.Slab.fieldPartition (native q) j W ≤
        ENNReal.ofReal (Real.exp (q.T.val⁻¹ * (j : ℝ))) *
          SFLean.Full.Thermal.Slab.partitionAt (native q).geometry j
            (SFLean.Full.Thermal.Slab.radius (native q))
            (SFLean.Full.Thermal.Slab.beta (native q))

end SFLean.Full.Contrib.ARM
