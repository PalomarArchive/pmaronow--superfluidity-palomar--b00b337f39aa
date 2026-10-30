module

public import SFLean.Full.Thermal.Slab.TrajectoryTests
public import SFLean.Full.Defs.Paths.Observables
public import SFLean.Full.Defs.Operators.Gibbs

@[expose] public section

/-! Handoffs to the frozen path carrier, operator partitions, and TLOC's six tests. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths

def liftedFamily (N : ℕ) (L : Length) (x : ConfigurationPath N L) : Path N :=
  ⟨fun u i => liftedPath L (particlePath N L x i) u, by fun_prop⟩
def projectedCertificate (s : Spatial) (q : Parameters) (L : Length) (H : ℝ)
    (v : Site) (x : ConfigurationPath q.N L) : Prop :=
  certificate s q H v (liftedFamily q.N L x)
def ProjectedCertificateMeasurableStatement (s : Spatial) : Prop :=
  ∀ q L, q.geometry = .torus L → ∀ H (A : Finset Site), MeasurableSet
    {x : ConfigurationPath q.N L | ∀ v ∈ A, ¬projectedCertificate s q L H v x}
def CertificateLiftInvariantStatement (s : Spatial) : Prop :=
  ∀ q L, q.geometry = .torus L → ∀ H v (x : Path q.N),
    certificate s q H v x ↔ projectedCertificate s q L H v (projectedPath q.N L x)

theorem measurable_projectedPath (N : ℕ) (L : Length) : Measurable (projectedPath N L) := by
  have h : Continuous (projectedPath N L) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : Path N × Time => projectConfiguration N L (p.1 p.2))
    unfold projectConfiguration project
    fun_prop
  exact h.measurable

/-- The torus Challenge form on the existing quotient-torus continuous path space. -/
def TorusPathJointAt (s : Spatial) (p H t D0 : ℝ) : Prop :=
  ∀ q L, q.geometry = .torus L → supplyPoint s .torus t D0 q →
    ∀ A : Finset Site, allowedSet q.geometry 64 A →
      ((oneSlabPaths q).map (projectedPath q.N L))
        {x | ∀ v ∈ A, ¬projectedCertificate s q L H v x} ≤ ENNReal.ofReal (p^A.card)
def TorusPathJointSupply (s : Spatial) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ∃ H tb : ℝ, 0 < H ∧ tb ∈ Ioc 0 1 ∧
    ∀ t ∈ Ioc 0 tb, ∃ D0 : ℝ, 2 < D0 ∧ TorusPathJointAt s p H t D0

theorem torusPathJointSupply_assembly (s : Spatial) (h : TorusJointSupply s)
    (hinv : CertificateLiftInvariantStatement s)
    (hmeas : ProjectedCertificateMeasurableStatement s) : TorusPathJointSupply s := by
  intro p hp hp1
  obtain ⟨H, tb, hH, htb, hfamily⟩ := h p hp hp1
  refine ⟨H, tb, hH, htb, ?_⟩
  intro t ht
  obtain ⟨D0, hD0, hq⟩ := hfamily t ht
  refine ⟨D0, hD0, ?_⟩
  intro q L hg hpoint A hA
  rw [Measure.map_apply (measurable_projectedPath q.N L) (hmeas q L hg H A)]
  convert hq q hpoint A hA using 1
  congr 1
  ext x
  simp only [mem_preimage, mem_ofPred_eq]
  constructor
  · intro hx v hv hc
    exact hx v hv ((hinv q L hg H v x).mp hc)
  · intro hx v hv hc
    exact hx v hv ((hinv q L hg H v x).mpr hc)

def OperatorPartitionIdentificationStatement (q : Parameters) : Prop :=
  ∀ hT : 0 < q.T,
    match q.geometry with
    | .torus L => partition q =
        SFLean.Full.Operators.torusPartition q.N L (radius q) ⟨q.T, hT⟩ 0
    | .container U => partition q =
        SFLean.Full.Operators.containerPartition q.N U (radius q) ⟨q.T, hT⟩ 0 0 0
def spectralFieldPartition (q : Parameters) (J : ℕ) (W : R3 → ℝ)
    (T : SFLean.Full.Operators.Temperature) : ℝ≥0∞ :=
  match q.geometry with
  | .torus L => SFLean.Full.Operators.partition SFLean.Full.Operators.scalar
      (SFLean.Full.Operators.torusFormDomain J L (radius q))
      (fun psi => SFLean.Full.Operators.kinetic psi -
        SFLean.Full.Operators.multiplicationMoment (SFLean.Full.Operators.torusLaw J L)
          (fun X => ∑ i, W (representative J L X i)) (SFLean.Full.Operators.scalar psi)) T
  | .container U => SFLean.Full.Operators.partition SFLean.Full.Operators.scalar
      (SFLean.Full.Operators.containerFormDomain J U (radius q))
      (fun psi => SFLean.Full.Operators.kinetic psi -
        SFLean.Full.Operators.multiplicationMoment (SFLean.Full.Operators.ambientLaw J)
          (fun X => ∑ i, W (SFLean.Full.Operators.position X i))
            (SFLean.Full.Operators.scalar psi)) T
def FieldPartitionIdentificationStatement (q : Parameters) : Prop :=
  ∀ J : ℕ, J ≤ q.N → ∀ W : R3 → ℝ, boundedField q.geometry W →
    ∀ hT : 0 < q.T, fieldPartition q J W = spectralFieldPartition q J W ⟨q.T, hT⟩
def BulkCutoffExistenceStatement : Prop :=
  ∀ Omega : Set R3, IsOpen Omega → Bornology.IsBounded Omega → Omega.Nonempty →
    ∃ f : R3 → ℝ, bulkCutoffValid Omega f ∧ bulkEnergy f <
      1+sInf {E : ℝ | ∃ g, bulkCutoffValid Omega g ∧ E = bulkEnergy g}
def ShapeScaleOrbitalStatement : Prop :=
  ∀ Omega : Set R3, IsOpen Omega → Bornology.IsBounded Omega → Omega.Nonempty →
    ∀ K : ℕ, shapeScale Omega ≤ K →
      1 ≤ physicalVolume (.container (dilate K Omega)) ∧
      ∃ f : R3 → ℝ, bulkCutoffValid (dilate K Omega) f ∧ bulkEnergy f ≤ 1
def ShapeScaleRotationStatement : Prop :=
  ∀ Omega : Set R3, IsOpen Omega → Bornology.IsBounded Omega → Omega.Nonempty →
    ∀ R : R3 ≃ₗᵢ[ℝ] R3, shapeScale (R '' Omega) = shapeScale Omega

end SFLean.Full.Thermal.Slab
