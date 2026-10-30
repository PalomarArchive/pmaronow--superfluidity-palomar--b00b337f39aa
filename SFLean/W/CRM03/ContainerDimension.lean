module

public import SFLean.W.CRM03.CarrierTools
public import SFLean.W.CRM.FlatLaw
public import SFLean.W.OPW012.Bumps

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace SFLean.Full.W.CRM03
open SFLean.Full.Thermal.Energy

def ambientRegion (U : Set Point) : Set SFLean.Full.Operators.R3 :=
  WithLp.ofLp ⁻¹' U

theorem container_allowed_iff (U : Set Point) (r : ℝ) (j : ℕ) (X : Config j) :
    X ∈ allowed (.container U) r j univ ↔
      SFLean.Full.Contrib.CRM.flatten j X ∈
        SFLean.Full.Operators.containerAllowed j (ambientRegion U) r := by
  simp only [allowed, physicalRegion, mem_ofPred_eq, mem_inter_iff, mem_univ,
    and_true, distance, SFLean.Full.Operators.containerAllowed, ambientRegion,
    mem_preimage, SFLean.Full.Operators.position, SFLean.Full.Contrib.CRM.flatten,
    EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]

theorem flatten_preserving (U : Set Point) (j : ℕ) :
    MeasurePreserving (SFLean.Full.Contrib.CRM.flatten j)
      (configLaw (.container U) j) (SFLean.Full.Operators.ambientLaw j) :=
  SFLean.Full.W.CRM.FlatLawStatement_holds U j

def containerTestScalar (U : Set Point) (r : ℝ) (j : ℕ) :
    OPW012.testFunctions j (ambientRegion U) r →ₗ[ℂ] Scalar (.container U) j :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (flatten_preserving U j)).toLinearMap.comp
    (OPW012.testScalar j (ambientRegion U) r)

theorem containerTestScalar_eq (U : Set Point) (r : ℝ) (j : ℕ)
    (f : OPW012.testFunctions j (ambientRegion U) r) :
    containerTestScalar U r j f =
      ((OPW012.test_memLp f).comp_measurePreserving (flatten_preserving U j)).toLp
        (f ∘ SFLean.Full.Contrib.CRM.flatten j) := by
  exact Lp.toLp_compMeasurePreserving (OPW012.test_memLp f) (flatten_preserving U j)

theorem containerTestScalar_mem (U : Set Point) (hg : geometryValid (.container U))
    (r : ℝ) (j : ℕ) (f : OPW012.testFunctions j (ambientRegion U) r) :
    containerTestScalar U r j f ∈ carrier (.container U) r j := by
  rw [containerTestScalar_eq]
  apply toLp_mem_carrier (.container U) hg
  · intro X hX
    apply (container_allowed_iff U r j X).mpr
    exact f.property.2.2.1 (subset_tsupport _ hX)
  · intro π X
    exact f.property.2.2.2 π (SFLean.Full.Contrib.CRM.flatten j X)

theorem containerTestScalar_injective (U : Set Point) (r : ℝ) (j : ℕ) :
    Function.Injective (containerTestScalar U r j) := by
  intro f h he
  apply OPW012.testScalar_injective j (ambientRegion U) r
  exact (Lp.compMeasurePreservingₗᵢ ℂ _ (flatten_preserving U j)).injective he

theorem container_carrier_infinite (U : Set Point) (hg : geometryValid (.container U))
    (r : ℝ) (j : ℕ) (hj : 0 < j) (hne : nonzeroSector (.container U) r j) :
    ¬ FiniteDimensional ℂ (carrier (.container U) r j) := by
  intro hfd
  let := hfd
  let J := (containerTestScalar U r j).codRestrict (carrier (.container U) r j)
    (containerTestScalar_mem U hg r j)
  have hJ : Function.Injective J := fun _ _ h =>
    containerTestScalar_injective U r j (congrArg Subtype.val h)
  let : FiniteDimensional ℂ (OPW012.testFunctions j (ambientRegion U) r) :=
    FiniteDimensional.of_injective J hJ
  have hU : IsOpen (ambientRegion U) := hg.1.1.preimage (by fun_prop)
  obtain ⟨X, hX⟩ := allowed_nonempty_of_sector (.container U) hg r j hne
  exact OPW012.testFunctions_not_finiteDimensional hj hU
    ⟨_, (container_allowed_iff U r j X).mp hX⟩ inferInstance

end SFLean.Full.W.CRM03
