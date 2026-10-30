module

public import SFLean.W.CRM03.CarrierTools
public import SFLean.W.OPW011.InfiniteDimension
public import SFLean.W.THW003.Transport

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace SFLean.Full.W.CRM03
open SFLean.Full.Thermal.Energy

theorem torus_allowed_iff (L : OAI.HardSphere.Length) (r : ℝ) (j : ℕ) (X : Config j) :
    X ∈ allowed (.torus L) r j univ ↔
      SFLean.Full.Operators.project j L X ∈ SFLean.Full.Operators.torusAllowed j L r := by
  simp only [allowed, physicalRegion, mem_ofPred_eq, mem_inter_iff, mem_univ,
    true_and, distance, SFLean.Full.Operators.torusAllowed,
    SFLean.Full.Operators.project, SFLean.Full.Operators.torusDistance,
    OAI.HardSphere.torusDistance]
  exact ⟨And.right, fun h => ⟨by simp, h⟩⟩

theorem torus_project_preserving (L : OAI.HardSphere.Length) (j : ℕ) :
    MeasurePreserving (SFLean.Full.Operators.project j L)
      (configLaw (.torus L) j) (SFLean.Full.Operators.torusLaw j L) := by
  rw [OPW011.torusLaw_eq]
  exact THW003.project_preserving j L

def torusTestScalar (L : OAI.HardSphere.Length) (r : ℝ) (j : ℕ) :
    OPW011.smoothFunctions j L r →ₗ[ℂ] Scalar (.torus L) j :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (torus_project_preserving L j)).toLinearMap.comp
    ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (SFLean.Full.Operators.Direction j) =>
      SFLean.Full.Operators.TorusL2 j L) none).toLinearMap.comp
        (OPW011.jetLinearMap j L r))

theorem torusTestScalar_eq (L : OAI.HardSphere.Length) (r : ℝ) (j : ℕ)
    (f : OPW011.smoothFunctions j L r) :
    torusTestScalar L r j f =
      ((OPW011.test_memLp f).comp_measurePreserving (torus_project_preserving L j)).toLp
        (f ∘ SFLean.Full.Operators.project j L) := by
  exact Lp.toLp_compMeasurePreserving (OPW011.test_memLp f) (torus_project_preserving L j)

theorem torusTestScalar_mem (L : OAI.HardSphere.Length) (hg : geometryValid (.torus L))
    (r : ℝ) (j : ℕ) (f : OPW011.smoothFunctions j L r) :
    torusTestScalar L r j f ∈ carrier (.torus L) r j := by
  rw [torusTestScalar_eq]
  apply toLp_mem_carrier (.torus L) hg
  · intro X hX
    apply (torus_allowed_iff L r j X).mpr
    exact f.property.2.1 (subset_tsupport _ hX)
  · intro π X
    exact f.property.2.2 π (SFLean.Full.Operators.project j L X)

theorem torusTestScalar_injective (L : OAI.HardSphere.Length) (r : ℝ) (j : ℕ) :
    Function.Injective (torusTestScalar L r j) := by
  intro f h he
  apply OPW011.scalar_testJet_injective j L r
  exact (Lp.compMeasurePreservingₗᵢ ℂ _ (torus_project_preserving L j)).injective he

theorem torus_carrier_infinite (L : OAI.HardSphere.Length) (hg : geometryValid (.torus L))
    (r : ℝ) (j : ℕ) (hj : 0 < j) (hne : nonzeroSector (.torus L) r j) :
    ¬ FiniteDimensional ℂ (carrier (.torus L) r j) := by
  classical
  intro hfd
  let := hfd
  let J := (torusTestScalar L r j).codRestrict (carrier (.torus L) r j)
    (torusTestScalar_mem L hg r j)
  have hJ : Function.Injective J := fun _ _ h =>
    torusTestScalar_injective L r j (congrArg Subtype.val h)
  let : FiniteDimensional ℂ (OPW011.smoothFunctions j L r) :=
    FiniteDimensional.of_injective J hJ
  obtain ⟨X, hX⟩ := allowed_nonempty_of_sector (.torus L) hg r j hne
  have hA : (SFLean.Full.Operators.torusAllowed j L r).Nonempty :=
    ⟨_, (torus_allowed_iff L r j X).mp hX⟩
  obtain ⟨x, hx, hsep⟩ := OPW011.exists_separate_configurations j hj L r hA
    (Module.finrank ℂ (OPW011.smoothFunctions j L r) + 1)
  obtain ⟨f, hf⟩ := OPW011.exists_interpolating_tests x hx hsep
  have hb := (OPW011.interpolating_linearIndependent x f hf).fintype_card_le_finrank
  simp at hb

end SFLean.Full.W.CRM03
