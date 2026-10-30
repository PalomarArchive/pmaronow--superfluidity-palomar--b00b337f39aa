module

public import SFLean.W.CC01.CDT.Spectrum
public import OAI.Analysis.HardSphere.Operators.SemigroupLaplaceCommute

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open SFLean.Full.Defs SFLean.Full.Operators
open scoped Topology BigOperators

namespace SFLean.Full.W.CC01.CFK

def formSubmodule (N : ℕ) (U : Set R3) (a : ℝ) : Submodule ℂ (ContainerJet N) :=
  (MGX122.kinetic_closed N U a).2.1.choose

theorem formSubmodule_eq (N : ℕ) (U : Set R3) (a : ℝ) :
    (formSubmodule N U a : Set (ContainerJet N)) = containerFormDomain N U a :=
  (MGX122.kinetic_closed N U a).2.1.choose_spec

theorem formComplete (N : ℕ) (U : Set R3) (a : ℝ) : CompleteSpace (formSubmodule N U a) :=
  (show IsClosed (formSubmodule N U a : Set (ContainerJet N)) by
    rw [formSubmodule_eq]; exact (MGX122.kinetic_closed N U a).1).completeSpace_coe

attribute [local instance] formComplete

def formEmbedding (N : ℕ) (U : Set R3) (a : ℝ) :
    formSubmodule N U a →L[ℂ] containerSpace N U a :=
  ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => ContainerL2 N) none).comp
    (formSubmodule N U a).subtypeL).codRestrict _ (by
      intro u
      apply Submodule.le_topologicalClosure
      apply Submodule.subset_span
      exact ⟨(u : ContainerJet N), formSubmodule_eq N U a ▸ u.property, rfl⟩)

theorem formEmbedding_norm_le (N : ℕ) (U : Set R3) (a : ℝ) :
    ‖formEmbedding N U a‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖(u : ContainerJet N).ofLp none‖ ≤ 1 * ‖(u : ContainerJet N)‖
  simpa only [one_mul] using PiLp.norm_apply_le (u : ContainerJet N) none

/-- The shift-one resolvent of the actual container form. -/
def formResolvent (N : ℕ) (U : Set R3) (a : ℝ) :
    containerSpace N U a →L[ℂ] containerSpace N U a :=
  (formEmbedding N U a).comp (formEmbedding N U a).adjoint

theorem formResolvent_positive (N : ℕ) (U : Set R3) (a : ℝ) :
    (formResolvent N U a).IsPositive :=
  ContinuousLinearMap.isPositive_self_comp_adjoint (formEmbedding N U a)

theorem formResolvent_norm_le (N : ℕ) (U : Set R3) (a : ℝ) :
    ‖formResolvent N U a‖ ≤ 1 := by
  calc
    _ ≤ ‖formEmbedding N U a‖ * ‖(formEmbedding N U a).adjoint‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul (formEmbedding_norm_le N U a) (formEmbedding_norm_le N U a)
        (norm_nonneg (formEmbedding N U a)) zero_le_one
    _ = _ := one_mul _

theorem form_inner (N : ℕ) (U : Set R3) (a : ℝ)
    (u v : formSubmodule N U a) :
    inner ℂ u v = inner ℂ (scalar (u : ContainerJet N)) (scalar (v : ContainerJet N)) +
      kineticPair (u : ContainerJet N) (v : ContainerJet N) := by
  change inner ℂ (u : ContainerJet N) (v : ContainerJet N) = _
  rw [PiLp.inner_apply, Fintype.sum_option]
  rfl

theorem formResolvent_weak (N : ℕ) (U : Set R3) (a : ℝ)
    (f : containerSpace N U a) (v : formSubmodule N U a) :
    let u := (formEmbedding N U a).adjoint f
    kineticPair (v : ContainerJet N) (u : ContainerJet N) +
      inner ℂ (scalar (v : ContainerJet N)) (scalar (u : ContainerJet N)) =
        inner ℂ (scalar (v : ContainerJet N)) (f : ContainerL2 N) := by
  dsimp only
  rw [add_comm, ← form_inner]
  exact (formEmbedding N U a).adjoint_inner_right v f

theorem formResolvent_eigen (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (j : ℕ) :
    let f : containerSpace N U a := ⟨scalar
      (spectralJets (containerFormDomain N U a) kinetic kineticPair j),
      CDT.spectral_vector_mem N hN U a hU hb ha hne j⟩
    formResolvent N U a f =
      ((1 + (minmax scalar (containerFormDomain N U a) kinetic j).toReal)⁻¹ : ℝ) • f := by
  let u := spectralJets (containerFormDomain N U a) kinetic kineticPair j
  let E := (minmax scalar (containerFormDomain N U a) kinetic j).toReal
  have hs := spectralJets_spec _ _ _ (CDT.minmax_exists N hN U a hU hb ha hne)
  have hE : 0 ≤ E := eigenfamily_lowerBound _ kinetic kineticPair _ _ 0
    (kineticPairLaws _) hs.2 (fun v _ => by simpa only [zero_mul] using kinetic_nonnegative v) j
  let ug : formSubmodule N U a := ⟨u, by
    change u ∈ (formSubmodule N U a : Set (ContainerJet N))
    rw [formSubmodule_eq]; exact hs.2.1 j⟩
  let f : containerSpace N U a := ⟨scalar u,
    CDT.spectral_vector_mem N hN U a hU hb ha hne j⟩
  have heigen (v : formSubmodule N U a) :
      inner ℂ v ug = (1 + (E : ℂ)) * inner ℂ (formEmbedding N U a v) f := by
    rw [form_inner]
    have hv : (v : ContainerJet N) ∈ containerFormDomain N U a :=
      formSubmodule_eq N U a ▸ v.property
    change inner ℂ (scalar (v : ContainerJet N)) (scalar u) +
      kineticPair (v : ContainerJet N) u = _
    rw [hs.2.2.2.2.2 j v hv]
    change _ = (1 + (E : ℂ)) * inner ℂ (scalar (v : ContainerJet N)) (scalar u)
    ring
  have hadj : (formEmbedding N U a).adjoint f = ((1 + (E : ℂ))⁻¹) • ug := by
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (formEmbedding N U a v) f =
      inner ℂ v (((1 + (E : ℂ))⁻¹ : ℂ) • ug)
    rw [inner_smul_right, heigen]
    rw [← mul_assoc, inv_mul_cancel₀ (show 1 + (E : ℂ) ≠ 0 by
      exact_mod_cast (ne_of_gt (show (0 : ℝ) < 1 + E by linarith))), one_mul]
  change (formEmbedding N U a) ((formEmbedding N U a).adjoint f) = _
  rw [hadj, map_smul]
  change (1 + (E : ℂ))⁻¹ • f = ((1 + E)⁻¹ : ℝ) • f
  rw [← IsScalarTower.algebraMap_smul ℂ ((1 + E)⁻¹ : ℝ) f]
  change (1 + (E : ℂ))⁻¹ • f = (((1 + E)⁻¹ : ℝ) : ℂ) • f
  rw [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one]

end SFLean.Full.W.CC01.CFK
