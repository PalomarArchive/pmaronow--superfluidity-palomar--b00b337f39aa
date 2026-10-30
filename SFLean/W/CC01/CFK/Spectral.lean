module

public import SFLean.W.CC01.CFK.Resolvent

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open SFLean.Full.Defs SFLean.Full.Operators
open scoped Topology

namespace SFLean.Full.W.CC01.CFK

section General

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

local instance : Algebra ℝ (F →L[ℂ] F) := Algebra.restrictScalars ℝ ℂ _

def abstractHeat (R : F →L[ℂ] F) (t : ℝ) : F →L[ℂ] F :=
  cfc (p := IsSelfAdjoint) (OAI.HardSphere.heatScalar t) R

theorem abstractHeat_selfAdjoint (R : F →L[ℂ] F) (t : ℝ) :
    IsSelfAdjoint (abstractHeat R t) := IsSelfAdjoint.cfc

theorem abstractHeat_eigen (R : F →L[ℂ] F) (hR : R.IsPositive)
    (E : ℝ) (hE : 0 ≤ E) (u : F) (hu : R u = ((1 + E)⁻¹ : ℝ) • u)
    (t : ℝ) (ht : 0 < t) : abstractHeat R t u = (Real.exp (-t * E) : ℂ) • u := by
  unfold abstractHeat
  rw [OAI.HardSphere.cfc_eigen_apply _ hR.isSelfAdjoint _
    (OAI.HardSphere.heatScalar_smooth t).continuous _
    ((OAI.HardSphere.heatScalar_smooth t).differentiable (by norm_num)).differentiableAt _ hu,
    OAI.HardSphere.heatScalar_resolvent ht hE]
  exact (IsScalarTower.algebraMap_smul ℂ _ _).symm

end General

def resolventHeat (N : ℕ) (U : Set R3) (a t : ℝ) :
    containerSpace N U a →L[ℂ] containerSpace N U a :=
  abstractHeat (formResolvent N U a) t

theorem resolventHeat_selfAdjoint (N : ℕ) (U : Set R3) (a t : ℝ) :
    IsSelfAdjoint (resolventHeat N U a t) := abstractHeat_selfAdjoint _ _

theorem resolventHeat_eigen (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (t : ℝ) (ht : 0 < t) (j : ℕ) :
    let f : containerSpace N U a := ⟨scalar
      (spectralJets (containerFormDomain N U a) kinetic kineticPair j),
      CDT.spectral_vector_mem N hN U a hU hb ha hne j⟩
    resolventHeat N U a t f =
      (Real.exp (-t * (minmax scalar (containerFormDomain N U a) kinetic j).toReal) : ℂ) • f := by
  have hs := spectralJets_spec _ _ _ (CDT.minmax_exists N hN U a hU hb ha hne)
  have hE : 0 ≤ (minmax scalar (containerFormDomain N U a) kinetic j).toReal :=
    eigenfamily_lowerBound _ kinetic kineticPair _ _ 0 (kineticPairLaws _) hs.2
      (fun v _ => by simpa only [zero_mul] using kinetic_nonnegative v) j
  exact abstractHeat_eigen _ (formResolvent_positive N U a) _ hE _
    (formResolvent_eigen N hN U a hU hb ha hne j) t ht

theorem resolventHeat_eq_heatOperator (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (t : ℝ) (ht : 0 < t)
    (f : containerSpace N U a) :
    (resolventHeat N U a t f : ContainerL2 N) =
      heatOperator (containerFormDomain N U a) kinetic kineticPair t (f : ContainerL2 N) := by
  have hs := spectralJets_spec _ _ _ (CDT.minmax_exists N hN U a hU hb ha hne)
  apply Fix2.OP.eqOfClosedSpanCoefficients (containerSpace N U a) _ hs.2.2.2.1 _ _
    (resolventHeat N U a t f).property (CDT.heat_mem_space N hN U a hU hb ha hne t ht f)
  intro j
  let g : containerSpace N U a := ⟨scalar
    (spectralJets (containerFormDomain N U a) kinetic kineticPair j),
    CDT.spectral_vector_mem N hN U a hU hb ha hne j⟩
  have he := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (resolventHeat_selfAdjoint N U a t) g f
  change inner ℂ (g : ContainerL2 N) (resolventHeat N U a t f : ContainerL2 N) = _
  change inner ℂ (resolventHeat N U a t g : ContainerL2 N) (f : ContainerL2 N) =
    inner ℂ (g : ContainerL2 N) (resolventHeat N U a t f : ContainerL2 N) at he
  rw [← he, resolventHeat_eigen N hN U a hU hb ha hne t ht j,
    CDT.heat_coefficient N hN U a hU hb ha hne t ht]
  change inner ℂ ((Real.exp (-t *
    (minmax scalar (containerFormDomain N U a) kinetic j).toReal) : ℂ) •
      (g : ContainerL2 N)) (f : ContainerL2 N) = _
  rw [inner_smul_left]
  rw [Complex.conj_ofReal]

end SFLean.Full.W.CC01.CFK
