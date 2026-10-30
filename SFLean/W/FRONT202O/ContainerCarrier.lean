module

public import SFLean.W.RESID401S.Coordinates
public import SFLean.W.RESID413S.Semigroup
public import SFLean.W.CC01.CFK.Resolvent

@[expose] public section

/-! Coordinate transport of the local one-particle container carrier to the
CC01 container carrier of the region `U ∩ O`, including the shift-one
resolvent. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FRONT202O
open SFLean.Full.Thermal.Energy
open SFLean.Full.Operators (physicalSpace scalar containerFormDomain containerSmoothJets
  containerAllowed ContainerJet ContainerL2 containerSpace)
open SFLean.Full.W.THW007 SFLean.Full.W.RESID320 SFLean.Full.W.RESID413S

section Abstract
variable {E D PE PD : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup PE] [InnerProductSpace ℂ PE] [CompleteSpace PE]
  [NormedAddCommGroup PD] [InnerProductSpace ℂ PD] [CompleteSpace PD]

/-- Unitary transport of `J ∘ J†`. -/
theorem selfComp_adjoint_transport (JE : E →L[ℂ] PE) (JD : D →L[ℂ] PD)
    (Sc : PE ≃ₗᵢ[ℂ] PD) (Tc : E ≃ₗᵢ[ℂ] D)
    (h : ∀ u, JD (Tc u) = Sc (JE u)) (f : PE) :
    JD (JD.adjoint (Sc f)) = Sc (JE (JE.adjoint f)) := by
  have ha : JD.adjoint (Sc f) = Tc (JE.adjoint f) := by
    apply ext_inner_left ℂ
    intro v
    obtain ⟨w, rfl⟩ := Tc.surjective v
    rw [ContinuousLinearMap.adjoint_inner_right, h, LinearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.inner_map_map, ContinuousLinearMap.adjoint_inner_right]
  rw [ha, h]

end Abstract

/-- A region of points, viewed in Euclidean coordinates. -/
def regionR3 (V : Set Point) : Set Defs.Paths.R3 := {y | (fun c => y c) ∈ V}

theorem pointEquiv_preimage_regionR3 (V : Set Point) :
    Contrib.CFD.pointEquiv ⁻¹' regionR3 V = V := rfl

theorem regionR3_isOpen {V : Set Point} (hV : IsOpen V) : IsOpen (regionR3 V) :=
  hV.preimage (by fun_prop)

theorem regionR3_isBounded {V : Set Point} (hV : Bornology.IsBounded V) :
    Bornology.IsBounded (regionR3 V) := by
  have h := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.lipschitzWith.isBounded_image hV
  apply h.subset
  intro y hy
  exact ⟨(fun c => y c), hy, rfl⟩

theorem containerAllowed_one (U' : Set Defs.Paths.R3) (a b : ℝ) :
    containerAllowed 1 U' a = containerAllowed 1 U' b := by
  ext X
  simp only [containerAllowed, mem_ofPred_eq]
  constructor <;> rintro ⟨h1, _⟩ <;>
    exact ⟨h1, fun i j hij => absurd (Subsingleton.elim i j) hij⟩

theorem containerFormDomain_one (U' : Set Defs.Paths.R3) (a b : ℝ) :
    containerFormDomain 1 U' a = containerFormDomain 1 U' b := by
  unfold containerFormDomain containerSmoothJets
  rw [containerAllowed_one U' a b]

theorem allowed_container_local (U O : Set Point) :
    allowed (.container U) 0 1 O = allowed (.container (U ∩ O)) 0 1 univ := by
  ext X
  simp only [allowed, physicalRegion, inter_univ, mem_ofPred_eq, distance]

theorem smoothCore_container_local (U O : Set Point) :
    smoothCore (.container U) 0 1 O true = smoothCore (.container (U ∩ O)) 0 1 univ true := by
  unfold smoothCore
  rw [allowed_container_local]
  rfl

theorem formDomain_container_local (U O : Set Point) :
    formDomain (.container U) 0 1 O true =
      formDomain (.container (Contrib.CFD.pointEquiv ⁻¹' regionR3 (U ∩ O))) 0 1 univ true := by
  unfold formDomain
  rw [smoothCore_container_local]
  rfl

/-- The scalar coordinate transport for the local container geometry. -/
def localScalarEquiv (U O : Set Point) : Scalar (.container U) 1 ≃ₗᵢ[ℂ] ContainerL2 1 :=
  CFD04.scalarTransport (regionR3 (U ∩ O)) 1

/-- Componentwise transport of Hilbert jets. -/
def localJetIso (U O : Set Point) : HilbertJet (.container U) 1 ≃ₗᵢ[ℂ] ContainerJet 1 :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun _ : Option (Direction 1) => localScalarEquiv U O)

theorem localJetIso_eq (U O : Set Point) (u : HilbertJet (.container U) 1) :
    localJetIso U O u =
      CFD04.jetTransport (regionR3 (U ∩ O)) 1 (jetEquiv (.container U) 1 u) := by
  ext p
  cases p <;> rfl

theorem localJetIso_scalar (U O : Set Point) (u : HilbertJet (.container U) 1) :
    scalar (localJetIso U O u) = localScalarEquiv U O (scalar u) := rfl

theorem localJetIso_domain (U O : Set Point) (u : HilbertJet (.container U) 1) :
    localJetIso U O u ∈ containerFormDomain 1 (regionR3 (U ∩ O)) 1 ↔
      u ∈ (localHilbertForm (.container U) O : Set (HilbertJet (.container U) 1)) := by
  rw [containerFormDomain_one _ 1 0, localJetIso_eq]
  change CFD04.jetTransport (regionR3 (U ∩ O)) 1 (jetEquiv (.container U) 1 u) ∈ _ ↔
    jetEquiv (.container U) 1 u ∈ formDomain (.container U) 0 1 O true
  rw [formDomain_container_local, ← CFD04.jetTransport_formDomain (regionR3 (U ∩ O)) 1 0]
  exact (CFD04.jetTransport _ 1).injective.mem_set_image

theorem localJetIso_scalar' (U O : Set Point) (u : HilbertJet (.container U) 1) :
    scalar ((localJetIso U O).toContinuousLinearEquiv u) =
      localScalarEquiv U O (scalar u) := rfl

theorem localJetIso_domain' (U O : Set Point) (u : HilbertJet (.container U) 1) :
    (localJetIso U O).toContinuousLinearEquiv u ∈ containerFormDomain 1 (regionR3 (U ∩ O)) 1 ↔
      u ∈ (localHilbertForm (.container U) O : Set (HilbertJet (.container U) 1)) :=
  localJetIso_domain U O u

/-- The carrier isometry. -/
def localCarrierEquiv (U O : Set Point) :
    physicalSpace (localHilbertForm (.container U) O : Set (HilbertJet (.container U) 1)) ≃ₗᵢ[ℂ]
      containerSpace 1 (regionR3 (U ∩ O)) 1 :=
  RESID401S.scalarCarrierEquiv
    (localHilbertForm (.container U) O : Set (HilbertJet (.container U) 1))
    (containerFormDomain 1 (regionR3 (U ∩ O)) 1)
    (localScalarEquiv U O) (localJetIso U O).toContinuousLinearEquiv
    (localJetIso_scalar' U O) (localJetIso_domain' U O)

theorem localCarrierEquiv_coe (U O : Set Point)
    (f : physicalSpace (localHilbertForm (.container U) O : Set (HilbertJet (.container U) 1))) :
    (localCarrierEquiv U O f : ContainerL2 1) = localScalarEquiv U O (f : Scalar (.container U) 1) :=
  rfl

theorem localCarrierEquiv_symm_coe (U O : Set Point)
    (h : containerSpace 1 (regionR3 (U ∩ O)) 1) :
    ((localCarrierEquiv U O).symm h : Scalar (.container U) 1) =
      (localScalarEquiv U O).symm (h : ContainerL2 1) :=
  rfl

/-- Jet isometry between the two closed form submodules. -/
def localFormEquiv (U O : Set Point) :
    localHilbertForm (.container U) O ≃ₗᵢ[ℂ] CC01.CFK.formSubmodule 1 (regionR3 (U ∩ O)) 1 where
  toFun u := ⟨localJetIso U O u, by
      have h := (localJetIso_domain U O u).mpr u.property
      rw [← CC01.CFK.formSubmodule_eq] at h
      exact h⟩
  invFun v := ⟨(localJetIso U O).symm v, by
      apply (localJetIso_domain U O _).mp
      rw [LinearIsometryEquiv.apply_symm_apply, ← CC01.CFK.formSubmodule_eq]
      exact v.property⟩
  left_inv u := Subtype.ext ((localJetIso U O).symm_apply_apply u)
  right_inv v := Subtype.ext ((localJetIso U O).apply_symm_apply v)
  map_add' u v := Subtype.ext ((localJetIso U O).map_add u v)
  map_smul' c u := Subtype.ext ((localJetIso U O).map_smul c u)
  norm_map' u := (localJetIso U O).norm_map u

theorem localResolvent_transport (U O : Set Point)
    (f : physicalSpace (localHilbertForm (.container U) O : Set (HilbertJet (.container U) 1))) :
    CC01.CFK.formResolvent 1 (regionR3 (U ∩ O)) 1 (localCarrierEquiv U O f) =
      localCarrierEquiv U O (localResolvent (.container U) O f) := by
  let := (localHilbertForm_closed (.container U) O).completeSpace_coe
  let := CC01.CFK.formComplete 1 (regionR3 (U ∩ O)) 1
  exact selfComp_adjoint_transport (localEmbedding (.container U) O)
    (CC01.CFK.formEmbedding 1 (regionR3 (U ∩ O)) 1) (localCarrierEquiv U O)
    (localFormEquiv U O) (fun u => Subtype.ext rfl) f

end SFLean.Full.W.FRONT202O
