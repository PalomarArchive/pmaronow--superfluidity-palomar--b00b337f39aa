module

public import SFLean.W.FRONT202O.TorusCore
public import SFLean.W.FRONT202O.RegularHeatConj
public import SFLean.W.FRONT202O.ContainerCarrier
public import SFLean.W.HFKA06.PeriodicHeat
public import SFLean.Full.Contrib.FRONT202O.TorusTruncation

@[expose] public section

/-! Given the core truncation, the native torus carrier, form resolvent and
heat are unitarily equivalent to HFKA06's flat periodic ones on `flatRegion`. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.FRONT202O
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.BHYP
open SFLean.Full.Operators (makeJet scalar FormJet physicalSpace)
open SFLean.Full.W.THW007 SFLean.Full.W.RESID320 SFLean.Full.W.RESID413S

theorem smoothCore_torus_mono (L : OAI.HardSphere.Length) {O' O : Set Point} (h : O' ⊆ O) :
    smoothCore (.torus L) 0 1 O' true ⊆ smoothCore (.torus L) 0 1 O true := by
  rintro u ⟨f, hf, hp, hc, hs, hb, hm, hd, rfl⟩
  refine ⟨f, hf, hp, hc, ?_, hb, hm, hd, rfl⟩
  intro X hX
  obtain ⟨h1, h2⟩ := hs hX
  exact ⟨fun i => ⟨(h1 i).1, h ((h1 i).2)⟩, h2⟩

theorem formDomain_torus_eq (htr : Contrib.FRONT202O.TorusCoreTruncationStatement)
    (L : OAI.HardSphere.Length) (O : Set Point) :
    formDomain (.torus L) 0 1 O true =
      formDomain (.torus L) 0 1 (Contrib.RESID321.nativeRegion (.torus L) O) true := by
  apply Subset.antisymm
  · exact closure_minimal (htr L O) isClosed_closure
  · exact closure_mono (smoothCore_torus_mono L (RESID321.nativeRegion_subset _ O))

theorem torusJetIso_eq_map (L : OAI.HardSphere.Length) (u : HilbertJet (.torus L) 1) :
    torusJetIso L u = torusJetMap L (jetEquiv (.torus L) 1 u) := by
  simp only [torusJetMap, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem torusJetIso_domain (htr : Contrib.FRONT202O.TorusCoreTruncationStatement)
    (L : OAI.HardSphere.Length) (O : Set Point) (u : HilbertJet (.torus L) 1) :
    (torusJetIso L).toContinuousLinearEquiv u ∈
        periodicFormDomain (Direction 1) L (flatRegion L O) ↔
      u ∈ (localHilbertForm (.torus L) O : Set (HilbertJet (.torus L) 1)) := by
  rw [← torusJetMap_formDomain L O]
  change torusJetIso L u ∈ _ ↔ jetEquiv (.torus L) 1 u ∈ formDomain (.torus L) 0 1 O true
  rw [torusJetIso_eq_map, (torusJetMap L).injective.mem_set_image, formDomain_torus_eq htr L O]

theorem torusJetIso_scalar (L : OAI.HardSphere.Length) (u : HilbertJet (.torus L) 1) :
    scalar ((torusJetIso L).toContinuousLinearEquiv u) = torusScalarEquiv L (scalar u) := rfl

/-- The carrier isometry on the torus. -/
def torusCarrierEquiv (htr : Contrib.FRONT202O.TorusCoreTruncationStatement)
    (L : OAI.HardSphere.Length) (O : Set Point) :
    physicalSpace (localHilbertForm (.torus L) O : Set (HilbertJet (.torus L) 1)) ≃ₗᵢ[ℂ]
      physicalSpace (periodicFormDomain (Direction 1) L (flatRegion L O)) :=
  RESID401S.scalarCarrierEquiv
    (localHilbertForm (.torus L) O : Set (HilbertJet (.torus L) 1))
    (periodicFormDomain (Direction 1) L (flatRegion L O))
    (torusScalarEquiv L) (torusJetIso L).toContinuousLinearEquiv
    (torusJetIso_scalar L) (torusJetIso_domain htr L O)

theorem torusCarrierEquiv_coe (htr : Contrib.FRONT202O.TorusCoreTruncationStatement)
    (L : OAI.HardSphere.Length) (O : Set Point)
    (f : physicalSpace (localHilbertForm (.torus L) O : Set (HilbertJet (.torus L) 1))) :
    (torusCarrierEquiv htr L O f : PeriodicL2 (Direction 1) L) =
      torusScalarEquiv L (f : Scalar (.torus L) 1) := rfl

theorem torusCarrierEquiv_symm_coe (htr : Contrib.FRONT202O.TorusCoreTruncationStatement)
    (L : OAI.HardSphere.Length) (O : Set Point)
    (h : physicalSpace (periodicFormDomain (Direction 1) L (flatRegion L O))) :
    ((torusCarrierEquiv htr L O).symm h : Scalar (.torus L) 1) =
      (torusScalarEquiv L).symm (h : PeriodicL2 (Direction 1) L) := rfl

theorem jetScale_sqrt_one {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] (x : FormJet H ι) :
    HFKA06.jetScale (fun _ : ι => Real.sqrt 1) x = x := by
  ext p
  cases p <;> simp [HFKA06.jetScale_apply, Real.sqrt_one]

theorem mem_weightedCore_one (L : OAI.HardSphere.Length) (O : Set Point)
    (x : FormJet (PeriodicL2 (Direction 1) L) (Direction 1)) :
    x ∈ HFKA06.weightedCore (Direction 1) L (fun _ => 1) (flatRegion L O) ↔
      x ∈ periodicFormDomain (Direction 1) L (flatRegion L O) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    change HFKA06.jetScale (fun _ : Direction 1 => Real.sqrt 1) w ∈ _
    rw [jetScale_sqrt_one]
    exact hw
  · intro hx
    exact ⟨x, hx, jetScale_sqrt_one x⟩

/-- Jet isometry onto the weighted core with unit rates. -/
def torusFormEquiv (htr : Contrib.FRONT202O.TorusCoreTruncationStatement)
    (L : OAI.HardSphere.Length) (O : Set Point) :
    localHilbertForm (.torus L) O ≃ₗᵢ[ℂ]
      HFKA06.weightedCore (Direction 1) L (fun _ => 1) (flatRegion L O) where
  toFun u := ⟨torusJetIso L u,
    (mem_weightedCore_one L O _).mpr ((torusJetIso_domain htr L O u).mpr u.property)⟩
  invFun v := ⟨(torusJetIso L).symm v, by
      apply (torusJetIso_domain htr L O _).mp
      change torusJetIso L ((torusJetIso L).symm v) ∈ _
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact (mem_weightedCore_one L O _).mp v.property⟩
  left_inv u := Subtype.ext ((torusJetIso L).symm_apply_apply u)
  right_inv v := Subtype.ext ((torusJetIso L).apply_symm_apply v)
  map_add' u v := Subtype.ext ((torusJetIso L).map_add u v)
  map_smul' c u := Subtype.ext ((torusJetIso L).map_smul c u)
  norm_map' u := (torusJetIso L).norm_map u

theorem torusResolvent_transport (htr : Contrib.FRONT202O.TorusCoreTruncationStatement)
    (L : OAI.HardSphere.Length) (O : Set Point)
    (f : physicalSpace (localHilbertForm (.torus L) O : Set (HilbertJet (.torus L) 1))) :
    HFKA06.formResolvent (Direction 1) L (fun _ => 1) (fun _ => one_pos) (flatRegion L O)
        (torusCarrierEquiv htr L O f) =
      torusCarrierEquiv htr L O (localResolvent (.torus L) O f) := by
  let := (localHilbertForm_closed (.torus L) O).completeSpace_coe
  let := HFKA06.weightedCore_complete (Direction 1) L (fun _ => 1) (fun _ => one_pos)
    (flatRegion L O)
  exact selfComp_adjoint_transport (localEmbedding (.torus L) O)
    (HFKA06.formEmbedding (Direction 1) L (fun _ => 1) (flatRegion L O))
    (torusCarrierEquiv htr L O) (torusFormEquiv htr L O) (fun u => Subtype.ext rfl) f

theorem torusHeat_transport (htr : Contrib.FRONT202O.TorusCoreTruncationStatement)
    (L : OAI.HardSphere.Length) (O : Set Point) (t : ℝ)
    (f : physicalSpace (localHilbertForm (.torus L) O : Set (HilbertJet (.torus L) 1))) :
    HFKA06.formHeat (Direction 1) L (fun _ => 1) (fun _ => one_pos) (flatRegion L O) t
        (torusCarrierEquiv htr L O f) =
      torusCarrierEquiv htr L O (localHeat (.torus L) O t f) :=
  regularHeat_conj_apply (torusCarrierEquiv htr L O) (localResolvent (.torus L) O)
    (localResolvent_positive _ _).isSelfAdjoint _ (torusResolvent_transport htr L O) t f

end SFLean.Full.W.FRONT202O
