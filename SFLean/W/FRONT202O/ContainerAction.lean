module

public import SFLean.W.FRONT202O.ContainerKernel
public import SFLean.W.FRONT08S.Core
public import SFLean.W.RESID413S.BridgeAction

@[expose] public section

/-! The container branch of the smooth-core bridge action, for every carrier
vector and every starting point. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FRONT202O
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW007 SFLean.Full.W.RESID320 SFLean.Full.W.RESID413S

/-- With no admissible point the local carrier is zero. -/
theorem localCarrier_eq_zero_of_empty (U O : Set Point) (hV : U ∩ O = ∅)
    (f : LocalCarrier U O) : f = 0 := by
  have hcore : ∀ v ∈ (FRONT08S.localScalarCore (.container U) O :
      Set (Scalar (.container U) 1)), v ∈ ({0} : Set (Scalar (.container U) 1)) := by
    rintro _ ⟨u, ⟨φ, -, -, -, hs, -, hφ, -, rfl⟩, rfl⟩
    have hz : tsupport φ = ∅ := by
      apply eq_empty_of_subset_empty
      intro X hX
      have h0 : X 0 ∈ U ∩ O := (hs hX).1 0
      rw [hV] at h0
      exact h0.elim
    have hφ0 : φ = 0 := tsupport_eq_empty_iff.mp hz
    subst hφ0
    exact MemLp.toLp_zero hφ
  have hf : (f : Scalar (.container U) 1) ∈
      closure (FRONT08S.localScalarCore (.container U) O : Set (Scalar (.container U) 1)) :=
    (le_of_eq (FRONT08S.local_carrier_eq_core_closure (.container U) O)) f.property
  have h0 := closure_mono hcore hf
  rw [closure_singleton] at h0
  exact Subtype.ext h0

/-- The container branch, for every carrier vector and every start. -/
theorem container_rowAction (U : Set Point) (hg : geometryValid (.container U))
    (O : Set Point) (hO : IsOpen O) (s : Defs.Paths.Duration) (f : LocalCarrier U O) :
    ∀ᵐ X ∂configLaw (.container U) 1,
      ∀ hr : MemLp (Contrib.RESID321.nativeHalfRow (.container U) O s X) 2
          (configLaw (.container U) 1),
        inner ℂ (hr.toLp (Contrib.RESID321.nativeHalfRow (.container U) O s X))
            (f : Scalar (.container U) 1) =
          (localHeat (.container U) O (s.val / 2) f : Scalar (.container U) 1) X := by
  obtain ⟨⟨hUo, hUb, -⟩, -⟩ := hg
  rcases (U ∩ O).eq_empty_or_nonempty with hV | hV
  · have hf := localCarrier_eq_zero_of_empty U O hV f
    subst hf
    filter_upwards [Lp.coeFn_zero ℂ 2 (configLaw (.container U) 1)] with X hX hr
    have h1 : localHeat (.container U) O (s.val / 2) (0 : LocalCarrier U O) = 0 := map_zero _
    rw [h1]
    change inner ℂ _ (0 : Scalar (.container U) 1) = (0 : Scalar (.container U) 1) X
    rw [inner_zero_right, hX]
    rfl
  · filter_upwards [localHeat_container_ae U O (regionR3_isOpen (hUo.inter hO))
      (regionR3_isBounded (hUb.subset inter_subset_left)) hV s f] with X hX hr
    rw [RESID413S.nativeHalfRow_inner, hX]

end SFLean.Full.W.FRONT202O
