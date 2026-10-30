module

public import SFLean.W.FRONT202O.TorusCoordinates
public import SFLean.W.RESID321.Bridge

@[expose] public section

/-! The flat periodic open set corresponding to the native torus region. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FRONT202O
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.BHYP

/-- The native torus region, lifted to flat coordinates. -/
def coverRegion (L : OAI.HardSphere.Length) (O : Set Point) : Set (Direction 1 → ℝ) :=
  {x | (fun c => x (0, c)) ∈ Contrib.RESID321.nativeRegion (.torus L) O}

/-- Its image in the flat torus. -/
def flatRegion (L : OAI.HardSphere.Length) (O : Set Point) : Set (Periodic (Direction 1) L) :=
  periodicProject (Direction 1) L '' coverRegion L O

theorem coverRegion_isOpen (L : OAI.HardSphere.Length) {O : Set Point} (hO : IsOpen O) :
    IsOpen (coverRegion L O) :=
  (RESID321.nativeRegion_isOpen (.torus L) hO).preimage (by fun_prop)

theorem periodicProject_isOpenMap (L : OAI.HardSphere.Length) :
    IsOpenMap (periodicProject (Direction 1) L) := by
  have hs : Function.Surjective (fun t : ℝ => (t : AddCircle L.val)) := by
    intro x
    exact ⟨(AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0 x).val, AddCircle.coe_equivIco⟩
  exact IsOpenMap.piMap (fun _ : Direction 1 => QuotientAddGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall fun _ => hs)

theorem flatRegion_isOpen (L : OAI.HardSphere.Length) {O : Set Point} (hO : IsOpen O) :
    IsOpen (flatRegion L O) :=
  periodicProject_isOpenMap L _ (coverRegion_isOpen L hO)

theorem coverRegion_lift_iff (L : OAI.HardSphere.Length) (O : Set Point)
    (x : Direction 1 → ℝ) (k : Direction 1 → ℤ) :
    UFK07S.liftEndpoint (Direction 1) L x k ∈ coverRegion L O ↔ x ∈ coverRegion L O := by
  exact RESID321.nativeRegion_torus_shift_iff L O (fun c => k (0, c)) (fun c => x (0, c))

theorem eq_lift_representative (L : OAI.HardSphere.Length) (x : Direction 1 → ℝ) :
    ∃ k, x = UFK07S.liftEndpoint (Direction 1) L
      (periodicRepresentative (Direction 1) L (periodicProject (Direction 1) L x)) k := by
  have hx : x ∈ UFK07S.tileIndex (Direction 1) L ⁻¹'
      {UFK07S.tileIndex (Direction 1) L x} := rfl
  rw [UFK07S.tile_eq_image] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  set k := UFK07S.tileIndex (Direction 1) L x
  have hyx' : UFK07S.liftEndpoint (Direction 1) L y k = x := hyx
  refine ⟨k, ?_⟩
  have hp : periodicProject (Direction 1) L x = periodicProject (Direction 1) L y := by
    rw [← hyx']
    exact UFK07S.project_lift (Direction 1) L y k
  rw [hp, UFK07S.representative_project _ L hy]
  exact hyx'.symm

theorem coverRegion_iff_representative (L : OAI.HardSphere.Length) (O : Set Point)
    (x : Direction 1 → ℝ) :
    x ∈ coverRegion L O ↔
      periodicRepresentative (Direction 1) L (periodicProject (Direction 1) L x) ∈
        coverRegion L O := by
  obtain ⟨k, hk⟩ := eq_lift_representative L x
  conv_lhs => rw [hk]
  exact coverRegion_lift_iff L O _ k

theorem mem_flatRegion_iff (L : OAI.HardSphere.Length) (O : Set Point)
    (θ : Periodic (Direction 1) L) :
    θ ∈ flatRegion L O ↔ periodicRepresentative (Direction 1) L θ ∈ coverRegion L O := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (coverRegion_iff_representative L O y).mp hy
  · intro h
    exact ⟨_, h, UFK07S.project_representative θ⟩

theorem preimage_flatRegion (L : OAI.HardSphere.Length) (O : Set Point) :
    periodicProject (Direction 1) L ⁻¹' flatRegion L O = coverRegion L O := by
  ext x
  rw [mem_preimage, mem_flatRegion_iff]
  exact (coverRegion_iff_representative L O x).symm

theorem projOne_mem_flatRegion_iff (L : OAI.HardSphere.Length) (O : Set Point)
    (X : Config 1) :
    projOne L X ∈ flatRegion L O ↔ X 0 ∈ Contrib.RESID321.nativeRegion (.torus L) O := by
  change curryEquiv.symm X ∈ periodicProject (Direction 1) L ⁻¹' flatRegion L O ↔ _
  rw [preimage_flatRegion]
  rfl

theorem repOne_mem_iff (L : OAI.HardSphere.Length) (O : Set Point)
    (θ : Periodic (Direction 1) L) :
    θ ∈ flatRegion L O ↔ repOne L θ 0 ∈ Contrib.RESID321.nativeRegion (.torus L) O := by
  rw [mem_flatRegion_iff]
  rfl

end SFLean.Full.W.FRONT202O
