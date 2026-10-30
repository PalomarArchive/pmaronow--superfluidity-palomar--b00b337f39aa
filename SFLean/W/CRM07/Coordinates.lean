module

public import SFLean.Full.Contrib.CRM.OpenDomain

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CRM07
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CRM

theorem flatten_injective (j : ℕ) : Function.Injective (flatten j) := by
  intro X Y h
  funext i c
  exact congrArg (fun z => z (i, c)) h

theorem mem_flatDomain (U : Set Point) (r : ℝ) (j : ℕ) (X : Config j) :
    flatten j X ∈ flatDomain U r j ↔ X ∈ allowed (.container U) r j univ := by
  constructor
  · rintro ⟨Y, hY, h⟩
    exact (flatten_injective j h) ▸ hY
  · intro hX
    exact ⟨X, hX, rfl⟩

theorem allowed_toStart (U : Set Point) (r : ℝ) (j : ℕ) (X : Config j) :
    SFLean.Full.Contrib.ARM.toStart X ∈
        SFLean.Full.Thermal.Slab.allowed (pathGeometry (.container U)) j r ↔
      X ∈ allowed (.container U) r j univ := by
  simp [SFLean.Full.Thermal.Slab.allowed, pathGeometry,
    SFLean.Full.Thermal.Slab.physicalRegion, SFLean.Full.Thermal.Slab.distance,
    allowed, physicalRegion, distance, SFLean.Full.Contrib.ARM.toStart,
    EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]

theorem bridgePoint_eq (j : ℕ) (t : SFLean.Full.Defs.Paths.Duration) (X Y : Config j)
    (noise : Direction j → SFLean.Full.Defs.Paths.Noise) (s : SFLean.Full.Defs.Paths.Time) :
    SFLean.Full.Contrib.BHYP.bridgePoint (Direction j) (fun _ => 1) t
        (flatten j X) (flatten j Y) noise s =
      flatten j (fun i => WithLp.ofLp
        (SFLean.Full.Defs.Paths.euclideanPaths j t
          (SFLean.Full.Contrib.ARM.toStart X)
          (SFLean.Full.Contrib.ARM.toStart Y) noise s i)) := by
  ext p
  simp [SFLean.Full.Contrib.BHYP.bridgePoint, flatten,
    SFLean.Full.Defs.Paths.euclideanPaths, SFLean.Full.Contrib.ARM.toStart]

theorem bridge_survival (U : Set Point) (r : ℝ) (j : ℕ)
    (t : SFLean.Full.Defs.Paths.Duration) (X Y : Config j)
    (noise : Direction j → SFLean.Full.Defs.Paths.Noise) :
    (∀ s, SFLean.Full.Contrib.BHYP.bridgePoint (Direction j) (fun _ => 1) t
      (flatten j X) (flatten j Y) noise s ∈ flatDomain U r j) ↔
    SFLean.Full.Defs.Paths.euclideanPaths j t
        (SFLean.Full.Contrib.ARM.toStart X) (SFLean.Full.Contrib.ARM.toStart Y) noise ∈
      SFLean.Full.Thermal.Slab.survival (pathGeometry (.container U)) j r := by
  change (∀ s, _) ↔ ∀ s, _
  apply forall_congr'
  intro s
  rw [bridgePoint_eq, mem_flatDomain]
  exact (allowed_toStart U r j _).symm

theorem container_allowed_open (U : Set Point) (hU : IsOpen U) (r : ℝ) (j : ℕ) :
    IsOpen (SFLean.Full.Thermal.Slab.allowed (pathGeometry (.container U)) j r) := by
  have hregion : IsOpen (WithLp.ofLp ⁻¹' U : Set SFLean.Full.Defs.Paths.R3) :=
    hU.preimage (PiLp.continuous_ofLp 2 _)
  change IsOpen ({X : SFLean.Full.Defs.Paths.Start j |
      ∀ i, X i ∈ (WithLp.ofLp ⁻¹' U : Set SFLean.Full.Defs.Paths.R3)} ∩
    {X | ∀ i k, i ≠ k → r < ‖X i - X k‖})
  apply IsOpen.inter
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => hregion.preimage (continuous_apply i)
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k =>
      isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by fun_prop)

theorem container_survival_measurable (U : Set Point) (hU : IsOpen U) (r : ℝ) (j : ℕ) :
    MeasurableSet (SFLean.Full.Thermal.Slab.survival (pathGeometry (.container U)) j r) := by
  have h := ContinuousMap.isOpen_setOfPred_mapsTo (X := SFLean.Full.Defs.Paths.Time)
    isCompact_univ (container_allowed_open U hU r j)
  apply IsOpen.measurableSet
  simpa only [SFLean.Full.Thermal.Slab.survival, mapsTo_univ_iff, mem_ofPred_eq] using h

end SFLean.Full.W.CRM07
