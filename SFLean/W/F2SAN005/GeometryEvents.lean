module

public import SFLean.W.F2SAN005.EventMeasurable
public import SFLean.W.F2SAN005.BridgeProducts

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical Set MeasureTheory
open scoped BigOperators ENNReal

namespace SFLean.Full.W.F2SAN005

open SFLean.Full.Defs.Paths (R3 Time)
open SFLean.Full.Thermal.Slab
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Fix2.SAND

theorem continuous_distanceTo (g : Geometry) (A : Finset Site) : Continuous (distanceTo g A) := by
  have hc : Continuous (fun p : R3 × Site => distance g p.1 (center p.2)) := by
    cases g <;> unfold distance SFLean.Full.Thermal.Slab.center SFLean.Full.Defs.Paths.torusDistance
      SFLean.Full.Defs.Paths.project <;> fun_prop
  have h := A.finite_toSet.isCompact.continuous_sInf
    (f := fun x v => distance g x (SFLean.Full.Thermal.Slab.center v)) hc
  convert h using 1
  funext x
  unfold distanceTo
  congr 1
  ext a
  simp only [mem_ofPred_eq, mem_image, Finset.mem_coe]
  exact exists_congr (fun v => and_congr_right (fun _ => eq_comm))

theorem neighborhood_open (g : Geometry) (A : Finset Site) (n : ℕ) :
    IsOpen (neighborhood g A n) := isOpen_lt (continuous_distanceTo g A) continuous_const

theorem cutoff_eq_zero_of_not_mem (g : Geometry) (A : Finset Site) (n : ℕ) (x : R3)
    (hx : x ∉ neighborhood g A n) : cutoff g A n x = 0 := by
  have hd : 32 * ((n : ℝ) + 1) + 2 ≤ distanceTo g A x := le_of_not_gt hx
  unfold cutoff
  rw [max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

theorem project_canonical (L : SFLean.Full.Defs.Paths.Length) (x : R3) :
    SFLean.Full.Defs.Paths.project L (canonical (.torus L) x) =
      SFLean.Full.Defs.Paths.project L x := by
  funext c
  simpa only [SFLean.Full.Defs.Paths.project, canonical, PiLp.toLp_apply,
    QuotientAddGroup.equivIcoMod_symm_apply] using
      (QuotientAddGroup.equivIcoMod L.property 0).symm_apply_apply ((x c : ℝ) : AddCircle L.val)

theorem distance_canonical_left (g : Geometry) (x y : R3) :
    distance g (canonical g x) y = distance g x y := by
  cases g with
  | container U => rfl
  | torus L => exact congrArg (fun z => SFLean.Full.Defs.Paths.torusDistance L z
      (SFLean.Full.Defs.Paths.project L y)) (project_canonical L x)

theorem distance_canonical_right (g : Geometry) (x y : R3) :
    distance g x (canonical g y) = distance g x y := by
  cases g with
  | container U => rfl
  | torus L => exact congrArg (SFLean.Full.Defs.Paths.torusDistance L
      (SFLean.Full.Defs.Paths.project L x)) (project_canonical L y)

theorem neighborhood_canonical (g : Geometry) (A : Finset Site) (n : ℕ) (x : R3) :
    canonical g x ∈ neighborhood g A n ↔ x ∈ neighborhood g A n := by
  unfold neighborhood distanceTo
  simp only [mem_ofPred_eq, distance_canonical_left]

theorem physicalRegion_canonical (g : Geometry) (x : R3) :
    canonical g x ∈ physicalRegion g ↔ x ∈ physicalRegion g := by
  cases g <;> rfl

theorem colorAllowed_canonical (P : PathJob) (σ : Assignment P.q.N (P.nstar + 1))
    (x : Configuration R3 P.q.N) :
    (fun i => canonical P.q.geometry (x i)) ∈ colorAllowed P.geometry σ ↔
      x ∈ colorAllowed P.geometry σ := by
  unfold colorAllowed PathJob.geometry
  dsimp
  simp only [physicalRegion_canonical, distance_canonical_left, distance_canonical_right,
    neighborhood_canonical]

def clusterRegion {I : Type*} (g : Geometry) (r : ℝ) : Set (I → R3) :=
  {x | (∀ i, x i ∈ physicalRegion g) ∧ ∀ i j, i ≠ j → r < distance g (x i) (x j)}

theorem clusterRegion_open {I : Type*} [Fintype I] (g : Geometry) (r : ℝ)
    (hg : IsOpen (physicalRegion g)) : IsOpen (clusterRegion (I := I) g r) := by
  have h₁ : IsOpen {x : I → R3 | ∀ i, x i ∈ physicalRegion g} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => hg.preimage (continuous_apply i))
  have h₂ : IsOpen {x : I → R3 | ∀ i j, i ≠ j → r < distance g (x i) (x j)} := by
    simp only [ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro _
    have hc : Continuous (fun x : I → R3 => distance g (x i) (x j)) := by
      cases g <;> unfold distance SFLean.Full.Defs.Paths.torusDistance SFLean.Full.Defs.Paths.project <;>
        fun_prop
    exact isOpen_lt continuous_const hc
  exact h₁.inter h₂

theorem physicalRegion_open (P : PathJob) (hP : P.Valid) : IsOpen (physicalRegion P.q.geometry) := by
  have hg := hP.2.1.1
  cases heq : P.q.geometry with
  | torus L => exact isOpen_univ
  | container U => exact (heq ▸ hg).1

theorem originalAllowed_open (P : PathJob) (hP : P.Valid) : IsOpen (originalAllowed P.geometry) :=
  clusterRegion_open _ _ (physicalRegion_open P hP)

def unmarkedSurvival (P : PathJob) (σ : Assignment P.q.N (P.nstar + 1)) :
    Set ({i : Fin P.q.N // σ i = none} → Path 1) :=
  {w | ∀ t : Time, (fun i => w i t 0) ∈ clusterRegion P.q.geometry (radius P.q)}

theorem unmarkedSurvival_open (P : PathJob) (hP : P.Valid)
    (σ : Assignment P.q.N (P.nstar + 1)) : IsOpen (unmarkedSurvival P σ) := by
  let F (w : {i : Fin P.q.N // σ i = none} → Path 1) :
      C(Time, {i : Fin P.q.N // σ i = none} → R3) :=
    ⟨fun t i => w i t 0, by fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ({i : Fin P.q.N // σ i = none} → Path 1) × Time =>
      fun i => p.1 i p.2 0)
    fun_prop
  simpa only [preimage_ofPred_eq, range_subset_iff, F, unmarkedSurvival,
    ContinuousMap.coe_mk] using
    (ContinuousMap.isOpen_setOfPred_range_subset
      (clusterRegion_open P.q.geometry (radius P.q) (physicalRegion_open P hP))).preimage hF

def markedSurvival (P : PathJob) (n : Fin (P.nstar + 1)) : Set (Path 1) :=
  {w | ∀ t : Time, w t 0 ∈ neighborhood P.q.geometry P.sites n}

theorem markedSurvival_open (P : PathJob) (n : Fin (P.nstar + 1)) :
    IsOpen (markedSurvival P n) := by
  simpa only [preimage_ofPred_eq, range_subset_iff, markedSurvival, particle,
    ContinuousMap.coe_mk] using
    (ContinuousMap.isOpen_setOfPred_range_subset
      (neighborhood_open P.q.geometry P.sites n)).preimage (continuous_particle 1 0)

def markColor (P : PathJob) (σ : Assignment P.q.N (P.nstar + 1))
    (i : Fin P.q.N) : Fin (P.nstar + 1) := (σ i).getD 0

theorem some_markColor (P : PathJob) (σ : Assignment P.q.N (P.nstar + 1))
    (i : Fin P.q.N) (hi : σ i ≠ none) : σ i = some (markColor P σ i) := by
  cases heq : σ i with
  | none => exact (hi heq).elim
  | some n => simp [markColor, heq]

end SFLean.Full.W.F2SAN005
