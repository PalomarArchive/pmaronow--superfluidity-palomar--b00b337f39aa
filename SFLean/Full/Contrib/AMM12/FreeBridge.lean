module

public import SFLean.Full.Contrib.AMM.KernelLeaves

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.Contrib.AMM12
open SFLean.Full.Thermal.Slab SFLean.Full.Defs.Paths

def translatePath (v : R3) (w : SinglePath) : SinglePath :=
  ⟨fun a => v + w a, by fun_prop⟩

/-- Borel tests of the first half which are invariant under a common spatial shift. -/
def FirstHalfEvent (B : Set SinglePath) : Prop :=
  MeasurableSet B ∧
  (∀ w z : SinglePath, (∀ a : Time, a.val ≤ 1/2 → w a = z a) →
    (w ∈ B ↔ z ∈ B)) ∧
  (∀ v w, translatePath v w ∈ B ↔ w ∈ B)

/-- Domination by free motion after discarding the opposite half's endpoint density.
The backward test is reanchored at z in the periodic case. -/
def FirstHalfBridgeDominationStatement : Prop :=
  ∃ H : ℝ, 0 < H ∧ ∀ g : Geometry, geometricRanges g →
    ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ B : Set SinglePath, FirstHalfEvent B →
    ∀ y z : R3, ∀ backward : Bool,
      freeBridge g 1 (2*t) (fun _ => y) (fun _ => z)
        {w | (if backward then reversed (particle w 0) else particle w 0) ∈ B} ≤
      ENNReal.ofReal (H*t^(-3/2 : ℝ)) *
        motion (2*t) (if backward then z else y) B

/-- Extend the supplied motion estimate to durations at most two. -/
def ExitLaplaceExtensionStatement : Prop :=
  ExitLaplaceStatement →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ u k y,
      0 < u → u ≤ 2 → motion u y {w | k ≤ halfExitCount w} ≤
        ENNReal.ofReal (C*Real.exp (-c*(k:ℝ)^2/u))

end SFLean.Full.Contrib.AMM12
