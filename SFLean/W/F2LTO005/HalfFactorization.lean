module

public import SFLean.Full.Fix2.LTOR.MassNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.F2LTO005
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem prefixTime_equal_durations (t : Duration) (s : Time) :
    (prefixTime t t s).val = s.val / 2 := by
  unfold prefixTime
  dsimp
  field_simp [ne_of_gt t.property]
  ring

theorem suffixTime_equal_durations (t : Duration) (s : Time) :
    (suffixTime t t s).val = (1 + s.val) / 2 := by
  unfold suffixTime
  dsimp
  field_simp [ne_of_gt t.property]
  ring

theorem prefix_minusTime (t : Duration) (s : Time) (hs : s.val ≤ 1/2) :
    prefixTime t t (minusTime s) = s := by
  apply Subtype.ext
  rw [prefixTime_equal_durations]
  change min 1 (2*s.val) / 2 = s.val
  rw [min_eq_right (by linarith)]
  ring

theorem suffix_plusTime (t : Duration) (s : Time) (hs : 1/2 ≤ s.val) :
    suffixTime t t (plusTime s) = s := by
  apply Subtype.ext
  rw [suffixTime_equal_durations]
  change (1 + max 0 (2*s.val-1)) / 2 = s.val
  rw [max_eq_right (by linarith)]
  ring

theorem minusExtension_split (p : SlabParams) (x : ContainerPath 1)
    (s : Time) (hs : s.val ≤ 1/2) :
    minusExtension p (containerParticlePath 1 (splitEuclidean 1 p.t p.t x).2.1 0) s =
      particlePath 1 (side p) (projectedPath 1 (side p) x) 0 s := by
  change project (side p) (x (prefixTime p.t p.t (minusTime s)) 0) = _
  rw [prefix_minusTime p.t s hs]
  rfl

theorem plusExtension_split (p : SlabParams) (x : ContainerPath 1)
    (s : Time) (hs : 1/2 ≤ s.val) :
    plusExtension p (containerParticlePath 1 (splitEuclidean 1 p.t p.t x).2.2 0) s =
      particlePath 1 (side p) (projectedPath 1 (side p) x) 0 s := by
  change project (side p) (x (suffixTime p.t p.t (plusTime s)) 0) = _
  rw [suffix_plusTime p.t s hs]
  rfl

theorem permitted_split_iff (hd : HalfDependenceStatement)
    (p : SlabParams) (hs : standing p) (E : Exposed p) (i j : Row p)
    (x : ContainerPath 1) :
    particlePath 1 (side p) (projectedPath 1 (side p) x) 0 ∈ permitted p E i j ↔
      minusSuccess p E i
        (minusExtension p (containerParticlePath 1 (splitEuclidean 1 p.t p.t x).2.1 0)) ∧
      plusSuccess p E j
        (plusExtension p (containerParticlePath 1 (splitEuclidean 1 p.t p.t x).2.2 0)) := by
  let ω := particlePath 1 (side p) (projectedPath 1 (side p) x) 0
  let ωm := minusExtension p (containerParticlePath 1 (splitEuclidean 1 p.t p.t x).2.1 0)
  let ωp := plusExtension p (containerParticlePath 1 (splitEuclidean 1 p.t p.t x).2.2 0)
  have hm : ∀ s : Time, s.val ≤ 1/2 → ωm s = ω s := minusExtension_split p x
  have hp : ∀ s : Time, 1/2 ≤ s.val → ωp s = ω s := plusExtension_split p x
  have hminus := (hd p hs).1 (E.1.1 i) ωm ω hm
  have hplus := (hd p hs).2 (E.1.2 j) ωp ω hp
  change (halfMinus p (E.1.1 i) ω ∧ halfPlus p (E.1.2 j) ω ∧ avoidsFrozen p E ω) ↔
    (halfMinus p (E.1.1 i) ωm ∧ _) ∧ (halfPlus p (E.1.2 j) ωp ∧ _)
  constructor
  · rintro ⟨hl, hr, ha⟩
    refine ⟨⟨hminus.mpr hl, ?_⟩, ⟨hplus.mpr hr, ?_⟩⟩
    · intro k l η he s htime
      rw [hm s htime]
      exact ha k l η he s
    · intro k l η he s htime
      rw [hp s htime]
      exact ha k l η he s
  · rintro ⟨⟨hl, hal⟩, ⟨hr, har⟩⟩
    refine ⟨hminus.mp hl, hplus.mp hr, ?_⟩
    intro k l η he s
    by_cases htime : s.val ≤ 1/2
    · rw [← hm s htime]
      exact hal k l η he s htime
    · have htime' : 1/2 ≤ s.val := (le_of_not_ge htime)
      rw [← hp s htime']
      exact har k l η he s htime'

end SFLean.Full.W.F2LTO005
