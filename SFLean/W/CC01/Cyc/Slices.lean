module

public import SFLean.W.CC01.Cyc.Products

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.CC01.Cyc
open SFLean.Full.Defs.Paths SFLean.Full.Cycles

def sliceBridge (n : ℕ) (L : Length) : Loop L → ConfigurationPath (n + 1) L :=
  SFLean.Full.W.CYW011.sliceLoop (n + 1) (Nat.succ_pos n) L

theorem continuous_sliceBridge (n : ℕ) (L : Length) : Continuous (sliceBridge n L) :=
  SFLean.Full.W.CYW011.continuous_sliceLoop _ _ _

theorem sliceBridge_one (L : Length) (x : ConfigurationPath 1 L) :
    sliceBridge 0 L (particlePath 1 L x 0) = x := by
  ext u i c
  have hi : i = 0 := Fin.eq_zero i
  subst i
  have ht : SFLean.Full.W.CYW011.sliceTime 1 (Nat.succ_pos 0) 0 u = u := by
    apply Subtype.ext
    simp [SFLean.Full.W.CYW011.sliceTime]
  change x (SFLean.Full.W.CYW011.sliceTime 1 _ 0 u) 0 c = x u 0 c
  rw [ht]

def stepSlice (n : ℕ) (L : Length) (p : Loop L × Loop L) : ConfigurationPath (n + 2) L :=
  prependPath (p.1, sliceBridge n L p.2)

theorem continuous_stepSlice (n : ℕ) (L : Length) : Continuous (stepSlice n L) :=
  (continuous_prependPath (n + 1) L).comp
    (continuous_fst.prodMk ((continuous_sliceBridge n L).comp continuous_snd))

theorem duration_step (n : ℕ) (β : Duration) :
    addDuration β (multipleDuration (n + 1) (Nat.succ_pos n) β) =
      multipleDuration (n + 2) (by omega) β := by
  apply Subtype.ext
  simp [addDuration, multipleDuration, Nat.cast_add, Nat.cast_one]
  ring

theorem sliceBridge_step (n : ℕ) (L : Length) (β : Duration) (γ : Loop L) :
    sliceBridge (n + 1) L γ = stepSlice n L
      (SFLean.Full.W.SLW040.splitPair β
        (multipleDuration (n + 1) (Nat.succ_pos n) β) γ) := by
  have hb := β.property
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hn2 : (n + 2 : ℝ) ≠ 0 := by positivity
  ext u i c
  refine Fin.cases ?_ (fun j => ?_) i
  · change γ (SFLean.Full.W.CYW011.sliceTime (n + 1 + 1) _ 0 u) c =
      γ (prefixTime β (multipleDuration (n + 1) _ β) u) c
    apply congrArg (fun v : Time => γ v c)
    apply Subtype.ext
    dsimp [SFLean.Full.W.CYW011.sliceTime, prefixTime, multipleDuration, addDuration]
    push_cast
    field_simp
    <;> ring
  · change γ (SFLean.Full.W.CYW011.sliceTime (n + 1 + 1) _ j.succ u) c =
      γ (suffixTime β (multipleDuration (n + 1) _ β)
        (SFLean.Full.W.CYW011.sliceTime (n + 1) _ j u)) c
    apply congrArg (fun v : Time => γ v c)
    apply Subtype.ext
    dsimp [SFLean.Full.W.CYW011.sliceTime, suffixTime, multipleDuration, addDuration]
    push_cast
    field_simp
    <;> ring

end SFLean.Full.W.CC01.Cyc
