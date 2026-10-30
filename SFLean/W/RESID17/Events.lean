module

public import SFLean.Full.Contrib.AMM12.FreeBridge
public import SFLean.W.AMM13.BridgeEvents

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.RESID17
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib.AMM12 SFLean.Full.Contrib.AMM13

def stretchTime : C(Time, Time) :=
  ⟨fun a => clampTime (2*a.val), by unfold clampTime; fun_prop⟩

def stretch (w : SinglePath) : SinglePath := w.comp stretchTime

def stretchedEvent (B : Set SinglePath) : Set SinglePath := stretch ⁻¹' B

theorem stretch_continuous : Continuous stretch :=
  ContinuousMap.continuous_precomp stretchTime

theorem stretch_left_firstHalf (w : SinglePath) (a : Time) (ha : a.val ≤ 1/2) :
    stretch (left w) a = w a := by
  change w (leftTime (clampTime (2*a.val))) = w a
  congr 1
  apply Subtype.ext
  change min 1 (max 0 (2*a.val))/2 = a.val
  rw [max_eq_right (by linarith [a.property.1]), min_eq_right (by linarith)]
  ring

theorem stretch_left_mem {B : Set SinglePath} (hB : FirstHalfEvent B)
    (w : SinglePath) : stretch (left w) ∈ B ↔ w ∈ B :=
  hB.2.1 _ _ (stretch_left_firstHalf w)

theorem stretchedEvent_measurable {B : Set SinglePath} (hB : MeasurableSet B) :
    MeasurableSet (stretchedEvent B) := hB.preimage stretch_continuous.measurable

theorem stretchedEvent_translationInvariant {B : Set SinglePath}
    (hB : FirstHalfEvent B) : TranslationInvariant (stretchedEvent B) := by
  intro v w
  change translatePath v (stretch w) ∈ B ↔ stretch w ∈ B
  exact hB.2.2 v (stretch w)

theorem left_reversed (w : SinglePath) : left (reversed w) = right w := by
  apply ContinuousMap.ext
  intro a
  change w (clampTime (1-a.val/2)) = w (rightTime a)
  congr 1
  apply Subtype.ext
  change min 1 (max 0 (1-a.val/2)) = 1-a.val/2
  rw [max_eq_right (by linarith [a.property.2]),
    min_eq_right (by linarith [a.property.1])]

theorem prefix_stretchedEvent {B : Set SinglePath} (hB : FirstHalfEvent B) :
    AMM13.prefixEvent (stretchedEvent B) = {w : Path 1 | particle w 0 ∈ B} := by
  ext w
  exact stretch_left_mem hB (particle w 0)

theorem suffix_stretchedEvent {B : Set SinglePath} (hB : FirstHalfEvent B) :
    AMM13.suffixEvent (stretchedEvent B) =
      {w : Path 1 | reversed (particle w 0) ∈ B} := by
  ext w
  change stretch (right (particle w 0)) ∈ B ↔ reversed (particle w 0) ∈ B
  rw [← left_reversed]
  exact stretch_left_mem hB _

end SFLean.Full.W.RESID17
