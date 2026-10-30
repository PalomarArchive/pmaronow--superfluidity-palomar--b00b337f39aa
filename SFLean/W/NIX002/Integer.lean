module

public import SFLean.Full.Normal.BridgeNodes
public import SFLean.Full.Defs.Paths.OAIBridge
public import SFLean.Full.Defs.Paths.LiftNodes
public import SFLean.W.PATH013.Winding

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace SFLean.Full.W.NIX002
open SFLean.Full.Defs.Paths

theorem displacement_measurable : LiftDisplacementMeasurableStatement :=
  PATH013.measurable_displacement lift_exists lift_displacement_unique

theorem winding_measurable (N : ℕ) (L : Length) : Measurable (winding N L) :=
  PATH013.measurable_winding lift_exists lift_displacement_unique N L

theorem integerPart_integerVector (k : Fin 3 → ℤ) :
    SFLean.Full.Normal.integerPart (integerVector k) = k := by
  funext c
  simp [SFLean.Full.Normal.integerPart, integerVector]

theorem IntegerWindingStatement_holds : SFLean.Full.Normal.IntegerWindingStatement := by
  intro N L a β
  have h := PATH013.WindingIntegerStatement_holds PATH013.WindingSectorStatement_holds
    lift_exists lift_displacement_unique OAIBridge.euclidean_endpoint N L a β
  filter_upwards [h] with s hs
  obtain ⟨k, hk⟩ := hs
  change winding N L s =
    integerVector (SFLean.Full.Normal.integerPart (winding N L s))
  rw [hk, integerPart_integerVector]

end SFLean.Full.W.NIX002
