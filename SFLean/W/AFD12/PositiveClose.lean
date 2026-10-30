module

public import SFLean.Full.Contrib.AFD12.PositiveTrace
public import SFLean.W.AFD12.KineticEntropy
public import SFLean.W.AFD12.Vacuum

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD12
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.AFD12

theorem idealGrandTerm_nonneg (g : Geometry) (O : Set Point)
    (a T : ℝ) (m : ℕ) : 0 ≤ idealGrandTerm g O a T m := by
  unfold idealGrandTerm
  positivity

/-- The vacuum comparison is supplied by the proved dimension-one bound. -/
theorem BoseFamilyTraceStatement_of_positive
    (h : PositiveBoseFamilyTraceStatement) : BoseFamilyTraceStatement := by
  intro g hg r j O hO hvol T hT hfinite hsum s v hv ho
  cases j with
  | zero =>
      simpa only [Nat.cast_zero, zero_add] using
        vacuum_family_heat_bound s v (fun k hk => (hv k hk).2) ho ((1/3 : ℝ)/T)
          (∑' m, idealGrandTerm g O (1/3) T m)
          (tsum_nonneg (idealGrandTerm_nonneg g O (1/3) T))
  | succ j =>
      exact h g hg r (j+1) (Nat.succ_pos j) O hO hvol T hT hfinite hsum s v hv ho

/-- The same exact leaf with a trace premise only in positive particle sectors. -/
theorem KineticEntropyStatement_of_positive_residuals
    (hheat : LocalHeatStatement) (hfamily : PositiveBoseFamilyTraceStatement) :
    SFLean.Full.Contrib.AFD.KineticEntropyStatement :=
  KineticEntropyStatement_of_residuals hheat (BoseFamilyTraceStatement_of_positive hfamily)

end SFLean.Full.W.AFD12
