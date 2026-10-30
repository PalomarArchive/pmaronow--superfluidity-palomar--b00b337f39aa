module

public import SFLean.Full.Operators.Heat
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

noncomputable section

open scoped ENNReal

namespace SFLean.Full.W.OPW036

open SFLean.Full.Operators

/-- A finite lower energy bound gives an upper bound for its heat weight. -/
theorem heatWeight_le_of_coe_le {t r : ℝ} {e : EReal}
    (ht : 0 ≤ t) (h : (r : EReal) ≤ e) :
    heatWeight t e ≤ ENNReal.ofReal (Real.exp (-t * r)) := by
  classical
  by_cases he : e = ⊤
  · simp [heatWeight, he]
  have hb : e ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot r) h
  have hr : r ≤ e.toReal := by
    simpa only [EReal.toReal_coe] using
      EReal.toReal_le_toReal h (EReal.coe_ne_bot r) he
  simp only [heatWeight, ite_eq_right he, ite_eq_right hb]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hr (neg_nonpos.mpr ht)))

/-- Sum the level comparison and reindex by the free energy enumeration. -/
theorem TorusHeatMajorantStatement_holds :
    SFLean.Full.Operators.TorusHeatMajorantStatement := by
  intro hEnumeration hComparison N hN L a t ht
  obtain ⟨e, he⟩ := hEnumeration N hN L
  calc
    heatSum scalar (torusFormDomain N L a) kinetic t ≤
        ∑' k : ℕ, ENNReal.ofReal (Real.exp (-t * freeTorusEnergy N L (e k))) := by
      apply ENNReal.tsum_le_tsum
      intro k
      exact heatWeight_le_of_coe_le ht.le (hComparison N hN L a e he k)
    _ = freeTorusHeat N L t := e.tsum_eq
      (fun k : Direction N → ℤ => ENNReal.ofReal (Real.exp (-t * freeTorusEnergy N L k)))

end SFLean.Full.W.OPW036
