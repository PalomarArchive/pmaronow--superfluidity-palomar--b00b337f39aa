module

public import SFLean.W.ARM04.Minmax
public import SFLean.W.ARM04.Gaussian

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.ARM04
open SFLean.Full.Thermal.Energy

/-- The canonical bound holds for every radius and every positive torus length. -/
theorem torus_heat_comparison (p : Parameters) (L : OAI.HardSphere.Length)
    (hg : p.geometry = .torus L) (hT : 0 < p.T) : HeatComparisonStatement p 4 := by
  intro j W M hW hM _
  by_cases hj : j = 0
  · subst j
    simp [partition]
  have hL : 0 < L.val := L.property
  have hbase : 4*(1 + L.val^3 * Real.rpow p.T (3/2 : ℝ)) =
      4*size p.geometry*(zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ)) := by
    rw [hg]
    simp only [size, zeroMode]
    field_simp
  calc
    partition p j W ≤ ENNReal.ofReal (Real.exp ((j : ℝ)*M/p.T)) *
        SFLean.Full.Operators.freeTorusHeat j L p.T⁻¹ :=
      partition_le_free p L hg hT j (Nat.pos_of_ne_zero hj) W M hW hM
    _ ≤ ENNReal.ofReal (Real.exp ((j : ℝ)*M/p.T)) *
        ENNReal.ofReal (4*(1 + L.val^3 * Real.rpow p.T (3/2 : ℝ)))^j :=
      mul_le_mul_right (free_periodic_heat_le j L hT) _
    _ = ENNReal.ofReal (Real.exp ((j : ℝ)*M/p.T) *
        (4*size p.geometry*(zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ)))^j) := by
      rw [hbase, ← ENNReal.ofReal_pow (by rw [hg]; dsimp [size, zeroMode]; positivity),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]

theorem TorusHeatComparisonStatement_holds :
    SFLean.Full.Contrib.ARM.TorusHeatComparisonStatement := by
  refine ⟨4, by norm_num, ?_⟩
  intro q hp
  exact torus_heat_comparison (SFLean.Full.Contrib.ARM.energyParameters q)
    (SFLean.Full.Contrib.SUPT.length q) rfl hp.2.2.2.1

end SFLean.Full.W.ARM04
