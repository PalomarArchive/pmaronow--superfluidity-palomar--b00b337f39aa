module

public import SFLean.W.RESID219.OneParticle
public import SFLean.W.RESID219.Enumeration
public import SFLean.W.RESID219.Diagonal

@[expose] public section

noncomputable section
open Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID219
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID219 SFLean.Full.Contrib.DEDUP02

theorem one_particle_heat_eq (U : Set Point) (a : ℕ → ℝ)
    (ha : ∀ k, minmaxOn (formDomain (.container U) (-1) 1 univ false) kinetic k =
      (a k : EReal)) (T : ℝ) (_hT : 0 < T) :
    freeContainerHeat U 1 T = ∑' k, ENNReal.ofReal (Real.exp (-a k / T)) := by
  unfold freeContainerHeat
  apply tsum_congr
  intro k
  simp only [ha k, heatWeight, EReal.coe_ne_top, EReal.coe_ne_bot,
    ite_false, EReal.toReal_coe]

theorem ContainerTensorHeatStatement_of_coordinates
    (h : ProductCoordinateExpansionStatement) : ContainerTensorHeatStatement := by
  intro U hU j hj T hT
  by_cases hjone : j = 1
  · subst j
    simp
  obtain ⟨a, ha, hatop, hlevel⟩ := OneParticleDiscreteSpectrumStatement_holds U hU
  obtain ⟨e, he⟩ := product_energy_enumeration a ha hatop j hj
  obtain ⟨c, hc⟩ := h U hU a hlevel j (by omega)
  calc
    freeContainerHeat U j T ≤
        ∑' k, ENNReal.ofReal (Real.exp (-productEnergy a (e k) / T)) := by
      apply ENNReal.tsum_le_tsum
      intro k
      rw [SFLean.Full.W.DEDUP02.heatWeight_eq_operators]
      have hbound := minmax_lower_of_product_coordinates a c e he hc k
      have hb := SFLean.Full.W.OPW037.heatWeight_le_of_coe_le
        (inv_nonneg.mpr hT.le) hbound
      simpa only [div_eq_mul_inv, neg_mul, mul_neg, mul_comm] using hb
    _ = ∑' m : ProductIndex j,
        ENNReal.ofReal (Real.exp (-productEnergy a m / T)) :=
      e.tsum_eq (fun m => ENNReal.ofReal (Real.exp (-productEnergy a m / T)))
    _ ≤ (∑' k, ENNReal.ofReal (Real.exp (-a k / T))) ^ j :=
      product_heat_le_power a j T hT
    _ = (freeContainerHeat U 1 T)^j := by rw [one_particle_heat_eq U a hlevel T hT]

theorem containerTensorHeat_one (U : Set Point) (T : ℝ) :
    freeContainerHeat U 1 T ≤ (freeContainerHeat U 1 T)^1 := by
  simp

end SFLean.Full.W.RESID219
