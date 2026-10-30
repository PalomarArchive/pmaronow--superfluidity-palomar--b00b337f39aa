module

public import SFLean.W.AFC04.Scaling

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.W.AFC04
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib.AFC SFLean.Full.W.AFC

theorem interval_cubic_div (hl : IntervalDiameterLawStatement)
    (hi : CubicIntegrabilityStatement) (u r : ℝ) (hu : 0 < u)
    (hr : r ≠ 0) (y : R3) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (hur : u*(b-a) ≤ r^2) :
    Integrable (fun z => (1 + diameterOn a b z / r)^3) (motion u y) ∧
      (∫ z, (1 + diameterOn a b z / r)^3 ∂motion u y) ≤ cubicMean := by
  have huab : 0 ≤ u*(b-a) := (mul_pos hu (sub_pos.mpr hab)).le
  obtain ⟨hiu, hmean⟩ := motion_cubic_div hi (u*(b-a)) r huab hur hr
  have hmap := hl u hu y a b ha hab hb
  have hiR : Integrable (fun d : ℝ => (1+d/r)^3)
      ((motion (u*(b-a)) 0).map pathDiameter) :=
    (integrable_map_measure (by fun_prop)
      pathDiameter_continuous.measurable.aemeasurable).mpr hiu
  have hiL : Integrable (fun d : ℝ => (1+d/r)^3)
      ((motion u y).map (diameterOn a b)) := hmap.symm ▸ hiR
  refine ⟨hiL.comp_measurable (diameterOn_continuous a b).measurable, ?_⟩
  calc
    _ = ∫ d : ℝ, (1+d/r)^3 ∂((motion u y).map (diameterOn a b)) :=
      (integral_map (diameterOn_continuous a b).measurable.aemeasurable
        hiL.aestronglyMeasurable).symm
    _ = ∫ d : ℝ, (1+d/r)^3 ∂((motion (u*(b-a)) 0).map pathDiameter) := by
      rw [hmap]
    _ = ∫ z, (1+pathDiameter z/r)^3 ∂motion (u*(b-a)) 0 :=
      integral_map pathDiameter_continuous.measurable.aemeasurable hiR.aestronglyMeasurable
    _ ≤ cubicMean := hmean

theorem MeshMeanFromIntervalsStatement_holds :
    SFLean.Full.Contrib.AFC.MeshMeanFromIntervalsStatement := by
  intro hl s _hs hbudget hi q hq y j
  have hquot : 0 < q.t / radius q^2 := Nat.ceil_pos.mp hq.2.1
  have hr : radius q ≠ 0 := by
    intro hz
    simp [hz] at hquot
  have hr2 : 0 < radius q^2 := sq_pos_of_ne_zero hr
  have ht : 0 < q.t := (div_pos_iff_of_pos_right hr2).mp hquot
  have hm : (0 : ℝ) < halfMesh q := by exact_mod_cast hq.2.1
  have hn : (0 : ℝ) < meshCount q := by
    simp only [meshCount, Nat.cast_mul, Nat.cast_ofNat]
    positivity
  have hj : (j : ℝ)+1 ≤ (meshCount q : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr j.isLt)
  have ha : 0 ≤ (j : ℝ)/(meshCount q : ℝ) := by positivity
  have hab : (j : ℝ)/(meshCount q : ℝ) <
      ((j : ℝ)+1)/(meshCount q : ℝ) := by
    exact (div_lt_div_iff_of_pos_right hn).mpr (by linarith)
  have hb : ((j : ℝ)+1)/(meshCount q : ℝ) ≤ 1 :=
    (div_le_one hn).mpr hj
  have htime : delta q * (((j : ℝ)+1)/(meshCount q : ℝ) -
      (j : ℝ)/(meshCount q : ℝ)) = q.t/(halfMesh q : ℝ) := by
    simp only [delta, meshCount, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    ring
  have hur : delta q * (((j : ℝ)+1)/(meshCount q : ℝ) -
      (j : ℝ)/(meshCount q : ℝ)) ≤ radius q^2 := by
    rw [htime]
    exact hq.2.2.2.1
  obtain ⟨hij, hijmean⟩ := interval_cubic_div hl hi (delta q) (radius q)
    (by dsimp [delta]; positivity) hr y _ _ ha hab hb hur
  refine ⟨hij, hijmean.trans ?_⟩
  have hmean : 0 ≤ cubicMean := integral_nonneg fun z => by
    have hd : 0 ≤ pathDiameter z := norm_nonneg _
    positivity
  dsimp [regularityBudget] at hbudget
  linarith

end SFLean.Full.W.AFC04
