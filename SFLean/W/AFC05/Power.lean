module

public import SFLean.W.AFC05.Scaling

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.W.AFC05
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AFC

def diameterPower (r : ℝ) (p : ℕ) (x : ℝ) : ℝ := |(1+x/r)^3|^p

@[fun_prop] theorem diameterPower_continuous (r : ℝ) (p : ℕ) :
    Continuous (diameterPower r p) := by unfold diameterPower; fun_prop

theorem dilated_power_le (p : ℕ) {u r : ℝ} (hr : r ≠ 0) (hu : u ≤ r^2)
    (w : SinglePath) :
    diameterPower r p (pathDiameter ((Real.sqrt (2*u)/2) • w)) ≤
      (1+pathDiameter w)^(3*p) := by
  let c := Real.sqrt (2*u)/2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hrp : 0 < |r| := abs_pos.mpr hr
  have hcr : c ≤ |r| := by
    have hs : Real.sqrt (2*u) ≤ 2*|r| := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      nlinarith [sq_nonneg r, sq_abs r]
    dsimp [c]
    linarith
  have hd : 0 ≤ pathDiameter w := norm_nonneg _
  have hbase : |1+c*pathDiameter w/r| ≤ 1+pathDiameter w := by
    calc
      _ ≤ |(1 : ℝ)| + |c*pathDiameter w/r| := abs_add_le _ _
      _ = 1+(c/|r|)*pathDiameter w := by
        rw [abs_div, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
        norm_num
        ring
      _ ≤ 1+pathDiameter w := by
        have hratio : c/|r| ≤ 1 := (div_le_one hrp).mpr hcr
        nlinarith
  have heq : pathDiameter (c • w) = c*pathDiameter w := by
    simpa only [pathDiameter, abs_of_nonneg hc] using diameterOn_smul 0 1 c w
  change |(1+pathDiameter (c • w)/r)^3|^p ≤ _
  rw [heq, abs_pow, ← pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) hbase (3*p)

theorem short_motion_power (hpow : MotionPowerStatement) (p : ℕ)
    {u r : ℝ} (hr : r ≠ 0) (hu : u ≤ r^2) :
    Integrable (fun w => diameterPower r p (pathDiameter w)) (motion u 0) ∧
    (∫ w, diameterPower r p (pathDiameter w) ∂motion u 0) ≤
      ∫ w, (1+pathDiameter w)^(3*p) ∂motion 2 0 := by
  let D : SinglePath → SinglePath := fun w => (Real.sqrt (2*u)/2) • w
  have hD : Measurable D := by dsimp [D]; fun_prop
  have hmeas : StronglyMeasurable (fun w => diameterPower r p (pathDiameter w)) :=
    (by fun_prop : Continuous (fun w => diameterPower r p (pathDiameter w))).stronglyMeasurable
  have hdom (w : SinglePath) : diameterPower r p (pathDiameter (D w)) ≤
      (1+pathDiameter w)^(3*p) := dilated_power_le p hr hu w
  have hi : Integrable (fun w => diameterPower r p (pathDiameter (D w)))
      (motion 2 0) := by
    apply (hpow (3*p)).mono' (by dsimp [D]; fun_prop)
    filter_upwards [] with w
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold diameterPower; positivity)]
    exact hdom w
  rw [motion_dilate u]
  refine ⟨(integrable_map_measure hmeas.aestronglyMeasurable hD.aemeasurable).mpr hi, ?_⟩
  rw [integral_map hD.aemeasurable hmeas.aestronglyMeasurable]
  exact integral_mono hi (hpow (3*p)) hdom

theorem MeshPowerFromIntervalsStatement_holds : MeshPowerFromIntervalsStatement := by
  intro hlaw hpow p hp
  let C := (∫ w, (1+pathDiameter w)^(3*p) ∂motion 2 0) + 1
  have hC : 0 < C := by
    have hnonneg : 0 ≤ ∫ w, (1+pathDiameter w)^(3*p) ∂motion 2 0 :=
      integral_nonneg fun w => pow_nonneg (by have hd : 0 ≤ pathDiameter w := norm_nonneg _; linarith) _
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro s q hq y j
  obtain ⟨hr, ht, hn, ha, hab, hb, htime⟩ := mesh_numeric hq j
  let a := (j : ℝ)/(meshCount q)
  let b := ((j : ℝ)+1)/(meshCount q)
  have heq := hlaw (delta q) (by dsimp [delta]; positivity) y a b ha hab hb
  have hshort := short_motion_power hpow p hr hq.2.2.2.1
  rw [← htime] at hshort
  have hm : Measurable (diameterOn a b) :=
    (SFLean.Full.W.AFC.diameterOn_continuous a b).measurable
  have hdiam : Measurable pathDiameter := SFLean.Full.W.AFC.pathDiameter_continuous.measurable
  have hf : StronglyMeasurable (diameterPower (radius q) p) :=
    (diameterPower_continuous _ _).stronglyMeasurable
  have hi : Integrable (diameterPower (radius q) p)
      ((motion (delta q) y).map (diameterOn a b)) := by
    rw [heq]
    exact (integrable_map_measure hf.aestronglyMeasurable hdiam.aemeasurable).mpr hshort.1
  have hi' := (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mp hi
  change Integrable (fun z => diameterPower (radius q) p (diameterOn a b z))
    (motion (delta q) y) ∧
    (∫ z, diameterPower (radius q) p (diameterOn a b z) ∂motion (delta q) y) ≤ C
  refine ⟨hi', ?_⟩
  calc
    _ = ∫ x, diameterPower (radius q) p x
        ∂((motion (delta q) y).map (diameterOn a b)) :=
      (integral_map hm.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ w, diameterPower (radius q) p (pathDiameter w)
        ∂motion (delta q*(b-a)) 0 := by
      rw [heq, integral_map hdiam.aemeasurable hf.aestronglyMeasurable]
    _ ≤ ∫ w, (1+pathDiameter w)^(3*p) ∂motion 2 0 := hshort.2
    _ ≤ C := by dsimp [C]; linarith

end SFLean.Full.W.AFC05
