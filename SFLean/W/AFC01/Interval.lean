module

public import SFLean.W.AFC.LawMaps
public import OAI.Analysis.HardSphere.Bridges.PrefixMap

@[expose] public section

/-! Subinterval increments of the native Euclidean motion and their diameter law. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.W.AFC01
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AFC
open SFLean.Full.W.AFC

/-- Scalar centered restriction, using the native clamped time convention. -/
def scalarIncrement (a b : ℝ) : C(Time, ℝ) →L[ℝ] C(Time, ℝ) :=
  ContinuousMap.compCLM ℝ ℝ ⟨intervalTime a b, by
    unfold intervalTime clampTime
    fun_prop⟩ -
    (ContinuousLinearMap.const ℝ Time).comp (ContinuousMap.evalCLM ℝ (clampTime a))

@[simp] theorem scalarIncrement_apply (a b : ℝ) (f : C(Time, ℝ)) (s : Time) :
    scalarIncrement a b f s = f (intervalTime a b s) - f (clampTime a) := rfl

theorem wiener_prefix (v : Time) :
    wiener.map (OAI.HardSphere.Wiener.prefixMap v) =
      wiener.map (fun f => Real.sqrt v.val • f) := by
  unfold wiener
  rw [Measure.map_map (OAI.HardSphere.Wiener.prefixMap v).continuous.measurable
      measurable_wienerPath,
    Measure.map_map (show Measurable (fun f : C(Time, ℝ) => Real.sqrt v.val • f)
      from by fun_prop) measurable_wienerPath]
  exact OAI.HardSphere.Wiener.prefix_law v

theorem wiener_suffix (v : Time) :
    wiener.map (OAI.HardSphere.Wiener.suffixMap v) =
      wiener.map (fun f => Real.sqrt (1-v.val) • f) := by
  unfold wiener
  rw [Measure.map_map (OAI.HardSphere.Wiener.suffixMap v).continuous.measurable
      measurable_wienerPath,
    Measure.map_map (show Measurable (fun f : C(Time, ℝ) => Real.sqrt (1-v.val) • f)
      from by fun_prop) measurable_wienerPath]
  exact OAI.HardSphere.Wiener.suffix_law v

/-- Restrict first to the prefix ending at b, then retain its suffix starting at a/b. -/
theorem scalarIncrement_split (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    scalarIncrement a b =
      (OAI.HardSphere.Wiener.suffixMap
        ⟨a/b, div_nonneg ha (by linarith), (div_le_one (by linarith)).mpr hab.le⟩).comp
      (OAI.HardSphere.Wiener.prefixMap ⟨b, by linarith, hb⟩) := by
  have hb0 : b ≠ 0 := ne_of_gt (by linarith)
  ext f s
  simp only [ContinuousLinearMap.comp_apply, scalarIncrement_apply,
    OAI.HardSphere.Wiener.suffixMap_apply, OAI.HardSphere.Wiener.prefixMap_apply]
  congr 1
  · congr 1
    have ht : ((OAI.HardSphere.Wiener.prefixTime ⟨b, by linarith, hb⟩
        (OAI.HardSphere.Wiener.suffixTime
          ⟨a/b, div_nonneg ha (by linarith), (div_le_one (by linarith)).mpr hab.le⟩ s)) : ℝ) =
        (1-s.val)*a+s.val*b := by
      dsimp [OAI.HardSphere.Wiener.prefixTime, OAI.HardSphere.Wiener.suffixTime]
      field_simp
      ring
    unfold intervalTime
    rw [← ht]
    exact clampTime_coe _
  · congr 1
    have ht : ((OAI.HardSphere.Wiener.prefixTime ⟨b, by linarith, hb⟩
        ⟨a/b, div_nonneg ha (by linarith), (div_le_one (by linarith)).mpr hab.le⟩) : ℝ) = a := by
      dsimp [OAI.HardSphere.Wiener.prefixTime]
      exact mul_div_cancel₀ a hb0
    exact (congrArg clampTime ht).symm.trans (clampTime_coe _)

theorem wiener_suffix_prefix (p q : Time) :
    wiener.map ((OAI.HardSphere.Wiener.suffixMap q).comp
      (OAI.HardSphere.Wiener.prefixMap p)) =
      wiener.map (fun f => Real.sqrt (p.val*(1-q.val)) • f) := by
  have hscale (r : ℝ) : Measurable (fun f : C(Time, ℝ) => r • f) := by fun_prop
  calc
    _ = (wiener.map (OAI.HardSphere.Wiener.prefixMap p)).map
        (OAI.HardSphere.Wiener.suffixMap q) := by
      rw [Measure.map_map (OAI.HardSphere.Wiener.suffixMap q).continuous.measurable
        (OAI.HardSphere.Wiener.prefixMap p).continuous.measurable]
      rfl
    _ = (wiener.map (fun f => Real.sqrt p.val • f)).map
        (OAI.HardSphere.Wiener.suffixMap q) := by rw [wiener_prefix]
    _ = (wiener.map (OAI.HardSphere.Wiener.suffixMap q)).map
        (fun f => Real.sqrt p.val • f) := by
      rw [Measure.map_map (OAI.HardSphere.Wiener.suffixMap q).continuous.measurable
        (hscale _), Measure.map_map (hscale _)
        (OAI.HardSphere.Wiener.suffixMap q).continuous.measurable]
      congr 1
      funext f
      exact (OAI.HardSphere.Wiener.suffixMap q).map_smul _ f
    _ = (wiener.map (fun f => Real.sqrt (1-q.val) • f)).map
        (fun f => Real.sqrt p.val • f) := by rw [wiener_suffix]
    _ = _ := by
      rw [Measure.map_map (hscale _) (hscale _)]
      congr 1
      funext f
      simp only [Function.comp_apply, smul_smul, Real.sqrt_mul p.property.1]

theorem scalarIncrement_law (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    wiener.map (scalarIncrement a b) =
      wiener.map (fun f => Real.sqrt (b-a) • f) := by
  rw [scalarIncrement_split a b ha hab hb, wiener_suffix_prefix]
  have hb0 : b ≠ 0 := ne_of_gt (by linarith)
  have hmul : b*(1-a/b) = b-a := by
    field_simp
  rw [hmul]

/-- Transport the scalar restriction law through the three-coordinate product. -/
theorem coordinateIncrement_law (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    coordinateLaw.map (fun f j => scalarIncrement a b (f j)) =
      coordinateLaw.map (fun f j => Real.sqrt (b-a) • f j) := by
  let : IsProbabilityMeasure wiener := by
    change IsProbabilityMeasure OAI.HardSphere.Wiener.wiener
    infer_instance
  unfold coordinateLaw
  rw [Measure.pi_map_pi (fun _ => (scalarIncrement a b).continuous.measurable.aemeasurable),
    Measure.pi_map_pi (fun _ =>
      (show Measurable (fun f : C(Time, ℝ) => Real.sqrt (b-a) • f)
        from by fun_prop).aemeasurable)]
  simp_rw [scalarIncrement_law a b ha hab hb]

/-- The actual native centered increments have the actual shorter motion law. -/
theorem motion_increment_law (u : ℝ) (hu : 0 < u) (y : R3)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (motion u y).map (increment a b) = motion (u*(b-a)) 0 := by
  have hi : Measurable (fun f : Fin 3 → C(Time, ℝ) => fun j =>
      scalarIncrement a b (f j)) := by
    exact Measurable.of_eval fun j =>
      (scalarIncrement a b).continuous.measurable.comp (measurable_pi_apply j)
  have hs : Measurable (fun f : Fin 3 → C(Time, ℝ) => fun j =>
      Real.sqrt (b-a) • f j) := by fun_prop
  rw [motion_coordinate, motion_coordinate,
    Measure.map_map (increment_continuous a b).measurable (assemble_continuous u y).measurable]
  calc
    _ = (coordinateLaw.map (fun f j => scalarIncrement a b (f j))).map
        (assemble u 0) := by
      rw [Measure.map_map (assemble_continuous u 0).measurable hi]
      congr 1
      funext f
      ext s j
      simp only [Function.comp_apply, increment, assemble, ContinuousMap.coe_mk,
        WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add,
        scalarIncrement_apply]
      ring
    _ = (coordinateLaw.map (fun f j => Real.sqrt (b-a) • f j)).map
        (assemble u 0) := by rw [coordinateIncrement_law a b ha hab hb]
    _ = _ := by
      rw [Measure.map_map (assemble_continuous u 0).measurable hs]
      congr 1
      funext f
      ext s j
      simp only [Function.comp_apply, assemble, ContinuousMap.coe_mk,
        WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, zero_add, ContinuousMap.smul_apply]
      rw [← mul_assoc, ← Real.sqrt_mul (by positivity : 0 ≤ 2*u)]
      congr 2
      ring

/-- Centering preserves the compact-time diameter, for every input path. -/
theorem diameter_increment (a b : ℝ) (w : SinglePath) :
    pathDiameter (increment a b w) = diameterOn a b w := by
  unfold pathDiameter diameterOn
  congr 1
  ext p
  simp only [ContinuousMap.coe_mk, increment, intervalTime_full]
  congr 1
  abel

theorem IntervalDiameterLawStatement_holds : SFLean.Full.Contrib.AFC.IntervalDiameterLawStatement := by
  intro u hu y a b ha hab hb
  rw [← motion_increment_law u hu y a b ha hab hb,
    Measure.map_map pathDiameter_continuous.measurable (increment_continuous a b).measurable]
  congr 1
  funext w
  exact (diameter_increment a b w).symm

end SFLean.Full.W.AFC01
