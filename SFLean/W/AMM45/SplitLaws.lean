module

public import SFLean.W.AMM45.PathMaps

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.AMM45

open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

theorem scalar_probability : IsProbabilityMeasure wiener :=
  inferInstanceAs (IsProbabilityMeasure OAI.HardSphere.Wiener.wiener)

theorem coordinate_probability : IsProbabilityMeasure coordinateLaw := by
  let := scalar_probability
  unfold coordinateLaw
  infer_instance

theorem scalar_split_law (a : Time) :
    wiener.map (fun x => (OAI.HardSphere.Wiener.prefixMap a x,
      OAI.HardSphere.Wiener.suffixMap a x)) =
    (wiener.map (OAI.HardSphere.Wiener.prefixMap a)).prod
      (wiener.map (OAI.HardSphere.Wiener.suffixMap a)) := by
  change OAI.HardSphere.Wiener.wiener.map _ =
    (OAI.HardSphere.Wiener.wiener.map _).prod (OAI.HardSphere.Wiener.wiener.map _)
  rw [OAI.HardSphere.Wiener.wiener,
    Measure.map_map (by fun_prop) OAI.HardSphere.Wiener.measurable_path,
    Measure.map_map (by fun_prop) OAI.HardSphere.Wiener.measurable_path,
    Measure.map_map (by fun_prop) OAI.HardSphere.Wiener.measurable_path]
  exact (OAI.HardSphere.Wiener.independent_split a).map_prod_eq_prod_map_map
    ((OAI.HardSphere.Wiener.prefixMap a).continuous.measurable.comp
      OAI.HardSphere.Wiener.measurable_path).aemeasurable
    ((OAI.HardSphere.Wiener.suffixMap a).continuous.measurable.comp
      OAI.HardSphere.Wiener.measurable_path).aemeasurable

theorem coordinate_split_law (a : Time) :
    coordinateLaw.map (fun x => (coordPrefix a x, coordSuffix a x)) =
      (coordinateLaw.map (coordPrefix a)).prod (coordinateLaw.map (coordSuffix a)) := by
  let := scalar_probability
  have hm : Measurable (fun x : ScalarPaths => fun c =>
      (OAI.HardSphere.Wiener.prefixMap a (x c),
        OAI.HardSphere.Wiener.suffixMap a (x c))) := by fun_prop
  have h : MeasurePreserving (fun x : ScalarPaths => fun c =>
      (OAI.HardSphere.Wiener.prefixMap a (x c),
        OAI.HardSphere.Wiener.suffixMap a (x c))) coordinateLaw
      (Measure.pi fun _ : Fin 3 =>
        (wiener.map (OAI.HardSphere.Wiener.prefixMap a)).prod
          (wiener.map (OAI.HardSphere.Wiener.suffixMap a))) := by
    refine ⟨hm, ?_⟩
    unfold coordinateLaw
    rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable
      (fun x : C(Time, ℝ) => (OAI.HardSphere.Wiener.prefixMap a x,
        OAI.HardSphere.Wiener.suffixMap a x))).aemeasurable)]
    simp_rw [scalar_split_law]
  have hh := (measurePreserving_arrowProdEquivProdArrow C(Time, ℝ) C(Time, ℝ) (Fin 3)
    (fun _ => wiener.map (OAI.HardSphere.Wiener.prefixMap a))
    (fun _ => wiener.map (OAI.HardSphere.Wiener.suffixMap a))).comp h
  have hp : coordinateLaw.map (coordPrefix a) =
      Measure.pi (fun _ : Fin 3 => wiener.map (OAI.HardSphere.Wiener.prefixMap a)) := by
    unfold coordinateLaw coordPrefix
    exact Measure.pi_map_pi (fun _ =>
      (OAI.HardSphere.Wiener.prefixMap a).continuous.measurable.aemeasurable)
  have hs : coordinateLaw.map (coordSuffix a) =
      Measure.pi (fun _ : Fin 3 => wiener.map (OAI.HardSphere.Wiener.suffixMap a)) := by
    unfold coordinateLaw coordSuffix
    exact Measure.pi_map_pi (fun _ =>
      (OAI.HardSphere.Wiener.suffixMap a).continuous.measurable.aemeasurable)
  rw [hp, hs]
  exact hh.map_eq

def coordScale (r : ℝ) (x : ScalarPaths) : ScalarPaths := fun c => r • x c

@[fun_prop] theorem coordScale_continuous (r : ℝ) : Continuous (coordScale r) := by
  unfold coordScale
  fun_prop

theorem scalar_suffix_law (a : Time) :
    wiener.map (OAI.HardSphere.Wiener.suffixMap a) =
      wiener.map (fun x => Real.sqrt (1 - a.val) • x) := by
  change OAI.HardSphere.Wiener.wiener.map _ = OAI.HardSphere.Wiener.wiener.map _
  rw [OAI.HardSphere.Wiener.wiener,
    Measure.map_map (by fun_prop) OAI.HardSphere.Wiener.measurable_path,
    Measure.map_map (by fun_prop) OAI.HardSphere.Wiener.measurable_path]
  exact OAI.HardSphere.Wiener.suffix_law a

theorem coordinate_suffix_law (a : Time) :
    coordinateLaw.map (coordSuffix a) =
      coordinateLaw.map (coordScale (Real.sqrt (1 - a.val))) := by
  let := scalar_probability
  unfold coordinateLaw coordSuffix coordScale
  rw [Measure.pi_map_pi (fun _ =>
    (OAI.HardSphere.Wiener.suffixMap a).continuous.measurable.aemeasurable),
    Measure.pi_map_pi (fun _ => (by fun_prop : Measurable
      (fun x : C(Time, ℝ) => Real.sqrt (1 - a.val) • x)).aemeasurable)]
  simp_rw [scalar_suffix_law]

theorem assemble_scaled (u : ℝ) (hu : 0 ≤ u) (y : R3) (a : Time) (x : ScalarPaths) :
    assemble u y (coordScale (Real.sqrt (1 - a.val)) x) =
      assemble (u * (1 - a.val)) y x := by
  have hs : Real.sqrt (2 * u) * Real.sqrt (1 - a.val) =
      Real.sqrt (2 * (u * (1 - a.val))) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  ext t c
  change y c + Real.sqrt (2 * u) * (Real.sqrt (1 - a.val) * x c t) =
    y c + Real.sqrt (2 * (u * (1 - a.val))) * x c t
  rw [← mul_assoc, hs]

theorem suffix_integral (u : ℝ) (hu : 0 ≤ u) (y : R3) (a : Time)
    (g : SinglePath → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, g (assemble u y x) ∂coordinateLaw.map (coordSuffix a)) =
      ∫⁻ w, g w ∂motion (u * (1 - a.val)) y := by
  rw [coordinate_suffix_law,
    lintegral_map (f := fun x => g (assemble u y x))
      (hg.comp (assemble_continuous u y).measurable)
      (coordScale_continuous _).measurable,
    motion_coordinate, lintegral_map hg (assemble_continuous _ y).measurable]
  exact lintegral_congr fun x => congrArg g (assemble_scaled u hu y a x)

end SFLean.Full.W.AMM45
