module

public import SFLean.W.CFD08.FieldRows
public import SFLean.W.CFD23.Kernel
public import SFLean.W.HFKA07.Kernel
public import SFLean.W.CFD09.Euclidean

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.RESID301
open Contrib Contrib.CFD Thermal.Energy

theorem timePotential_subtype (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Measurable W) (hb : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (x : Thermal.Slab.Path J) :
    Thermal.Slab.timePotential W x =
      ∫ s, ∑ i, W (x s i) ∂Fix2.OP.timeLaw := by
  rw [AFD09.timePotential_eq W hW hb]
  congr 1
  unfold Magnetic.timeLaw Fix2.OP.timeLaw
  congr 1
  funext t
  apply Subtype.ext
  simp [Magnetic.clampTime, Fix2.OP.clampTime, min_max_distrib_left]

def realBridgeWeight (q : SUPC.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (t : Defs.Paths.Duration) (x : Thermal.Slab.Path J) : ℝ :=
  if x ∈ Thermal.Slab.survival (physical (energy q)).geometry J (radius (energy q)) then
    Real.exp (t.val * Thermal.Slab.timePotential W x) else 0

theorem realBridgeWeight_measurable (q : SUPC.Job)
    (hp : parametersValid (energy q)) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W)
    (t : Defs.Paths.Duration) : Measurable (realBridgeWeight q J W t) :=
  Measurable.ite (F2SAN006.survival_open _ J _ (CFD08.physical_region_open q hp)).measurableSet
    (measurable_const.mul (AFD08.measurable_timePotential W hW.1 hW.2.1)).exp
    measurable_const

theorem realBridgeWeight_nonneg (q : SUPC.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (t : Defs.Paths.Duration) (x : Thermal.Slab.Path J) :
    0 ≤ realBridgeWeight q J W t x := by
  unfold realBridgeWeight
  split_ifs <;> positivity

theorem realBridgeWeight_bound (q : SUPC.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W)
    (t : Defs.Paths.Duration) (x : Thermal.Slab.Path J) :
    ‖realBridgeWeight q J W t x‖ ≤ Real.exp (t.val * J) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (realBridgeWeight_nonneg q J W t x)]
  unfold realBridgeWeight
  split_ifs
  · exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (ARM.timePotential_bounds W hW.2.1 x).2 t.property.le)
  · positivity

theorem coordinate_bridge_weight (q : SUPC.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W)
    (t : Defs.Paths.Duration) (X Y : Config J) (ω : Direction J → Defs.Paths.Noise) :
    BHYP.pathWeight (CFD23.coordinateDomain q (radius (energy q)) J)
      (CFD23.coordinateField J (fieldOnCell W)) t
      (BHYP.bridgePoint (Direction J) (fun _ => 1) t
        (DEDUP01.configAmbient J X) (DEDUP01.configAmbient J Y) ω) =
    realBridgeWeight q J W t
      (Defs.Paths.euclideanPaths J t (configEquiv J X) (configEquiv J Y) ω) := by
  let F := Defs.Paths.euclideanPaths J t (configEquiv J X) (configEquiv J Y) ω
  let Z := BHYP.bridgePoint (Direction J) (fun _ => 1) t
    (DEDUP01.configAmbient J X) (DEDUP01.configAmbient J Y) ω
  have hpath (s : Defs.Paths.Time) :
      configEquiv J ((DEDUP01.configAmbient J).symm (Z s)) = F s :=
    HFKA07.bridgePoint_configuration t _ _ ω s
  have hs : (∀ s, Z s ∈ CFD23.coordinateDomain q (radius (energy q)) J) ↔
      F ∈ Thermal.Slab.survival (physical (energy q)).geometry J (radius (energy q)) := by
    apply forall_congr'
    intro s
    exact ((CFD08.allowed_configEquiv q J ((DEDUP01.configAmbient J).symm (Z s))).symm.trans
      (by rw [hpath s, CFD08.physical_radius]))
  have hi : (∫ s, CFD23.coordinateField J (fieldOnCell W) (Z s) ∂Fix2.OP.timeLaw) =
      -Thermal.Slab.timePotential W F := by
    rw [timePotential_subtype J W hW.1 hW.2.1 F, ← integral_neg]
    apply integral_congr_ae
    apply ae_of_all
    intro s
    change -(∑ i, W (configEquiv J ((DEDUP01.configAmbient J).symm (Z s)) i)) = _
    rw [hpath]
  change (if ∀ s, Z s ∈ CFD23.coordinateDomain q (radius (energy q)) J then
      Real.exp (-t.val * ∫ s, CFD23.coordinateField J (fieldOnCell W) (Z s)
        ∂Fix2.OP.timeLaw) else 0) = _
  rw [hi, neg_mul_neg]
  simp only [realBridgeWeight, hs]
  rfl

theorem coordinate_weight_integrable (q : SUPC.Job)
    (hp : parametersValid (energy q)) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W)
    (t : Defs.Paths.Duration) (X Y : Config J) :
    Integrable (fun ω => realBridgeWeight q J W t
      (Defs.Paths.euclideanPaths J t (configEquiv J X) (configEquiv J Y) ω))
      (BHYP.bridgeNoiseLaw (Direction J)) := by
  let : IsProbabilityMeasure (BHYP.bridgeNoiseLaw (Direction J)) := by
    unfold BHYP.bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  exact Integrable.of_bound
    ((realBridgeWeight_measurable q hp J W hW t).comp
      (Defs.Paths.measurable_euclideanPaths J t _ _)).aestronglyMeasurable
    _ (ae_of_all _ fun ω => realBridgeWeight_bound q J W hW t _)

theorem coordinate_kernel_ofReal (q : SUPC.Job)
    (hp : parametersValid (energy q)) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical (energy q)).geometry W)
    (t : Defs.Paths.Duration) (X Y : Config J) :
    ENNReal.ofReal ((BHYP.euclideanKernel (Direction J) (fun _ => 1)
      (CFD23.coordinateDomain q (radius (energy q)) J)
      (CFD23.coordinateField J (fieldOnCell W)) t
      (DEDUP01.configAmbient J X) (DEDUP01.configAmbient J Y)).re) =
    Thermal.Slab.fieldKernel (physical (energy q)).geometry J
      (radius (energy q)) t.val W (configEquiv J X) (configEquiv J Y) := by
  have ht : Thermal.Slab.duration t.val = t := by
    apply Subtype.ext
    simp [Thermal.Slab.duration, t.property]
  have hS := (F2SAN006.survival_open _ J (radius (energy q))
    (CFD08.physical_region_open q hp)).measurableSet
  have hw : Measurable (fun x =>
      ENNReal.ofReal (realBridgeWeight q J W t x)) :=
    (realBridgeWeight_measurable q hp J W hW t).ennreal_ofReal
  have hg : 0 ≤ BHYP.gaussianDensity (Direction J) (fun _ => 1) t
      (DEDUP01.configAmbient J X) (DEDUP01.configAmbient J Y) := by
    rw [HFKA07.gaussianDensity_endpoint]
    exact ENNReal.toReal_nonneg
  have he : ENNReal.ofReal (BHYP.gaussianDensity (Direction J) (fun _ => 1) t
      (DEDUP01.configAmbient J X) (DEDUP01.configAmbient J Y)) =
      Defs.Paths.endpointWeight J t (configEquiv J X) (configEquiv J Y) := by
    rw [HFKA07.gaussianDensity_endpoint]
    apply ENNReal.ofReal_toReal
    unfold Defs.Paths.endpointWeight
    exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  unfold BHYP.euclideanKernel
  simp only [Complex.ofReal_re, coordinate_bridge_weight q J W hW t X Y]
  rw [ENNReal.ofReal_mul hg, he,
    ofReal_integral_eq_lintegral_ofReal (coordinate_weight_integrable q hp J W hW t X Y)
      (ae_of_all _ fun ω => realBridgeWeight_nonneg q J W t _)]
  have hfree : Thermal.Slab.freeBridge (physical (energy q)).geometry J t.val
      (configEquiv J X) (configEquiv J Y) =
      Defs.Paths.euclideanBridge J t (configEquiv J X) (configEquiv J Y) := by
    change Defs.Paths.euclideanBridge J (Thermal.Slab.duration t.val) _ _ = _
    rw [ht]
  rw [Thermal.Slab.fieldKernel, ← lintegral_indicator hS,
    hfree, Defs.Paths.euclideanBridge,
    lintegral_smul_measure, Defs.Paths.normalizedEuclideanBridge, smul_eq_mul]
  have hwI : (Thermal.Slab.survival (physical (energy q)).geometry J
      (radius (energy q))).indicator
      (fun x => ENNReal.ofReal (Real.exp (t.val * Thermal.Slab.timePotential W x))) =
      fun x => ENNReal.ofReal (realBridgeWeight q J W t x) := by
    funext x
    dsimp only [realBridgeWeight]
    by_cases hx : x ∈ Thermal.Slab.survival (physical (energy q)).geometry J
        (radius (energy q))
    · rw [ite_eq_left hx, indicator_of_mem hx]
    · rw [ite_eq_right hx, indicator_of_notMem hx, ENNReal.ofReal_zero]
  rw [hwI, lintegral_map hw (Defs.Paths.measurable_euclideanPaths J t _ _)]
  rfl

end SFLean.Full.W.RESID301
