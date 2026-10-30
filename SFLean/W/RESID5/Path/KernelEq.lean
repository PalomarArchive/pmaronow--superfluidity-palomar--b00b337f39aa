module

public import SFLean.W.RESID5.Path.Bridge
public import SFLean.W.AFD09.Torus
public import SFLean.W.WSFK.Weights
public import SFLean.W.RESID319.Heat

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID5.Path
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Contrib.RESID319
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Sandwich SFLean.Full.Thermal.Energy

theorem quotient_weight_measurable (q : SUPT.Job) (J : ℕ) (W : R3 → ℝ)
    (hW : Measurable W) (t : Duration) :
    Measurable (fun x : ConfigurationPath J (SUPT.length q) =>
      {x | ∀ s, x s ∈ colorAllowed (labelledGeometry q J) (uncoloured J)}.indicator
        (fun x => ENNReal.ofReal (Real.exp (-t.val *
          (sectorGap (labelledGeometry q J) (uncoloured J) +
            SUPT.pathPotential (labelledPotential q J W) x)))) x) := by
  have hs : MeasurableSet {x : ConfigurationPath J (SUPT.length q) |
      ∀ s, x s ∈ colorAllowed (labelledGeometry q J) (uncoloured J)} := by
    rw [labelledAllowed_eq]
    exact (PATH013.DomainMeasurableStatement_holds.1 J (SUPT.length q) (radius (energy q))).2.measurableSet
  exact ((measurable_const.mul (measurable_const.add
    (WSFK.pathPotential_measurable _ (RESID319.labelledPotential_measurable q J W hW)))).exp.ennreal_ofReal).indicator hs

theorem projected_weight (q : SUPT.Job) (J : ℕ) (W : R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W)
    (t : Duration) (x : ContainerPath J) :
    {x | ∀ s, x s ∈ colorAllowed (labelledGeometry q J) (uncoloured J)}.indicator
      (fun x => ENNReal.ofReal (Real.exp (-t.val *
        (sectorGap (labelledGeometry q J) (uncoloured J) +
          SUPT.pathPotential (labelledPotential q J W) x))))
      (projectedPath J (SUPT.length q) x) =
    AFD09.bridgeWeight J (SUPT.length q) (radius (energy q)) t W x := by
  have hs : (∀ s, projectedPath J (SUPT.length q) x s ∈
      colorAllowed (labelledGeometry q J) (uncoloured J)) ↔
      x ∈ Thermal.Slab.survival (.torus (SUPT.length q)) J (radius (energy q)) := by
    rw [labelledAllowed_eq, F2SAN006.survival_torus]
    rfl
  unfold AFD09.bridgeWeight
  by_cases hx : x ∈ Thermal.Slab.survival (.torus (SUPT.length q)) J (radius (energy q))
  · have hm : projectedPath J (SUPT.length q) x ∈
        {x : ConfigurationPath J (SUPT.length q) | ∀ s, x s ∈
          colorAllowed (labelledGeometry q J) (uncoloured J)} := hs.mpr hx
    rw [indicator_of_mem hm, indicator_of_mem hx]
    rw [uncoloured_gap, zero_add, projected_pathPotential q J W hW x, neg_mul_neg]
  · have hm : projectedPath J (SUPT.length q) x ∉
        {x : ConfigurationPath J (SUPT.length q) | ∀ s, x s ∈
          colorAllowed (labelledGeometry q J) (uncoloured J)} := fun h => hx (hs.mp h)
    rw [indicator_of_notMem hm, indicator_of_notMem hx]

theorem colorPathKernel_eq_torusField (q : SUPT.Job) (J : ℕ) (W : R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W) (t : Duration)
    (X Y : Configuration J (SUPT.length q)) :
    SUPT.colorPathKernel (SUPT.length q) (labelledGeometry q J) (uncoloured J)
      (labelledPotential q J W) t X Y =
    AFD09.torusField J (SUPT.length q) (radius (energy q)) t W
      (representative J (SUPT.length q) X) (representative J (SUPT.length q) Y) := by
  have hs : MeasurableSet {x : ConfigurationPath J (SUPT.length q) |
      ∀ s, x s ∈ colorAllowed (labelledGeometry q J) (uncoloured J)} := by
    rw [labelledAllowed_eq]
    exact (PATH013.DomainMeasurableStatement_holds.1 J (SUPT.length q) (radius (energy q))).2.measurableSet
  unfold SUPT.colorPathKernel
  rw [← lintegral_indicator hs, SUPT.mixedTorusBridge, lintegral_sum_measure]
  unfold AFD09.torusField AFD09.euclideanField
  apply tsum_congr
  intro k
  rw [uncoloured_mixedEuclideanBridge, lintegral_map (quotient_weight_measurable q J W hW.1 t)
    (WSFK.measurable_projectedPath J (SUPT.length q))]
  apply lintegral_congr
  intro x
  exact projected_weight q J W hW t x

theorem torusKilledKernelDictionary_holds :
    SFLean.Full.Contrib.RESID5.Path.TorusKilledKernelDictionaryStatement := by
  intro q J W hW
  let μ := configLaw (energy q).geometry J
  let : IsFiniteMeasure μ := THW018.torusConfig_finite (SUPT.length q) J
  have hrep := THW003.representative_project_ae J (SUPT.length q)
  have hrep1 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hrep
  have hrep2 := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hrep
  filter_upwards [hrep1, hrep2] with XY hx hy _
  have hx' : representative J (SUPT.length q)
      (OAI.HardSphere.project J (SUPT.length q) XY.1) = configEquiv J XY.1 := by
    exact congrArg (configEquiv J) hx
  have hy' : representative J (SUPT.length q)
      (OAI.HardSphere.project J (SUPT.length q) XY.2) = configEquiv J XY.2 := by
    exact congrArg (configEquiv J) hy
  rw [colorPathKernel_eq_torusField q J W hW (halfTime q), AFD09.torusField_eq, hx', hy']
  have ht : (halfTime q).val = Thermal.Slab.beta (SUPT.native q) / 2 := by
    simp [halfTime, Thermal.Slab.beta, SUPT.native]
    ring
  rw [ht]
  rfl

end SFLean.Full.W.RESID5.Path
