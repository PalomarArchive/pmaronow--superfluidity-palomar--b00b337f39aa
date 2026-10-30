module

public import SFLean.Full.Contrib.AMM.Dict
public import SFLean.W.FOX002.TorusDiagonal
public import SFLean.W.SLW028.BridgeFacts
public import SFLean.W.SLW015.TorusMixture

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.DEDUP201
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab

attribute [local irreducible] torusBridge symmetrizedKernel

theorem measurable_withDensity_family {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B]
    {K : A → Measure B} (hK : Measurable K)
    {d : B → ℝ≥0∞} (hd : Measurable d) :
    Measurable (fun a => (K a).withDensity d) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp_rw [withDensity_apply _ hS, ← lintegral_indicator hS]
  exact (Measure.measurable_lintegral (hd.indicator hS)).comp hK

theorem density_bind {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {K : A → Measure B} (hK : Measurable K)
    {d : B → ℝ≥0∞} (hd : Measurable d) :
    (μ.bind K).withDensity d = μ.bind (fun a => (K a).withDensity d) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hf,
    Measure.lintegral_bind hK.aemeasurable (hd.mul hf).aemeasurable,
    Measure.lintegral_bind (measurable_withDensity_family hK hd).aemeasurable hf.aemeasurable]
  exact lintegral_congr fun a =>
    (lintegral_withDensity_eq_lintegral_mul (K a) hd hf).symm

theorem bind_const_smul {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {K : A → Measure B} (hK : Measurable K) (c : ℝ≥0∞) :
    μ.bind (fun a => c • K a) = c • μ.bind K := by
  rw [← PATH018.bind_density μ measurable_const hK, withDensity_const,
    Measure.bind_smul c μ hK.aemeasurable]

def quotientMotion (N : ℕ) (L : Length) (u : ℝ) :
    Measure (ConfigurationPath N L) :=
  (torusLebesgue N L).bind fun X => (torusLebesgue N L).bind fun Y =>
    torusBridge N L (duration u) (representative N L X) (representative N L Y)

theorem freeBridge_map (N : ℕ) (L : Length) (u : ℝ) (X Y : Start N) :
    (freeBridge (.torus L) N u X Y).map (projectedPath N L) =
      torusBridge N L (duration u) X Y := by
  rw [freeBridge, Measure.map_sum
    (PATH024.continuous_projectedPath N L).measurable.aemeasurable]
  unfold torusBridge
  rfl

theorem freeMotion_map (N : ℕ) (L : Length) (u : ℝ) :
    (freeMotion (.torus L) N u).map (projectedPath N L) = quotientMotion N L u := by
  let μ := startLaw N L
  have hp := (PATH024.continuous_projectedPath N L).measurable
  have hpc := (PATH024.continuous_projectConfiguration N L).measurable
  have hB : Measurable (fun p : Configuration N L × Configuration N L =>
      torusBridge N L (duration u) (representative N L p.1) (representative N L p.2)) :=
    SLW028.torusGas_bridge_family N L 1 (duration u)
  let := SLW028.sFinite_torusLebesgue N L
  have hM := SLW028.measurable_bind_family (torusLebesgue N L) hB
  have hnative : Measurable (fun X : Start N =>
      μ.bind (fun Y => freeBridge (.torus L) N u X Y)) :=
    F2SAN006.measurable_bridge_mixture (.torus L) N u
  change (μ.bind (fun X => μ.bind (fun Y => freeBridge (.torus L) N u X Y))).map
    (projectedPath N L) = _
  rw [SLW015.map_bind_measure μ hnative hp]
  unfold quotientMotion
  change _ = (μ.map (projectConfiguration N L)).bind
    (fun X => (torusLebesgue N L).bind (fun Y => torusBridge N L (duration u)
      (representative N L X) (representative N L Y)))
  rw [PATH018.bind_map_left μ hpc hM]
  apply congrArg (Measure.bind μ)
  funext X
  have hrow : Measurable (fun Y : Start N => freeBridge (.torus L) N u X Y) :=
    (F2SAN006.measurable_freeBridge (.torus L) N u).of_uncurry_left
  rw [SLW015.map_bind_measure μ hrow hp]
  change μ.bind (fun Y => (freeBridge (.torus L) N u X Y).map (projectedPath N L)) =
    ((startLaw N L).map (projectConfiguration N L)).bind
      (fun Y => torusBridge N L (duration u)
        (representative N L (projectConfiguration N L X)) (representative N L Y))
  have hquot : Measurable (fun Y : Configuration N L => torusBridge N L (duration u)
      (representative N L (projectConfiguration N L X)) (representative N L Y)) :=
    hB.comp (f := fun Y : Configuration N L => (projectConfiguration N L X, Y))
      (measurable_const.prodMk measurable_id)
  rw [PATH018.bind_map_left _ hpc hquot]
  apply congrArg (Measure.bind μ)
  funext Y
  rw [freeBridge_map]
  exact PATH010.BridgeRepresentativeStatement_holds N L (duration u) X Y
    (representative N L (projectConfiguration N L X))
    (representative N L (projectConfiguration N L Y))
    (PATH024.project_representative N L _).symm
    (PATH024.project_representative N L _).symm

theorem partitionAt_torus (N : ℕ) (L : Length) (r u : ℝ) :
    partitionAt (.torus L) N r u =
      SFLean.Full.Defs.Paths.partition N L r (duration u) := by
  unfold partitionAt
  simp_rw [F2SAN006.symmetric_torus_project]
  have hm : Measurable (fun X : Configuration N L =>
      symmetrizedKernel N L r (duration u) X X) :=
    (FOX002.symmetrizedKernel_measurable N L r (duration u)).comp
      (measurable_id.prodMk measurable_id)
  rw [show positionLaw (.torus L) N = startLaw N L from rfl,
    ← lintegral_map hm (PATH024.continuous_projectConfiguration N L).measurable]
  change (∫⁻ X, symmetrizedKernel N L r (duration u) X X ∂torusLebesgue N L) = _
  rw [← FOX002.torusLaw_eq_torusLebesgue]
  exact FOX002.diagonal_eq_pathPartition N L r (duration u)

end SFLean.Full.W.DEDUP201
