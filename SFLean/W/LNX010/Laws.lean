module

public import SFLean.W.LNX010.Diameter
public import OAI.Analysis.HardSphere.Bridges.ReferenceHit

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.LNX010
open SFLean.Full.NCRI

def liftCurve (p : C(Time, Fin 3 → ℝ)) : Path :=
  ⟨fun u => WithLp.toLp 2 (p u), by fun_prop⟩

theorem liftCurve_continuous : Continuous liftCurve := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : C(Time, Fin 3 → ℝ) × Time => WithLp.toLp 2 (p.1 p.2))
  fun_prop

theorem curve_liftCurve (p : C(Time, Fin 3 → ℝ)) : curve (liftCurve p) = p := by
  ext u c
  rfl

theorem noise3_eq : noise3 = OAI.HardSphere.Bridge.law := by
  unfold noise3 OAI.HardSphere.Bridge.law
  simp_rw [SFLean.Full.Defs.Paths.OAIBridge.bridge_correspondence.2]

theorem trialPath_eq (t : ℝ) (y z u : R3) (w : Noise3 × Noise3) :
    trialPath t y z u w = liftCurve (OAI.HardSphere.Bridge.trialPath t y z u w) := by
  ext a c
  rfl

theorem trial_eq (t : ℝ) (y z u : R3) :
    trial t y z u = (OAI.HardSphere.Bridge.trialKernel t y z u).map liftCurve := by
  have hm : Measurable (OAI.HardSphere.Bridge.trialPath t y z u) :=
    ((OAI.HardSphere.Bridge.trialPath_continuous t y z).comp
      (continuous_const.prodMk continuous_id)).measurable
  rw [trial, OAI.HardSphere.Bridge.trialKernel_apply,
    Measure.map_map liftCurve_continuous.measurable hm, ← noise3_eq]
  congr 1

theorem bridge_eq (δ : Duration) (y z : R3) :
    bridgeLaw δ y z = (OAI.HardSphere.Bridge.law.map
      (OAI.HardSphere.Bridge.leg δ.val y z)).map liftCurve := by
  let B (ω : SFLean.Full.Defs.Paths.Direction 1 → SFLean.Full.Defs.Paths.Noise) :
      Noise3 := fun c => SFLean.Full.Defs.Paths.bridge (ω (0,c))
  have hb : Measurable B := Measurable.of_eval fun c =>
    SFLean.Full.Defs.Paths.measurable_bridge.comp (measurable_pi_apply (0,c))
  have hprob : IsProbabilityMeasure SFLean.Full.Defs.Paths.noiseLaw := by
    unfold SFLean.Full.Defs.Paths.noiseLaw
    infer_instance
  letI := hprob
  letI : IsProbabilityMeasure SFLean.Full.Defs.Paths.bridgeLaw := by
    rw [SFLean.Full.Defs.Paths.OAIBridge.bridge_correspondence.2]
    infer_instance
  have hf : (SFLean.Full.Defs.Paths.independentNoise 1).map
      (fun ω d => SFLean.Full.Defs.Paths.bridge (ω d)) =
      Measure.pi (fun _ : SFLean.Full.Defs.Paths.Direction 1 =>
        SFLean.Full.Defs.Paths.bridgeLaw) := by
    unfold SFLean.Full.Defs.Paths.independentNoise SFLean.Full.Defs.Paths.bridgeLaw
    exact Measure.pi_map_pi (fun _ => SFLean.Full.Defs.Paths.measurable_bridge.aemeasurable)
  have hr : MeasurePreserving (fun b : SFLean.Full.Defs.Paths.Direction 1 → C(Time, ℝ) =>
      fun c : Fin 3 => b (0,c))
      (Measure.pi (fun _ => SFLean.Full.Defs.Paths.bridgeLaw)) noise3 := by
    convert measurePreserving_piCongrLeft
      (fun _ : Fin 3 => SFLean.Full.Defs.Paths.bridgeLaw)
      (Equiv.uniqueProd (Fin 3) (Fin 1)) using 1
    · ext b c a
      rfl
    · rfl
  have hB : (SFLean.Full.Defs.Paths.independentNoise 1).map B = noise3 := by
    rw [← hr.map_eq, ← hf, Measure.map_map hr.measurable
      (show Measurable (fun ω : SFLean.Full.Defs.Paths.Direction 1 →
          SFLean.Full.Defs.Paths.Noise => fun d => SFLean.Full.Defs.Paths.bridge (ω d))
        from Measurable.of_eval fun d => SFLean.Full.Defs.Paths.measurable_bridge.comp
          (measurable_pi_apply d))]
    rfl
  have hparticle : Measurable (fun p : SFLean.Full.Defs.Paths.ContainerPath 1 =>
      SFLean.Full.Defs.Paths.containerParticlePath 1 p 0) := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : SFLean.Full.Defs.Paths.ContainerPath 1 × Time => p.1 p.2 0)
    fun_prop
  rw [bridgeLaw, SFLean.Full.Defs.Paths.singleBridge,
    SFLean.Full.Defs.Paths.normalizedEuclideanBridge,
    Measure.map_map hparticle (SFLean.Full.Defs.Paths.measurable_euclideanPaths 1 δ
      (fun _ => y) (fun _ => z)),
    ← noise3_eq, ← hB,
    Measure.map_map (OAI.HardSphere.Bridge.leg_continuous δ.val y z).measurable hb,
    Measure.map_map liftCurve_continuous.measurable
      ((OAI.HardSphere.Bridge.leg_continuous δ.val y z).measurable.comp hb)]
  congr 1
  funext ω
  ext u c
  change y c+u.val*(z c-y c)+_ = (1-u.val)*y c+u.val*z c+_
  ring

theorem regularityMean_eq : regularityMean = OAI.HardSphere.PathCutoff.cubicMean := by
  have hm := SFLean.Full.Defs.Paths.OAIBridge.coordinate_wiener_correspondence 1
  have hmap : Measurable (SFLean.Full.Defs.Paths.OAIBridge.coordinatePaths 1) :=
    Measurable.of_eval fun d =>
      SFLean.Full.Defs.Paths.measurable_wienerPath.comp (measurable_pi_apply d)
  have hcost : Continuous (fun w : OAI.HardSphere.CoordinatePaths 1 =>
      (1+12*OAI.HardSphere.PathCutoff.noiseSize w)^3) :=
    (continuous_const.add (continuous_const.mul
      OAI.HardSphere.PathCutoff.noiseSize_continuous)).pow 3
  rw [OAI.HardSphere.PathCutoff.cubicMean, ← hm,
    integral_map hmap.aemeasurable hcost.aestronglyMeasurable]
  rfl

theorem regularityThreshold_eq :
    regularityThreshold = 64*(OAI.HardSphere.PathCutoff.meanCost+1) := by
  rw [regularityThreshold, regularityMean_eq]
  rfl

theorem regular_iff_project (s : Spatial) (D α t : ℝ) (ht : 0 < t) (hr : 0 < α/D)
    (L : Length) (hR : D^(1/12 : ℝ)*(α/D) < L.val/2)
    (hS : closeScale s D/8 < L.val/2) (p : Path) :
    regular s D α t p ↔ OAI.HardSphere.PathCutoff.Regular (meshCount D α t)
      (α/D) (D^(1/12 : ℝ)) s.Creg (clampTime (D⁻¹/(2*t))) (closeScale s D/8)
      (OAI.HardSphere.Bridge.projectCurve L (curve p)) := by
  have hn : 0 < meshCount D α t := Nat.mul_pos (by norm_num)
    (Nat.ceil_pos.mpr (div_pos ht (sq_pos_of_pos hr)))
  have hn' : (0 : ℝ) < meshCount D α t := by exact_mod_cast hn
  rw [OAI.HardSphere.PathCutoff.regular_lifted_iff
    (OAI.HardSphere.Bridge.projectCurve_lift L (curve p)) _ hr hR hS]
  have hmesh (j : Fin (meshCount D α t)) :
      OAI.HardSphere.PathCutoff.liftedDiameter 0 1
        (fun k => (OAI.HardSphere.Bridge.pathCoordinates (curve p) k).comp
          ⟨OAI.HardSphere.PathCutoff.meshTime j,
            OAI.HardSphere.PathCutoff.meshTime_continuous j⟩) =
      diameter 0 1 (meshPath j p) := by
    rw [diameter_eq_lifted 0 1 zero_le_one]
    rfl
  simp_rw [hmesh]
  have hd (a b : Time) (hab : a ≤ b) :
      OAI.HardSphere.PathCutoff.liftedDiameter a b
        (OAI.HardSphere.Bridge.pathCoordinates (curve p)) = diameter a b p :=
    (diameter_eq_lifted a b hab p).symm
  rw [hd 0 _ (clampTime _).property.1,
    hd _ 1 (OAI.HardSphere.Wiener.reverseTime _).property.2]
  have he : OAI.HardSphere.Wiener.reverseTime (clampTime (D⁻¹/(2*t))) =
      reverseTime (clampTime (D⁻¹/(2*t))) := rfl
  rw [he]
  unfold regular
  rw [inv_mul_eq_div, div_le_iff₀ hn']
  tauto

end SFLean.Full.W.LNX010
