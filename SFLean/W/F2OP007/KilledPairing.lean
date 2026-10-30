module

public import SFLean.W.F2OP007.Integrability
public import SFLean.W.SLW015.TorusMotion
public import SFLean.W.SLW011.MeasureTools
public import SFLean.W.SLW027.KernelLaws
public import SFLean.W.SLW027.EndpointSupport
public import SFLean.W.FOX013.Disintegration
public import OAI.Analysis.HardSphere.Operators.KilledTransitionFormHeat

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2OP007

open SFLean.Full.Operators
open SFLean.Full.Defs

def bridgeFamily (N : ℕ) (L : Length) (β : Paths.Duration)
    (z : Configuration N L × Configuration N L) : Measure (Paths.ConfigurationPath N L) :=
  Paths.torusBridge N L β (Paths.representative N L z.1) (Paths.representative N L z.2)

theorem bridgeFamily_measurable (N : ℕ) (L : Length) (β : Paths.Duration) :
    Measurable (bridgeFamily N L β) :=
  SLW015.measurable_physical_torus_bridge N L β

theorem bind_prod {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (ν : Measure B) [SFinite ν]
    (K : A × B → Measure C) (hK : Measurable K) :
    (μ.prod ν).bind K = μ.bind (fun x => ν.bind (fun y => K (x,y))) := by
  ext s hs
  rw [Measure.bind_apply hs hK.aemeasurable,
    Measure.bind_apply hs (SLW027.measure_family_bind ν hK).aemeasurable]
  calc
    _ = ∫⁻ x, ∫⁻ y, (K (x,y)) s ∂ν ∂μ :=
      lintegral_prod _ ((Measure.measurable_coe hs).comp hK).aemeasurable
    _ = _ := lintegral_congr fun x =>
      (Measure.bind_apply hs (hK.comp measurable_prodMk_left).aemeasurable).symm

theorem bridgeFamily_mixture (N : ℕ) (L : Length) (β : Paths.Duration) :
    ((torusLaw N L).prod (torusLaw N L)).bind (bridgeFamily N L β) =
      OAI.HardSphere.freePathLaw N L β.val := by
  let := OPW009.torusLaw_finite N L
  rw [bind_prod _ _ _ (bridgeFamily_measurable N L β),
    FOX013.torusLaw_eq_paths]
  change (Paths.torusLebesgue N L).bind (fun X => (Paths.torusLebesgue N L).bind
    (fun Y => (Slabs.torusGas N L 1).bridge β X Y)) = _
  simp_rw [SLW015.torus_motion_from_bridges]
  rw [PATH018.bind_parameter_map _ _ (SLW015.continuous_torusMotion N L β).measurable,
    ← FOX013.torusLaw_eq_paths, OPW009.torusLaw_eq]
  have hs := Measure.measurePreserving_swap
    (μ := OAI.HardSphere.coordinateWiener N)
    (ν := (MeasureSpace.volume : Measure (Configuration N L)))
  rw [← hs.map_eq, Measure.map_map
    (SLW015.continuous_torusMotion N L β).measurable measurable_swap]
  rfl

def killedBridgeFamily (N : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration)
    (z : Configuration N L × Configuration N L) : Measure (Paths.ConfigurationPath N L) :=
  (bridgeFamily N L β z).restrict (Paths.survives N L a)

theorem torusSurvives_measurable (N : ℕ) (L : Length) (a : ℝ) :
    MeasurableSet (Paths.survives N L a) := by
  rw [(Paths.OAIBridge.configuration_path_correspondence N L a).2]
  exact (OAI.HardSphere.staysAllowed_open N L a).measurableSet

theorem killedBridgeFamily_measurable (N : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) : Measurable (killedBridgeFamily N L a β) :=
  SLW011.measurable_restrict_family _ (bridgeFamily_measurable N L β) _
    (torusSurvives_measurable N L a)

theorem killedBridgeFamily_mixture (N : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration) :
    ((torusLaw N L).prod (torusLaw N L)).bind (killedBridgeFamily N L a β) =
      OAI.HardSphere.killedPathLaw N L a β.val := by
  rw [OAI.HardSphere.killedPathLaw, ← bridgeFamily_mixture N L β,
    ← (Paths.OAIBridge.configuration_path_correspondence N L a).2]
  exact (SLW011.restrict_bind _ _ (bridgeFamily_measurable N L β) _
    (torusSurvives_measurable N L a)).symm

theorem integral_bind_integrable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (K : A → Measure B) (hK : Measurable K) (f : B → ℂ)
    (hf : Integrable f (μ.bind K)) : Integrable (fun x => ∫ y, f y ∂K x) μ := by
  let k : ProbabilityTheory.Kernel A B := ⟨K, hK⟩
  exact MeasureTheory.Integrable.integral_comp
    (κ := ProbabilityTheory.Kernel.const Unit μ) (η := k) (a := ()) hf

theorem killedBridge_endpoint_integral (N : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) (f g : OAI.HardSphere.ScalarL2 N L)
    (z : Configuration N L × Configuration N L) :
    (∫ x, star (g (x 0)) * f (x 1) ∂killedBridgeFamily N L a β z) =
      star (g z.1) * ((Paths.killedKernel N L a β z.1 z.2).toReal : ℂ) * f z.2 := by
  have he : ∀ᵐ x ∂killedBridgeFamily N L a β z, x 0 = z.1 ∧ x 1 = z.2 :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le
      (SLW027.torusBridge_endpoints N L β z.1 z.2)
  calc
    _ = ∫ _, star (g z.1) * f z.2 ∂killedBridgeFamily N L a β z :=
      integral_congr_ae (he.mono fun _ h => by rw [h.1, h.2])
    _ = _ := by
      rw [integral_const, measureReal_def]
      simp only [killedBridgeFamily, Measure.restrict_apply_univ, bridgeFamily,
        Paths.killedKernel, Complex.real_smul]
      ring

theorem killedKernel_pairs_formHeat (N : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) (f g : OAI.HardSphere.ScalarL2 N L) :
    Integrable (fun z => star (g z.1) *
      ((Paths.killedKernel N L a β z.1 z.2).toReal : ℂ) * f z.2)
        ((torusLaw N L).prod (torusLaw N L)) ∧
    inner ℂ g (OAI.HardSphere.formHeat N L a β.val f) =
      ∫ z, star (g z.1) * ((Paths.killedKernel N L a β z.1 z.2).toReal : ℂ) * f z.2
        ∂((torusLaw N L).prod (torusLaw N L)) := by
  have hi := OAI.HardSphere.integrable_killed_endpoints N L a β.val g f 0 1
  change Integrable (fun x : Paths.ConfigurationPath N L => star (g (x 0)) * f (x 1))
    (OAI.HardSphere.killedPathLaw N L a β.val) at hi
  rw [← killedBridgeFamily_mixture N L a β] at hi
  have he := killedBridge_endpoint_integral N L a β f g
  refine ⟨?_, ?_⟩
  · simpa only [he] using integral_bind_integrable _ _
      (killedBridgeFamily_measurable N L a β) _ hi
  · rw [← OAI.HardSphere.killedTransition_eq_formHeat N L a β.property,
      OAI.HardSphere.killedTransition_pairing, ← killedBridgeFamily_mixture N L a β]
    exact (FOX013.integral_bind _ _ (killedBridgeFamily_measurable N L a β) _ hi).trans
      (integral_congr_ae (Filter.Eventually.of_forall he))

end SFLean.Full.W.F2OP007
