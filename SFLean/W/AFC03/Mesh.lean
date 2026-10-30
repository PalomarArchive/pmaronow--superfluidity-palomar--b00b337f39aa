module

public import SFLean.W.AFC03.Gaussian

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.W.AFC03
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab
open SFLean.Full.W.AFC

theorem iIndepFun_map_iff {Ω Ξ ι β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] [MeasurableSpace β] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (g : Ω → Ξ) (f : ι → Ξ → β)
    (hg : Measurable g) (hf : ∀ i, Measurable (f i)) :
    iIndepFun f (μ.map g) ↔ iIndepFun (fun i => f i ∘ g) μ := by
  let : IsProbabilityMeasure (μ.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hf i).aemeasurable),
    iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hf i).comp hg).aemeasurable)]
  simp only [Measure.map_map (Measurable.of_eval hf) hg,
    Measure.map_map (hf _) hg]
  rfl

theorem meshOscillation_assemble (q : Parameters) (u : ℝ) (y : R3)
    (j : Fin (meshCount q)) (f : Fin 3 → C(Time, ℝ)) :
    meshOscillation q j (assemble u y f) =
      pathDiameter (assemble u 0 (fun c => scalarSegment (meshCount q) j (f c))) /
        radius q := by
  unfold meshOscillation pathDiameter diameterOn
  congr 1
  apply congrArg (fun g : C(Time × Time, ℝ) => ‖g‖)
  ext p
  simp only [ContinuousMap.coe_mk, intervalTime_full]
  congr 1
  ext c
  change (y c + Real.sqrt (2*u)*f c (gridTime (meshCount q) j p.1)) -
      (y c + Real.sqrt (2*u)*f c (gridTime (meshCount q) j p.2)) =
    (0 + Real.sqrt (2*u)*(f c (gridTime (meshCount q) j p.1) -
      f c (gridTime (meshCount q) j zeroTime))) -
    (0 + Real.sqrt (2*u)*(f c (gridTime (meshCount q) j p.2) -
      f c (gridTime (meshCount q) j zeroTime)))
  ring

theorem MeshIndependenceLeafStatement_holds :
    SFLean.Full.Contrib.AFC.MeshIndependenceLeafStatement := by
  intro q _ht y
  let : IsProbabilityMeasure coordinateLaw := coordinate_gaussian.isProbabilityMeasure
  rw [motion_coordinate]
  apply (iIndepFun_map_iff coordinateLaw (assemble (delta q) y)
    (fun j : Fin (meshCount q) => meshOscillation q j)
    (assemble_continuous _ _).measurable
    (fun j => (meshOscillation_continuous q j).measurable)).mpr
  have h := (grid_segment_independence (meshCount q)).comp
    (fun _ f => pathDiameter (assemble (delta q) 0 f) / radius q)
    (fun _ => by fun_prop)
  convert h using 1
  funext j f
  exact meshOscillation_assemble q (delta q) y j f

end SFLean.Full.W.AFC03
