module

public import SFLean.Full.NCRI.BridgeNodes
public import SFLean.Full.Defs.Paths.OAIBridge
public import OAI.Analysis.HardSphere.Bridges.TrialHitMeasure
public import OAI.Analysis.HardSphere.Bridges.ConfinedLift
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.LNX014

open SFLean.Full.NCRI

def coordinates (p : Path) : C(Time, (Fin 3 → ℝ)) :=
  ⟨fun u => WithLp.ofLp (p u), by fun_prop⟩

theorem continuous_coordinates : Continuous coordinates := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Path × Time => WithLp.ofLp (p.1 p.2))
  fun_prop

theorem noise3_eq : noise3 = OAI.HardSphere.Bridge.law := by
  unfold noise3 OAI.HardSphere.Bridge.law
  rw [SFLean.Full.Defs.Paths.OAIBridge.bridge_correspondence.2]

theorem trialPath_coordinates (t : ℝ) (y z u : R3) (w : Noise3 × Noise3) :
    coordinates (trialPath t y z u w) =
      OAI.HardSphere.Bridge.trialPath t (WithLp.ofLp y) (WithLp.ofLp z)
        (WithLp.ofLp u) w := by
  ext a j
  rfl

theorem continuous_trialPath (t : ℝ) (y z : R3) :
    Continuous (fun p : R3 × (Noise3 × Noise3) => trialPath t y z p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (R3 × (Noise3 × Noise3)) × Time =>
    leg t y p.1.1 p.1.2.1 (leftTime p.2) +
      leg t z p.1.1 p.1.2.2 (reverseTime (rightTime p.2)) - p.1.1)
  simp only [leg, ContinuousMap.coe_mk]
  unfold pin leftTime rightTime reverseTime
  fun_prop

theorem measurable_trial (t : ℝ) (y z : R3) : Measurable (trial t y z) := by
  have : IsProbabilityMeasure noise3 := by rw [noise3_eq]; infer_instance
  apply Measure.measurable_of_measurable_coe
  intro E hE
  have hm (u : R3) : Measurable (trialPath t y z u) := by
    simpa only [Function.comp_def] using ((continuous_trialPath t y z).comp
      (continuous_const.prodMk continuous_id : Continuous (fun w : Noise3 × Noise3 => (u,w)))).measurable
  simp_rw [SFLean.Full.NCRI.trial, Measure.map_apply (hm _) hE]
  exact measurable_measure_prodMk_left (ν := noise3.prod noise3)
    ((continuous_trialPath t y z).measurable hE)

theorem trial_coordinates (t : ℝ) (y z u : R3) :
    (trial t y z u).map coordinates =
      OAI.HardSphere.Bridge.trialKernel t (WithLp.ofLp y) (WithLp.ofLp z)
        (WithLp.ofLp u) := by
  have hm : Measurable (trialPath t y z u) := by
    simpa only [Function.comp_def] using ((continuous_trialPath t y z).comp
      (continuous_const.prodMk continuous_id : Continuous (fun w : Noise3 × Noise3 => (u,w)))).measurable
  rw [SFLean.Full.NCRI.trial, Measure.map_map continuous_coordinates.measurable
    hm]
  rw [OAI.HardSphere.Bridge.trialKernel_apply, noise3_eq]
  congr 1

def coordinateCell (v : Cell) : Set (Fin 3 → ℝ) :=
  univ.pi (fun j => Ico ((v j : ℝ)-1/2) ((v j : ℝ)+1/2))

theorem measurableSet_coordinateCell (v : Cell) : MeasurableSet (coordinateCell v) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem coordinateCell_preimage (v : Cell) :
    WithLp.ofLp ⁻¹' coordinateCell v = cell v := by
  ext x
  simp only [coordinateCell, mem_preimage, mem_pi, mem_univ, forall_const, mem_Ico, cell,
    mem_setOf_eq]
  constructor <;> intro h j <;> have hj := h j <;> constructor <;> linarith [hj.1, hj.2]

theorem coordinateCell_mass (v : Cell) :
    (MeasureTheory.volume : Measure (Fin 3 → ℝ)) (coordinateCell v) = 1 := by
  simp [coordinateCell, MeasureTheory.volume_pi, Measure.pi_pi, Real.volume_Ico]
  norm_num

theorem coordinates_preserving (v : Cell) :
    MeasurePreserving (@WithLp.ofLp 2 (Fin 3 → ℝ)) (leb.restrict (cell v))
      ((MeasureTheory.volume : Measure (Fin 3 → ℝ)).restrict (coordinateCell v)) := by
  have h : MeasurePreserving (@WithLp.ofLp 2 (Fin 3 → ℝ)) leb
      (MeasureTheory.volume : Measure (Fin 3 → ℝ)) := by
    simpa only [leb, SFLean.Full.Defs.Paths.euclideanLebesgue,
      OrthonormalBasis.addHaar_eq_volume] using PiLp.volume_preserving_ofLp (Fin 3)
  simpa only [coordinateCell_preimage] using
    h.restrict_preimage (measurableSet_coordinateCell v)

theorem averagedTrial_coordinates_apply (t : ℝ) (y z : R3) (v : Cell)
    (E : Set C(Time, (Fin 3 → ℝ))) (hE : MeasurableSet E) :
    averagedTrial t y z v (coordinates ⁻¹' E) =
      ∫⁻ u in coordinateCell v,
        OAI.HardSphere.Bridge.trialKernel t (WithLp.ofLp y) (WithLp.ofLp z) u E
        ∂(MeasureTheory.volume : Measure (Fin 3 → ℝ)) := by
  rw [averagedTrial, Measure.bind_apply (continuous_coordinates.measurable hE)
    (measurable_trial t y z).aemeasurable]
  have hpoint (u : R3) : trial t y z u (coordinates ⁻¹' E) =
      OAI.HardSphere.Bridge.trialKernel t (WithLp.ofLp y) (WithLp.ofLp z)
        (WithLp.ofLp u) E := by
    rw [← trial_coordinates, Measure.map_apply continuous_coordinates.measurable hE]
  simp_rw [hpoint]
  exact (coordinates_preserving v).lintegral_comp
    ((OAI.HardSphere.Bridge.trialKernel t (WithLp.ofLp y) (WithLp.ofLp z)).measurable_coe hE)

end SFLean.Full.W.LNX014
