module

public import SFLean.Full.Cycles.SectorNodes
public import SFLean.Full.Defs.Paths.LiftNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CYW013
open SFLean.Full.Defs.Paths SFLean.Full.Cycles

theorem continuous_particle (L : Length) :
    Continuous (fun x : ConfigurationPath 1 L => particlePath 1 L x 0) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ConfigurationPath 1 L × Time => p.1 p.2 0)
  fun_prop

theorem continuous_projection (L : Length) : Continuous (projectedPath 1 L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath 1 × Time => projectConfiguration 1 L (p.1 p.2))
  unfold projectConfiguration project
  fun_prop

theorem measurable_lifted_pair (L : Length) (k : Z3) :
    Measurable (fun X : Start 1 => (X, liftedEndpoint 1 L X (fun _ => k))) :=
  measurable_id.prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply i).add measurable_const)

theorem measurable_sector_bridge (hk : EuclideanKernelMeasurableStatement)
    (L : Length) (t : Duration) (k : Z3) :
    Measurable (fun X : Start 1 =>
      euclideanBridge 1 t X (liftedEndpoint 1 L X (fun _ => k))) := by
  have h := (hk 1 t).comp (measurable_lifted_pair L k)
  simpa only [Function.comp_def] using h

theorem measurable_projected_particle (L : Length) :
    Measurable (fun x : ContainerPath 1 => particlePath 1 L (projectedPath 1 L x) 0) :=
  ((continuous_particle L).comp (continuous_projection L)).measurable

theorem sector_fiber_measurable (hk : EuclideanKernelMeasurableStatement)
    (L : Length) (t : Duration) (k : Z3) :
    Measurable (fun X : Start 1 =>
      (euclideanBridge 1 t X (liftedEndpoint 1 L X (fun _ => k))).map
        (fun x => particlePath 1 L (projectedPath 1 L x) 0)) := by
  exact (Measure.measurable_map _ (measurable_projected_particle L)).comp
    (measurable_sector_bridge hk L t k)

theorem loop_fiber_sum (L : Length) (t : Duration) (X : Start 1) :
    (torusBridge 1 L t X X).map (fun x => particlePath 1 L x 0) =
      Measure.sum (fun k : Z3 =>
        (euclideanBridge 1 t X (liftedEndpoint 1 L X (fun _ => k))).map
          (fun x => particlePath 1 L (projectedPath 1 L x) 0)) := by
  unfold torusBridge
  rw [Measure.map_sum (continuous_particle L).measurable.aemeasurable]
  simp_rw [Measure.map_map (continuous_particle L).measurable
    (continuous_projection L).measurable]
  let e := Equiv.funUnique (Fin 1) Z3
  convert Measure.sum_comp_equiv e _ using 1
  congr 1
  funext k
  congr 2
  funext i
  simp only [liftedEndpoint]
  rw [Subsingleton.elim i 0]
  rfl

theorem LoopSectorSumStatement_holds : SFLean.Full.Cycles.LoopSectorSumStatement := by
  intro hk L t
  let f (k : Z3) (X : Start 1) :=
    (euclideanBridge 1 t X (liftedEndpoint 1 L X (fun _ => k))).map
      (fun x => particlePath 1 L (projectedPath 1 L x) 0)
  have hf (k : Z3) : Measurable (f k) := sector_fiber_measurable hk L t k
  have hsum : Measurable (fun X => Measure.sum (fun k => f k X)) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [Measure.sum_apply _ hs]
    exact Measurable.tsum (fun k => (Measure.measurable_coe hs).comp (hf k))
  unfold loopBridge loopSector
  simp_rw [loop_fiber_sum]
  ext s hs
  rw [Measure.bind_apply hs hsum.aemeasurable, Measure.sum_apply _ hs]
  change (∫⁻ X, Measure.sum (fun k => f k X) s ∂startLaw 1 L) =
    ∑' k, (startLaw 1 L).bind (f k) s
  simp_rw [Measure.sum_apply _ hs, Measure.bind_apply hs (hf _).aemeasurable]
  exact lintegral_tsum (fun k => ((Measure.measurable_coe hs).comp (hf k)).aemeasurable)

def project_loop (L : Length) (z : C(Time, R3)) : Loop L :=
  ⟨fun u => project L (z u), by unfold project; fun_prop⟩

theorem continuous_project_loop (L : Length) : Continuous (project_loop L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : C(Time, R3) × Time => project L (p.1 p.2))
  unfold project
  fun_prop

theorem displacement_project_loop (L : Length) (z : C(Time, R3)) :
    displacement L (project_loop L z) = z oneTime - z zeroTime :=
  displacement_eq_of_lift L (project_loop L z) z (fun _ _ => rfl)

/-- Lift existence makes projection surjective; lifted displacement descends from endpoint evaluation. -/
theorem displacement_measurable (L : Length) : Measurable (displacement L) := by
  have hsurj : Function.Surjective (project_loop L) := by
    intro γ
    obtain ⟨z, hz⟩ := lift_exists L γ
    refine ⟨z, ?_⟩
    ext u c
    exact hz u c
  apply ((continuous_project_loop L).measurable.measurable_comp_iff_of_surjective hsurj).mp
  have he : displacement L ∘ project_loop L = fun z => z oneTime - z zeroTime :=
    funext (displacement_project_loop L)
  rw [he]
  exact (ContinuousMap.measurable_eval oneTime).sub (ContinuousMap.measurable_eval zeroTime)

end SFLean.Full.W.CYW013
