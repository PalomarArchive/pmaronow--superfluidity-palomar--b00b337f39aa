module

public import SFLean.W.AFD.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Thermal.Energy

theorem ConfigurationLawStatement_holds : SFLean.Full.Contrib.AFD.ConfigurationLawStatement := by
  intro q J
  let : SigmaFinite Defs.Paths.euclideanLebesgue := by
    unfold Defs.Paths.euclideanLebesgue
    infer_instance
  let : Measure.IsAddHaarMeasure realLaw := by unfold realLaw; infer_instance
  have hp : MeasurePreserving (@WithLp.toLp 2 Point) euclideanLaw Defs.Paths.euclideanLebesgue := by
    simpa only [euclideanLaw, realLaw, OrthonormalBasis.addHaar_eq_volume,
      Defs.Paths.euclideanLebesgue, volume_pi] using PiLp.volume_preserving_toLp (Fin 3)
  have hp' : MeasurePreserving (configEquiv J)
      (Measure.pi fun _ : Fin J => euclideanLaw) (Defs.Paths.configurationLebesgue J) :=
    measurePreserving_pi _ _ (fun _ => hp)
  have hm : MeasurableSet (Defs.Paths.fundamentalCube J (SUPT.length q)) := by
    simp only [Defs.Paths.fundamentalCube, ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun c =>
      measurableSet_Ico.preimage (by fun_prop)
  have hr := hp'.restrict_preimage hm
  change MeasurePreserving (configEquiv J) (configLaw (energy q).geometry J)
    ((Defs.Paths.configurationLebesgue J).restrict (Defs.Paths.fundamentalCube J (SUPT.length q)))
  convert hr using 1
  dsimp only [configLaw, energy, pointLaw, euclideanLaw]
  simp_rw [← Measure.restrict_pi_pi]
  congr 1
  ext X
  simp [configEquiv, Defs.Paths.fundamentalCube]
  rfl

end SFLean.Full.W.AFD
