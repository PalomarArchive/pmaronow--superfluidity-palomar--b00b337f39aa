module

public import SFLean.Full.Cycles.SectorNodes
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CYW013
open SFLean.Full.Defs.Paths SFLean.Full.Cycles

theorem euclideanLebesgue_eq :
    euclideanLebesgue = (MeasureTheory.volume : Measure R3) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume

theorem euclidean_cube_mass (L : Length) :
    euclideanLebesgue {x | ∀ c, x c ∈ Ico 0 L.val} = ENNReal.ofReal (L.val ^ 3) := by
  rw [euclideanLebesgue_eq]
  have hs : {x : R3 | ∀ c, x c ∈ Ico 0 L.val} =
      WithLp.ofLp ⁻¹' (univ.pi (fun _ : Fin 3 => Ico 0 L.val)) := by
    ext x
    simp
  rw [hs]
  rw [(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ico)).nullMeasurableSet]
  simp [MeasureTheory.volume_pi, Measure.pi_pi, Real.volume_Ico,
    ENNReal.ofReal_pow L.property.le]

theorem StartMassStatement_holds : SFLean.Full.Cycles.StartMassStatement := by
  intro L
  have : SigmaFinite euclideanLebesgue := by
    rw [euclideanLebesgue_eq]
    infer_instance
  rw [startLaw, Measure.restrict_apply_univ]
  have hs : fundamentalCube 1 L =
      univ.pi (fun _ : Fin 1 => {x : R3 | ∀ c, x c ∈ Ico 0 L.val}) := by
    ext X
    simp [fundamentalCube]
  rw [hs, configurationLebesgue, Measure.pi_pi]
  simpa using euclidean_cube_mass L

end SFLean.Full.W.CYW013
