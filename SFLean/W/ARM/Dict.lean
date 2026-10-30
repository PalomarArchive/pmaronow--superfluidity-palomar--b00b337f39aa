module

public import SFLean.Full.Contrib.ARM.Dict
public import SFLean.W.MGX077.NamedLaws
public import SFLean.W.OPW001.NamedLaw

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SFLean.Full.W.ARM
open SFLean.Full.Contrib.ARM SFLean.Full.Thermal.Energy

theorem StartLawStatement_holds : SFLean.Full.Contrib.ARM.StartLawStatement := by
  intro L j
  let : SigmaFinite realLaw := by unfold realLaw; infer_instance
  let : SigmaFinite SFLean.Full.Operators.realLebesgue :=
    SFLean.Full.W.MGX077.realLebesgue_sigmaFinite
  let : SigmaFinite SFLean.Full.Defs.Paths.euclideanLebesgue := by
    unfold SFLean.Full.Defs.Paths.euclideanLebesgue
    infer_instance
  have he := SFLean.Full.W.MGX077.coordinates_preserving
  have hr := he.restrict_preimage
    (MeasurableSet.univ_pi (fun _ : Fin 3 => measurableSet_Ico (a := (0 : ℝ)) (b := L.val)))
  rw [Measure.restrict_pi_pi] at hr
  have hpre : (WithLp.ofLp : SFLean.Full.Defs.Paths.R3 → (Fin 3 → ℝ)) ⁻¹'
      (univ.pi fun _ : Fin 3 => Ico (0 : ℝ) L.val) =
      {y | ∀ c, y c ∈ Ico 0 L.val} := by ext y; simp
  rw [hpre] at hr
  have ht := hr.symm (show SFLean.Full.Defs.Paths.R3 ≃ᵐ (Fin 3 → ℝ) from
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm)
  have hcube : SFLean.Full.Defs.Paths.fundamentalCube j L =
      univ.pi fun _ : Fin j => {y : SFLean.Full.Defs.Paths.R3 | ∀ c, y c ∈ Ico 0 L.val} := by
    ext X
    simp [SFLean.Full.Defs.Paths.fundamentalCube]
  unfold SFLean.Full.Defs.Paths.startLaw SFLean.Full.Defs.Paths.configurationLebesgue
  rw [hcube, Measure.restrict_pi_pi]
  exact (measurePreserving_pi _ _ (fun _ : Fin j => ht)).map_eq

theorem QuotientLawStatement_holds : SFLean.Full.Contrib.ARM.QuotientLawStatement := by
  intro _hstart L j
  rw [SFLean.Full.W.MGX077.torusLebesgue_eq_torusLaw]
  exact SFLean.Full.W.OPW001.OAINamedLawStatement_holds j L

end SFLean.Full.W.ARM
