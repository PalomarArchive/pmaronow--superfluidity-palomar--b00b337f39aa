module

public import SFLean.Full.Thermal.Energy.AnalyticLeaves
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW008
open SFLean.Full.Thermal.Energy

theorem pointLaw_sigmaFinite (g : Geometry) : SigmaFinite (pointLaw g) := by
  cases g with
  | container U =>
    dsimp [pointLaw, euclideanLaw, realLaw]
    infer_instance
  | torus L =>
    dsimp [pointLaw, realLaw]
    infer_instance

theorem configLaw_sigmaFinite (g : Geometry) (j : ℕ) : SigmaFinite (configLaw g j) := by
  letI := pointLaw_sigmaFinite g
  dsimp [configLaw]
  infer_instance

theorem append_measurePreserving (g : Geometry) (i k : ℕ) :
    MeasurePreserving (fun Z : Config i × Config k => Fin.append Z.1 Z.2)
      ((configLaw g i).prod (configLaw g k)) (configLaw g (i+k)) := by
  letI := pointLaw_sigmaFinite g
  have h := (measurePreserving_piCongrLeft
    (fun _ : Fin (i+k) => pointLaw g) finSumFinEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin i ⊕ Fin k => pointLaw g))
  convert h using 1
  · funext Z q
    induction q using Fin.addCases with
    | left q =>
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
        MeasurableEquiv.coe_sumPiEquivProdPi_symm]
    | right q =>
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
        MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  · rfl
  · rfl

theorem joinConfig_measurePreserving (g : Geometry) {i j : ℕ} (hi : i ≤ j) :
    MeasurePreserving (fun Z : Config i × Config (j-i) => joinConfig hi Z.1 Z.2)
      ((configLaw g i).prod (configLaw g (j-i))) (configLaw g j) := by
  letI := pointLaw_sigmaFinite g
  exact (measurePreserving_piCongrLeft
    (fun _ : Fin j => pointLaw g) (finCongr (Nat.add_sub_of_le hi))).comp
      (append_measurePreserving g i (j-i))

theorem joinConfig_continuous {i j : ℕ} (hi : i ≤ j) :
    Continuous (fun Z : Config i × Config (j-i) => joinConfig hi Z.1 Z.2) := by
  exact continuous_pi fun q =>
    (continuous_apply (Fin.cast (Nat.add_sub_of_le hi).symm q)).comp
      (Fin.continuous_append i (j-i))

end SFLean.Full.W.THW008
