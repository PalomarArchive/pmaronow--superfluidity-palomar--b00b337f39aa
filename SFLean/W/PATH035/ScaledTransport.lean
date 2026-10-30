module

public import SFLean.Full.Winding.ScalingEasy
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace SFLean.Full.W.PATH035
open SFLean.Full.Defs.Paths SFLean.Full.Winding

theorem ScaledLawTransportStatement_holds : ScaledLawTransportStatement := by
  intro hmain N L a β r hstd
  obtain ⟨hreg, _, _, hsym, _⟩ := hmain N L a β hstd
  let := hreg.2.2.1
  have hW := hreg.2.2.2.1
  have hscaled := scaled_measurable N L r hW
  have hsm : Measurable (fun x : R3 => r • x) := by fun_prop
  have hlaw : scaledLaw N L a β r =
      (windingLaw N L a β).map (fun x => r • x) := by
    rw [windingLaw, Measure.map_map hsm hW]
    rfl
  have hneg : (windingLaw N L a β).map (fun x => -x) = windingLaw N L a β := by
    have h := hsym.1 (1, fun _ => true)
    have he : signedAction (1, fun _ => true) = (fun x : R3 => -x) := by
      funext x
      ext i
      simp [signedAction]
    rwa [he] at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change IsProbabilityMeasure ((bose N L a β).map (scaledWinding N L r))
    infer_instance
  · rw [hlaw]
    calc
      _ = ((windingLaw N L a β).map (fun x => -x)).map (fun x => r • x) := by
        rw [Measure.map_map measurable_neg hsm, Measure.map_map hsm measurable_neg]
        congr 1
        funext x
        simp
      _ = _ := by rw [hneg]
  · change MemLp id 2 ((bose N L a β).map (scaledWinding N L r))
    apply (memLp_map_measure_iff (by fun_prop) hscaled.aemeasurable).mpr
    exact hreg.2.2.2.2.const_smul r
  · change (∫ x, x ∂(bose N L a β).map (scaledWinding N L r)) = 0
    rw [integral_map hscaled.aemeasurable (by fun_prop)]
    change (∫ x, r • winding N L x ∂bose N L a β) = 0
    rw [integral_smul, hsym.2.1, smul_zero]
  · intro i j
    change ProbabilityTheory.covariance (fun x : R3 => x i) (fun x : R3 => x j)
      ((bose N L a β).map (scaledWinding N L r)) = _
    rw [ProbabilityTheory.covariance_map_fun (by fun_prop) (by fun_prop) hscaled.aemeasurable]
    change ProbabilityTheory.covariance (fun x => r * winding N L x i)
      (fun x => r * winding N L x j) (bose N L a β) = _
    rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right]
    have hi := hsym.2.2 i j
    change ProbabilityTheory.covariance (fun x => winding N L x i)
      (fun x => winding N L x j) (bose N L a β) = _ at hi
    rw [hi]
    split_ifs <;> ring

end SFLean.Full.W.PATH035
