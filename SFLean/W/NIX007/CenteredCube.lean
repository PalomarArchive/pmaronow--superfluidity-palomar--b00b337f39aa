module

public import SFLean.Full.Normal.GeometryNodes
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.NIX007
open SFLean.Full.Operators SFLean.Full.Normal

theorem circleLaw_eq_standard (L : Length) [Fact (0 < L.val)] :
    circleLaw L = (MeasureSpace.volume : Measure (AddCircle L.val)) := by
  simpa only [circleLaw, realLebesgue, (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume,
    restrict_Ico_eq_restrict_Ioc, zero_add] using
    (AddCircle.measurePreserving_mk L.val 0).map_eq

theorem centeredCoordinate_preserving (L : Length) (x : AddCircle L.val) :
    MeasurePreserving (fun t : ℝ => x + (t : AddCircle L.val))
      (realLebesgue.restrict (Ico (-L.val / 2) (L.val / 2))) (circleLaw L) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  rw [circleLaw_eq_standard, realLebesgue, (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume]
  have hi : -L.val / 2 + L.val = L.val / 2 := by ring
  simpa only [restrict_Ico_eq_restrict_Ioc, hi, Function.comp_def] using
    (measurePreserving_add_left (MeasureSpace.volume : Measure (AddCircle L.val)) x).comp
      (AddCircle.measurePreserving_mk L.val (-L.val / 2))

theorem centeredCoordinates_preserving (L : Length) :
    MeasurePreserving (WithLp.ofLp : R3 → Fin 3 → ℝ) (centeredLaw L)
      (Measure.pi (fun _ : Fin 3 =>
        realLebesgue.restrict (Ico (-L.val / 2) (L.val / 2)))) := by
  let C : Set (Fin 3 → ℝ) := Set.univ.pi (fun _ => Ico (-L.val / 2) (L.val / 2))
  have hC : MeasurableSet C := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hc : (WithLp.ofLp : R3 → Fin 3 → ℝ) ⁻¹' C = centeredCube L := by
    ext z
    simp only [C, mem_preimage, mem_pi, mem_univ, true_implies, centeredCube, mem_ofPred_eq]
  have h := (PiLp.volume_preserving_ofLp (Fin 3)).restrict_preimage hC
  change MeasurePreserving _ _ ((Measure.pi (fun _ : Fin 3 =>
    (MeasureSpace.volume : Measure ℝ))).restrict C) at h
  rw [centeredLaw, (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume]
  simpa only [hc, C, Measure.restrict_pi_pi, realLebesgue,
    (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume] using h

theorem centeredProject_preserving (L : Length) (x : Torus L) :
    MeasurePreserving (centeredProject L x) (centeredLaw L) (singleLaw L) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  have hp := measurePreserving_pi
    (fun _ : Fin 3 => realLebesgue.restrict (Ico (-L.val / 2) (L.val / 2)))
    (fun _ : Fin 3 => (MeasureSpace.volume : Measure (AddCircle L.val)))
    (f := fun c t => x c + (t : AddCircle L.val))
    (fun c => by
      rw [← circleLaw_eq_standard L]
      exact centeredCoordinate_preserving L (x c))
  rw [singleLaw, circleLaw_eq_standard]
  convert hp.comp (centeredCoordinates_preserving L) using 1
  rfl

theorem centeredProject_distance (L : Length) (x : Torus L) (z : R3)
    (hz : z ∈ centeredCube L) :
    torusDistance L (centeredProject L x z) x = ‖z‖ := by
  have hc (c : Fin 3) :
      dist (x c + (z c : AddCircle L.val)) (x c) = ‖z c‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs]
    apply (AddCircle.norm_coe_eq_abs_iff L.val L.property.ne').2
    rw [abs_of_pos L.property]
    exact abs_le.mpr ⟨by linarith [(hz c).1], (hz c).2.le⟩
  simpa only [torusDistance, centeredProject, hc] using (EuclideanSpace.norm_eq z).symm

theorem CenteredCubeStatement_holds : SFLean.Full.Normal.CenteredCubeStatement := by
  intro L x
  exact ⟨centeredProject_preserving L x, fun z hz => centeredProject_distance L x z hz⟩

end SFLean.Full.W.NIX007
