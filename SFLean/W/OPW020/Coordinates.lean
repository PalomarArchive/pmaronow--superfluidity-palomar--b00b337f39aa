module

public import SFLean.W.OPW020.FormDomain
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace SFLean.Full.W.OPW020
open SFLean.Full.Operators

abbrev coordinateCount (N : ℕ) := Fintype.card (Direction N)

def coordinateIndex (N : ℕ) : Fin (coordinateCount N) ≃ Direction N :=
  (Fintype.equivFin (Direction N)).symm

def coordinateEquiv (N : ℕ) : (Fin (coordinateCount N) → ℝ) ≃L[ℝ] Ambient N :=
  (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Direction N => ℝ) (coordinateIndex N)).trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Direction N => ℝ)).symm

lemma coordinateEquiv_apply (N : ℕ) (x : Fin (coordinateCount N) → ℝ) (p : Direction N) :
    coordinateEquiv N x p = x ((coordinateIndex N).symm p) := by
  simp [coordinateEquiv, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft]

lemma coordinateEquiv_single (N : ℕ) (i : Fin (coordinateCount N)) :
    coordinateEquiv N (Pi.single i 1) =
      EuclideanSpace.basisFun (Direction N) ℝ (coordinateIndex N i) := by
  apply PiLp.ext
  intro p
  simp [coordinateEquiv_apply, EuclideanSpace.basisFun_apply, Pi.single_apply,
    Equiv.symm_apply_eq]

lemma coordinateEquiv_measurePreserving (N : ℕ) :
    MeasurePreserving (coordinateEquiv N) (Measure.pi (fun _ => realLebesgue)) (ambientLaw N) := by
  have hreal : realLebesgue = MeasureTheory.volume :=
    (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume
  have hamb : ambientLaw N = MeasureTheory.volume :=
    (EuclideanSpace.basisFun (Direction N) ℝ).addHaar_eq_volume
  rw [hamb, hreal]
  exact (PiLp.volume_preserving_toLp (Direction N)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Direction N => ℝ) (coordinateIndex N))

lemma norm_sq_toLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re]
  · apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, inner_self_eq_norm_sq]
  · exact L2.integrable_inner _ _

end SFLean.Full.W.OPW020
