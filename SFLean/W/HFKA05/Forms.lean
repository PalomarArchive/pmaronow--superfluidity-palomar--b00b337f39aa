module

public import SFLean.Full.Contrib.HFKA05.Nodes
public import SFLean.W.OPW030.Gibbs
public import SFLean.W.THW020.Multiplication

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA05

open SFLean.Full.Contrib.BHYP

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
    (V : X → ℝ) (hV : Measurable V) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)

include hV hbound in
theorem potential_integrable (f : Lp ℂ 2 μ) :
    Integrable (fun x => V x * ‖f x‖^2) μ :=
  (SFLean.Full.W.OPW030.GibbsMultiplierIntegrabilityStatement_holds μ V M hV hbound f).1

include hV hbound in
theorem potential_abs_le (f : Lp ℂ 2 μ) :
    |∫ x, V x * ‖f x‖^2 ∂μ| ≤ M * ‖f‖^2 := by
  have h := SFLean.Full.W.OPW030.GibbsMultiplierIntegrabilityStatement_holds
    μ V M hV hbound f
  simpa only [Operators.multiplicationMoment, ite_eq_left h.1] using h.2

/-- Ambient bounded multiplication can be reused without a smoothness condition. -/
theorem potentialMultiplier_norm_le (hM : 0 ≤ M) :
    ‖SFLean.Full.W.THW020.boundedMultiplier μ V hV M hbound‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [SFLean.Full.W.THW020.boundedMultiplier_coeFn μ V hV M hbound f]
    with x hx
  rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)

theorem potentialMultiplier_selfAdjoint :
    IsSelfAdjoint (SFLean.Full.W.THW020.boundedMultiplier μ V hV M hbound) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change inner ℂ (SFLean.Full.W.THW020.boundedMultiplier μ V hV M hbound f) g =
    inner ℂ f (SFLean.Full.W.THW020.boundedMultiplier μ V hV M hbound g)
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [SFLean.Full.W.THW020.boundedMultiplier_coeFn μ V hV M hbound f,
    SFLean.Full.W.THW020.boundedMultiplier_coeFn μ V hV M hbound g] with x hf hg
  rw [hf, hg]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem potentialMultiplier_quadratic (f : Lp ℂ 2 μ) :
    (inner ℂ f (SFLean.Full.W.THW020.boundedMultiplier μ V hV M hbound f)).re =
      ∫ x, V x * ‖f x‖^2 ∂μ := by
  have he : inner ℂ f (SFLean.Full.W.THW020.boundedMultiplier μ V hV M hbound f) =
      ((∫ x, V x * ‖f x‖^2 ∂μ : ℝ) : ℂ) := by
    rw [SFLean.Full.W.THW020.boundedMultiplier_inner]
    rw [← integral_complex_ofReal]
    congr 1
    ext x
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [he, Complex.ofReal_re]

section Carrier

variable {ι : Type} (D : Set (Operators.FormJet (Lp ℂ 2 μ) ι))

/-- Compression defines the correct scalar potential on any closed carrier.
Its construction does not require a characterization of the carrier by support. -/
def compressedPotential : Operators.physicalSpace D →L[ℂ] Operators.physicalSpace D :=
  (Operators.physicalSpace D).subtypeL.adjoint.comp
    ((SFLean.Full.W.THW020.boundedMultiplier μ V hV M hbound).comp
      (Operators.physicalSpace D).subtypeL)

theorem compressedPotential_selfAdjoint :
    IsSelfAdjoint (compressedPotential μ V hV M hbound D) :=
  (potentialMultiplier_selfAdjoint μ V hV M hbound).adjoint_conj
    (Operators.physicalSpace D).subtypeL

theorem compressedPotential_norm_le (hM : 0 ≤ M) :
    ‖compressedPotential μ V hV M hbound D‖ ≤ M := by
  let J := (Operators.physicalSpace D).subtypeL
  have hJ : ‖J‖ ≤ 1 := Submodule.norm_subtypeL_le _
  have hJa : ‖J.adjoint‖ ≤ 1 := by simpa using hJ
  have hB := potentialMultiplier_norm_le μ V hV M hbound hM
  calc
    _ ≤ ‖J.adjoint‖ * (‖SFLean.Full.W.THW020.boundedMultiplier μ V hV M hbound‖ * ‖J‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (M * 1) := by gcongr
    _ = M := by ring

theorem compressedPotential_quadratic (g : Operators.physicalSpace D) :
    (inner ℂ g (compressedPotential μ V hV M hbound D g)).re =
      ∫ x, V x * ‖(g : Lp ℂ 2 μ) x‖^2 ∂μ := by
  simp only [compressedPotential, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  exact potentialMultiplier_quadratic μ V hV M hbound g

end Carrier

section Form

variable {ι : Type} [Fintype ι] (κ : ι → ℝ) (u : Operators.FormJet (Lp ℂ 2 μ) ι)

theorem scalarForm_difference :
    scalarForm μ κ V u - scalarForm μ κ (fun _ => 0) u =
      ∫ x, V x * ‖Operators.scalar u x‖^2 ∂μ := by
  simp [scalarForm]

include hV hbound in
theorem scalarForm_difference_abs_le :
    |scalarForm μ κ V u - scalarForm μ κ (fun _ => 0) u| ≤
      M * ‖Operators.scalar u‖^2 := by
  rw [scalarForm_difference]
  exact potential_abs_le μ V hV M hbound (Operators.scalar u)

include hV hbound in
theorem shifted_scalarForm_bounds :
    scalarForm μ κ (fun _ => 0) u + ‖Operators.scalar u‖^2 ≤
      scalarForm μ κ V u + (M+1)*‖Operators.scalar u‖^2 ∧
    scalarForm μ κ V u + (M+1)*‖Operators.scalar u‖^2 ≤
      scalarForm μ κ (fun _ => 0) u + (2*M+1)*‖Operators.scalar u‖^2 := by
  have h := abs_le.mp (scalarForm_difference_abs_le μ V hV M hbound κ u)
  constructor <;> nlinarith

include hV hbound in
theorem scalarForm_add_const (c : ℝ) :
    scalarForm μ κ (fun x => V x + c) u =
      scalarForm μ κ V u + c * ‖Operators.scalar u‖^2 := by
  have hi := potential_integrable μ V hV M hbound (Operators.scalar u)
  have hs := ((Lp.memLp (Operators.scalar u)).norm.integrable_sq).const_mul c
  simp only [scalarForm, add_mul, integral_add hi hs, integral_const_mul,
    SFLean.Full.W.OPW030.integral_norm_sq]
  ring

end Form

end SFLean.Full.W.HFKA05
