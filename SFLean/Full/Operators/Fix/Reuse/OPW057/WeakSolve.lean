module

public import SFLean.Full.Operators.Representation
public import SFLean.Full.Operators.Fix.Reuse.OPW057.Coercive
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.Operators.Fix.Reuse.OPW057

open SFLean.Full.Operators

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

/-- The coercive shifted pair solves the full weak equation on the physical carrier. -/
theorem CoerciveWeakSolveStatement_holds :
    SFLean.Full.Operators.CoerciveWeakSolveStatement (H := H) (ι := ι) := by
  intro D q b c C δ hq hb _hc _hC hδ hlo hup
  obtain ⟨Q, hQ⟩ := hq.2.1
  have hmem (u : Q) : (u : FormJet H ι) ∈ D := by
    rw [← hQ]
    exact u.property
  have hclosed : IsClosed (Q : Set (FormJet H ι)) := by
    rw [hQ]
    exact hq.1
  have : CompleteSpace Q := hclosed.completeSpace_coe
  have : CompleteSpace (physicalSpace D) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let P : Q →L[ℂ] H :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => H) none).comp Q.subtypeL
  have hP (u : Q) : P u = scalar (u : FormJet H ι) := rfl
  let a : Q → Q → ℂ := fun v u => b v u + (c : ℂ) * inner ℂ (P v) (P u)
  have haherm (v u : Q) : a v u = star (a u v) := by
    dsimp [a]
    rw [map_add, map_mul, Complex.conj_ofReal, inner_conj_symm]
    change b (v : FormJet H ι) u + (c : ℂ) * inner ℂ (P v) (P u) =
      star (b (u : FormJet H ι) v) + (c : ℂ) * inner ℂ (P v) (P u)
    rw [hb.2.1 v (hmem v) u (hmem u)]
  have haadd (u v w : Q) : a u (v + w) = a u v + a u w := by
    change b (u : FormJet H ι) ((v : FormJet H ι) + w) +
      (c : ℂ) * inner ℂ (P u) (P (v + w)) = _
    rw [hb.2.2.1 u (hmem u) v (hmem v) w (hmem w), map_add, inner_add_right]
    dsimp [a]
    ring
  have hasmul (z : ℂ) (u v : Q) : a u (z • v) = z * a u v := by
    change b (u : FormJet H ι) (z • (v : FormJet H ι)) +
      (c : ℂ) * inner ℂ (P u) (P (z • v)) = _
    rw [hb.2.2.2 z u (hmem u) v (hmem v), map_smul, inner_smul_right]
    dsimp [a]
    ring
  have habound (v u : Q) : ‖a v u‖ ≤ C * ‖v‖ * ‖u‖ :=
    hup u (hmem u) v (hmem v)
  let B : Q →L⋆[ℂ] Q →L[ℂ] ℂ :=
    boundedHermitianForm a haherm haadd hasmul C habound
  have hB (v u : Q) : B v u = a v u := rfl
  have hcoer (u : Q) : δ * ‖u‖ ^ 2 ≤ (B u u).re := by
    rw [hB]
    dsimp [a]
    rw [hb.1 u (hmem u)]
    have hi : (inner ℂ (P u) (P u)).re = ‖P u‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) (P u)).symm
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero, hi]
    simpa only [hP] using hlo u (hmem u)
  obtain ⟨S, hS, hSnorm⟩ := coerciveForm_inverse B δ hδ
    (fun u v => by rw [hB, hB]; exact haherm u v) hcoer
  have hPmem (u : Q) : P u ∈ physicalSpace D := by
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨(u : FormJet H ι), hmem u, hP u |>.symm⟩
  let J : Q →L[ℂ] physicalSpace D := P.codRestrict (physicalSpace D) hPmem
  have hJnorm (u : Q) : ‖J u‖ ≤ ‖u‖ :=
    PiLp.norm_apply_le (u : FormJet H ι) none
  have hJop : ‖J‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound J zero_le_one (fun u => by
      simpa only [one_mul] using hJnorm u)
  have hJadj (f : physicalSpace D) : ‖J.adjoint f‖ ≤ ‖f‖ := by
    calc
      ‖J.adjoint f‖ ≤ ‖J.adjoint‖ * ‖f‖ := J.adjoint.le_opNorm f
      _ = ‖J‖ * ‖f‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hJop (norm_nonneg f)
      _ = ‖f‖ := one_mul _
  let R : physicalSpace D →L[ℂ] physicalSpace D := J.comp (S.comp J.adjoint)
  refine ⟨R, δ⁻¹, inv_pos.mpr hδ, ?_⟩
  intro f
  let u : Q := S (J.adjoint f)
  refine ⟨(u : FormJet H ι), hmem u, rfl, ?_, ?_⟩
  · calc
      ‖(u : FormJet H ι)‖ ≤ δ⁻¹ * ‖J.adjoint f‖ := hSnorm _
      _ ≤ δ⁻¹ * ‖f‖ := mul_le_mul_of_nonneg_left (hJadj f) (inv_pos.mpr hδ).le
  · intro v hv
    let vQ : Q := ⟨v, by change v ∈ (Q : Set (FormJet H ι)); rw [hQ]; exact hv⟩
    have heq := hS (J.adjoint f) vQ
    rw [hB, ContinuousLinearMap.adjoint_inner_right] at heq
    exact heq

end SFLean.Full.Operators.Fix.Reuse.OPW057
