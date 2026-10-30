module

public import SFLean.Full.Magnetic.SpectralNodes
public import SFLean.W.OPW016.BoundedMul
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX107
open SFLean.Full.Magnetic SFLean.Full.Operators
open SFLean.Full.Defs

theorem measurable_circle_representative (L : Magnetic.Length) :
    Measurable (fun x : AddCircle L.val =>
      (QuotientAddGroup.equivIcoMod L.property 0 x).val) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  change Measurable (fun x : AddCircle L.val => (AddCircle.equivIco L.val 0 x).val)
  apply measurable_of_continuousOn_compl_singleton (0 : AddCircle L.val)
  intro x hx
  exact (continuousAt_subtype_val.comp
    (AddCircle.continuousAt_equivIco L.val 0 (by simpa using hx))).continuousWithinAt

theorem representative_coordinate_measurable (p : Problem) (i : Fin p.N) (c : Fin 3) :
    Measurable (fun X : State p => Paths.representative p.N p.M X i c) :=
  (measurable_circle_representative p.M).comp
    ((measurable_pi_apply c).comp (measurable_pi_apply i))

theorem coefficient_measurable (p : Problem) (d : Paths.Direction p.N) :
    Measurable (fun X => coefficient p X d) := by
  let F : (Fin 3 → ℝ) → ℝ := fun z =>
    1 / 2 * crossProduct (fun c => p.field c) (z - fun c => p.center c) d.2
  have hF : Continuous F := by
    rcases d with ⟨i, c⟩
    fin_cases c <;> simp only [F, crossProduct, LinearMap.mk₂_apply] <;> fun_prop
  change Measurable (fun X => F (fun c => Paths.representative p.N p.M X d.1 c))
  exact hF.measurable.comp (measurable_pi_iff.mpr fun c =>
    representative_coordinate_measurable p d.1 c)

theorem coefficient_bounded (p : Problem) (d : Paths.Direction p.N) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X, ‖(coefficient p X d : ℂ)‖ ≤ B := by
  let F : (Fin 3 → ℝ) → ℂ := fun z =>
    ((1 / 2 * crossProduct (fun c => p.field c) (z - fun c => p.center c) d.2 : ℝ) : ℂ)
  have hF : Continuous F := by
    rcases d with ⟨i, c⟩
    fin_cases c <;> simp only [F, crossProduct, LinearMap.mk₂_apply] <;> fun_prop
  have hK : IsCompact {z : Fin 3 → ℝ | ∀ c, z c ∈ Icc 0 p.M.val} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  obtain ⟨B, hB⟩ := (hK.image hF).isBounded.exists_norm_le
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro X
  apply le_trans (b := B) ?_ (le_max_left _ _)
  apply hB
  refine ⟨(fun c => Paths.representative p.N p.M X d.1 c), ?_, ?_⟩
  · intro c
    have h := (QuotientAddGroup.equivIcoMod p.M.property 0 (X d.1 c)).property
    exact ⟨h.1, le_of_lt (by
      simpa only [Paths.representative, WithLp.ofLp_toLp, zero_add] using h.2)⟩
  · rfl

def coefficientBound (p : Problem) (d : Paths.Direction p.N) : ℝ :=
  (coefficient_bounded p d).choose

theorem coefficientBound_nonneg (p : Problem) (d : Paths.Direction p.N) :
    0 ≤ coefficientBound p d := (coefficient_bounded p d).choose_spec.1

theorem coefficient_norm_le (p : Problem) (d : Paths.Direction p.N) (X : State p) :
    ‖(coefficient p X d : ℂ)‖ ≤ coefficientBound p d :=
  (coefficient_bounded p d).choose_spec.2 X

def coefficientMul (p : Problem) (d : Paths.Direction p.N) : Hilbert p →L[ℂ] Hilbert p :=
  OPW016.boundedMul (fun X => (coefficient p X d : ℂ))
    ((Complex.measurable_ofReal.comp (coefficient_measurable p d)).aestronglyMeasurable)
    (coefficientBound p d) (coefficient_norm_le p d)

theorem coefficientMul_coe (p : Problem) (d : Paths.Direction p.N) (f : Hilbert p) :
    coefficientMul p d f =ᵐ[torusLaw p.N p.M] fun X => (coefficient p X d : ℂ) * f X :=
  OPW016.boundedMul_coe _ _ _ _ f

theorem coefficientMul_norm (p : Problem) (d : Paths.Direction p.N) (f : Hilbert p) :
    ‖coefficientMul p d f‖ ≤ coefficientBound p d * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coefficientMul_coe p d f] with X hX
  rw [hX, norm_mul]
  exact mul_le_mul_of_nonneg_right (coefficient_norm_le p d X) (norm_nonneg _)

def potentialMul (p : Problem) (hp : Valid p) : Hilbert p →L[ℂ] Hilbert p :=
  OPW016.boundedMul (fun X => (p.potential X : ℂ))
    ((Complex.measurable_ofReal.comp hp.2.2.2.1).aestronglyMeasurable)
    p.bound (fun X => by simpa using hp.2.2.2.2.2.1 X)

theorem potentialMul_coe (p : Problem) (hp : Valid p) (f : Hilbert p) :
    potentialMul p hp f =ᵐ[torusLaw p.N p.M] fun X => (p.potential X : ℂ) * f X :=
  OPW016.boundedMul_coe _ _ _ _ f

theorem potentialMul_norm (p : Problem) (hp : Valid p) (f : Hilbert p) :
    ‖potentialMul p hp f‖ ≤ p.bound * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [potentialMul_coe p hp f] with X hX
  rw [hX, norm_mul]
  exact mul_le_mul_of_nonneg_right (by simpa using hp.2.2.2.2.2.1 X) (norm_nonneg _)

theorem potentialMul_symmetric (p : Problem) (hp : Valid p) (u v : Hilbert p) :
    inner ℂ u (potentialMul p hp v) = star (inner ℂ v (potentialMul p hp u)) := by
  change inner ℂ u (potentialMul p hp v) =
    (starRingEnd ℂ) (inner ℂ v (potentialMul p hp u))
  rw [inner_conj_symm, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [potentialMul_coe p hp u, potentialMul_coe p hp v] with X hu hv
  rw [hu, hv]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

end SFLean.Full.W.MGX107
