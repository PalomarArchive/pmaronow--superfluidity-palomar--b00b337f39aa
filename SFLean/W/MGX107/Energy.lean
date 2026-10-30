module

public import SFLean.W.MGX107.Pairing
public import SFLean.W.MGX107.Domain

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX107
open SFLean.Full.Magnetic SFLean.Full.Operators
open SFLean.Full.Defs

theorem squared_norm_add_bound {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have ht := norm_add_le x y
  have hn := norm_nonneg (x + y)
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

theorem coefficientMul_sq_bound (p : Problem) (d : Paths.Direction p.N) (f : Hilbert p) :
    ‖coefficientMul p d f‖ ^ 2 ≤ coefficientBound p d ^ 2 * ‖f‖ ^ 2 := by
  have h := coefficientMul_norm p d f
  have hB := coefficientBound_nonneg p d
  nlinarith [norm_nonneg (coefficientMul p d f), norm_nonneg f]

theorem covariant_sq_bound (p : Problem) (d : Paths.Direction p.N) (u : Jet p) :
    ‖covariant p d u‖ ^ 2 ≤ 2 * ‖gradient u d‖ ^ 2 +
      2 * coefficientBound p d ^ 2 * ‖scalar u‖ ^ 2 := by
  have h := squared_norm_add_bound ((-Complex.I) • gradient u d)
    (-coefficientMul p d (scalar u))
  simp only [norm_neg, norm_smul, Complex.norm_I, one_mul] at h
  rw [covariant_apply, sub_eq_add_neg]
  linarith [coefficientMul_sq_bound p d (scalar u)]

theorem gradient_sq_bound (p : Problem) (d : Paths.Direction p.N) (u : Jet p) :
    ‖gradient u d‖ ^ 2 ≤ 2 * ‖covariant p d u‖ ^ 2 +
      2 * coefficientBound p d ^ 2 * ‖scalar u‖ ^ 2 := by
  have he : covariant p d u + coefficientMul p d (scalar u) =
      (-Complex.I) • gradient u d := by rw [covariant_apply, sub_add_cancel]
  have h := squared_norm_add_bound (covariant p d u) (coefficientMul p d (scalar u))
  rw [he] at h
  simp only [norm_smul, norm_neg, Complex.norm_I, one_mul] at h
  linarith [coefficientMul_sq_bound p d (scalar u)]

def fieldBound (p : Problem) : ℝ := ∑ d, coefficientBound p d ^ 2

theorem fieldBound_nonneg (p : Problem) : 0 ≤ fieldBound p :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem covariantEnergy_nonneg (p : Problem) (u : Jet p) : 0 ≤ covariantEnergy p u :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem covariantEnergy_bound (p : Problem) (u : Jet p) :
    covariantEnergy p u ≤ 2 * kinetic u + 2 * fieldBound p * ‖scalar u‖ ^ 2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun d _ => covariant_sq_bound p d u)
  simpa only [covariantEnergy, kinetic, fieldBound, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum] using h

theorem kinetic_bound (p : Problem) (u : Jet p) :
    kinetic u ≤ 2 * covariantEnergy p u + 2 * fieldBound p * ‖scalar u‖ ^ 2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun d _ => gradient_sq_bound p d u)
  simpa only [covariantEnergy, kinetic, fieldBound, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum] using h

theorem magnetic_closed (p : Problem) (hp : Valid p) :
    IsClosedForm (symFormDomain p) (fun u => (magneticPair p u u).re) := by
  let c : ℝ := 2 * fieldBound p + p.bound + 1
  let B : ℝ := 4 * fieldBound p + 2 * p.bound + 3
  have hK := fieldBound_nonneg p
  have hV : 0 ≤ p.bound := hp.2.2.2.2.1
  refine ⟨isClosed_closure, domain_linear p, scalar_injective p,
    c, 2, B, by norm_num, ?_, ?_⟩
  · dsimp [B]
    linarith
  · intro u _
    have hE := covariantEnergy_nonneg p u
    have hlow := kinetic_bound p u
    have hupp := covariantEnergy_bound p u
    have hpot := abs_le.mp (potential_form_bound p hp u)
    have hnorm := jetNorm (H := Hilbert p) (ι := Paths.Direction p.N) u
    have hsq := sq_nonneg ‖scalar u‖
    have hkin : 0 ≤ kinetic u := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    dsimp only
    rw [magneticPair_self_re p hp, hnorm]
    dsimp [c, B]
    constructor
    · nlinarith [mul_nonneg hK hsq]
    · constructor
      · nlinarith [mul_nonneg hK hsq]
      · nlinarith [mul_nonneg hK hkin, mul_nonneg hV hkin]

theorem N19ClosedSymmetricFormStatement_holds :
    SFLean.Full.Magnetic.N19ClosedSymmetricFormStatement := by
  intro p hp _
  exact ⟨magnetic_closed p hp, magneticPair_laws p hp (symFormDomain p)⟩

end SFLean.Full.W.MGX107
