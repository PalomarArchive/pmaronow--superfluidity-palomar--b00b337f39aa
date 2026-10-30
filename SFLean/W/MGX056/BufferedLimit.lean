module

public import SFLean.W.MGX056.BufferedPairing
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-! The semigroup law turns pairing convergence into strong convergence at each time.
An integrable exponential bound then gives convergence of the Laplace vectors. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX056
open SFLean.Full.Magnetic SFLean.Full.Defs

theorem selfAdjoint_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H) :
    ‖A u‖ ^ 2 = (inner ℂ u (A (A u))).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact congrArg Complex.re (hA.isSymmetric u (A u))

theorem strong_tendsto_of_square_pairings {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : ℕ → H →L[ℂ] H) (B : H →L[ℂ] H)
    (hA : ∀ n, IsSelfAdjoint (A n)) (hB : IsSelfAdjoint B) (u : H)
    (hweak : ∀ v, Tendsto (fun n => inner ℂ v (A n u)) atTop (𝓝 (inner ℂ v (B u))))
    (hsquare : Tendsto (fun n => inner ℂ u (A n (A n u)))
      atTop (𝓝 (inner ℂ u (B (B u))))) :
    Tendsto (fun n => A n u) atTop (𝓝 (B u)) := by
  have hnorm : Tendsto (fun n => ‖A n u‖ ^ 2) atTop (𝓝 (‖B u‖ ^ 2)) := by
    have hh : Tendsto (fun n => (inner ℂ u (A n (A n u))).re)
        atTop (𝓝 ((inner ℂ u (B (B u))).re)) :=
      (Complex.continuous_re.tendsto _).comp hsquare
    convert hh using 1
    · exact funext fun n => selfAdjoint_norm_sq (A n) (hA n) u
    · exact congrArg nhds (selfAdjoint_norm_sq B hB u)
  have hcross : Tendsto (fun n => (inner ℂ (B u) (A n u)).re)
      atTop (𝓝 (‖B u‖ ^ 2)) := by
    have hh : Tendsto (fun n => (inner ℂ (B u) (A n u)).re)
        atTop (𝓝 ((inner ℂ (B u) (B u)).re)) :=
      (Complex.continuous_re.tendsto _).comp (hweak (B u))
    convert hh using 1
    exact congrArg nhds (norm_sq_eq_re_inner (𝕜 := ℂ) (B u))
  have hdist : Tendsto (fun n => ‖A n u - B u‖ ^ 2) atTop (𝓝 0) := by
    convert (hnorm.sub (hcross.const_mul 2)).add_const (‖B u‖ ^ 2) using 1
    · funext n
      rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ)]
      simp only [RCLike.re_eq_complex_re]
      ring
    · congr 1
      ring
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero]
    using hdist.sqrt

theorem buffered_shifted_tendsto (h8 : N8ConstructionStatement)
    (hbuffer : R06BufferedGeometryStatement)
    (hsem : ∀ q, Valid q → SemigroupPackage q)
    (p : Problem) (hp : Valid p) (t : ℝ) (ht : 0 ≤ t) (f : Hilbert p) :
    Tendsto (fun n => shiftedTransition (bufferedProblem p n) t f)
      atTop (𝓝 (shiftedTransition p t f)) := by
  have hpn (n : ℕ) := hsem (bufferedProblem p n) ((hbuffer p hp).1 n).2.2
  have hpp := hsem p hp
  apply strong_tendsto_of_square_pairings (H := Hilbert p)
    (fun n => shiftedTransition (bufferedProblem p n) t) (shiftedTransition p t)
    (fun n => LinearMap.IsSymmetric.isSelfAdjoint (E := Hilbert p)
      ((hpn n).2.2.2 t).isSymmetric) (hpp.2.2.2 t) f
  · exact fun g => buffered_shifted_pairing_tendsto h8 hbuffer p hp t ht g f
  · have hlim := buffered_shifted_pairing_tendsto h8 hbuffer p hp (t+t)
      (add_nonneg ht ht) f f
    convert hlim using 1
    · funext n
      rw [(hpn n).1 t t ht ht]
      rfl
    · rw [hpp.1 t t ht ht]
      rfl

theorem N13BufferedLimitStatement_holds :
    SFLean.Full.Magnetic.N13BufferedLimitStatement := by
  intro h8 hbuffer hsem p hp f
  have hpn (n : ℕ) := hsem (bufferedProblem p n) ((hbuffer p hp.1).1 n).2.2
  unfold laplace
  apply tendsto_integral_of_dominated_convergence (fun t : ℝ => Real.exp (-t) * ‖f‖)
  · intro n
    exact ((Real.continuous_exp.comp continuous_neg).smul
      ((hpn n).2.1 f)).aestronglyMeasurable
  · have he : Operators.realLebesgue = MeasureTheory.volume :=
      (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume
    rw [he]
    exact (integrableOn_exp_neg_Ioi 0).mul_const ‖f‖
  · intro n
    exact Eventually.of_forall fun t => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left
        ((hpn n).2.2.1 (max 0 t) (le_max_left _ _) f) (Real.exp_nonneg _)
  · exact Eventually.of_forall fun t =>
      (buffered_shifted_tendsto h8 hbuffer hsem p hp.1 (max 0 t) (le_max_left _ _) f).const_smul _

end SFLean.Full.W.MGX056
