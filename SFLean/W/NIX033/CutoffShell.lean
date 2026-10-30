module

public import SFLean.W.NIX033.TorusWeak
public import Mathlib.Analysis.Calculus.FDeriv.Equiv

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.NIX033
open SFLean.Full.Operators SFLean.Full.Normal

def cutoffReal (n : ℕ) (L : Length) (a : ℝ) (i : Fin n) : Configuration (n + 1) L → ℝ :=
  fun Z => cutoff a (torusDistance L (Z 0) (Z i.succ))

theorem cutoffReal_lipschitz (n : ℕ) (L : Length) {a : ℝ} (ha : 0 < a) (i : Fin n) :
    ∃ K : ℝ≥0, LipschitzWith K (cutoffReal n L a i) := by
  let E : ℝ≥0 := (Fintype.card (Fin 3) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal
  have he (j : Fin (n + 1)) :
      LipschitzWith E (fun Z : Configuration (n + 1) L => WithLp.toLp 2 (Z j)) := by
    have hj : LipschitzWith 1 (fun Z : Configuration (n + 1) L => Z j) := LipschitzWith.eval j
    convert!
      (PiLp.lipschitzWith_toLp 2 (fun _ : Fin 3 => AddCircle L.val)).comp hj
      using 1 <;> simp only [mul_one, E, Function.comp_def]
  have hd := LipschitzWith.dist.comp ((he 0).prodMk (he i.succ))
  refine ⟨⟨a⁻¹, inv_nonneg.mpr ha.le⟩ * (2 * max E E), ?_⟩
  convert! (cutoff_lipschitz ha).comp hd using 1
  ext Z
  exact congrArg (cutoff a) (torusDistance_as_dist L (Z 0) (Z i.succ))

theorem cutoffReal_norm_le (n : ℕ) (L : Length) {a : ℝ} (ha : 0 < a) (i : Fin n)
    (Z : Configuration (n + 1) L) : ‖cutoffReal n L a i Z‖ ≤ 1 := by
  change ‖cutoff a (torusDistance L (Z 0) (Z i.succ))‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (cutoff_nonneg ha _)]
  exact cutoff_le_one _ _

theorem cutoffReal_gradient_euclidean (n : ℕ) (L : Length) (a : ℝ) (i : Fin n)
    (p : Direction (n + 1)) (Z : Configuration (n + 1) L) :
    realGradient (n + 1) L (cutoffReal n L a i) p Z =
      fderiv ℝ (euclideanCutoff n L a i) (flatten (n + 1) (representative (n + 1) L Z))
        (EuclideanSpace.basisFun (Direction (n + 1)) ℝ p) := by
  unfold realGradient
  have hfun : (fun Y : Lift (n + 1) => cutoffReal n L a i (project (n + 1) L Y)) =
      euclideanCutoff n L a i ∘ flatten (n + 1) := rfl
  rw [hfun, (flatten (n + 1)).comp_right_fderiv]
  change fderiv ℝ (euclideanCutoff n L a i) _
    (flatten (n + 1) (Pi.single p.1 (Pi.single p.2 1))) = _
  rw [flatten_single]

theorem cutoffReal_gradient_shell (n : ℕ) (L : Length) {a : ℝ} (ha : 0 < a) (i : Fin n)
    (Z : Configuration (n + 1) L) :
    (∑ p, ‖(realGradient (n + 1) L (cutoffReal n L a i) p Z : ℂ)‖ ^ 2) ≤
      if 2 * a < torusDistance L (Z 0) (Z i.succ) ∧
        torusDistance L (Z 0) (Z i.succ) < 3 * a then 2 / a ^ 2 else 0 := by
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, cutoffReal_gradient_euclidean]
  have hproj : euclideanProject (n + 1) L (flatten (n + 1) (representative (n + 1) L Z)) = Z :=
    (lift_project (n + 1) L _).trans (project_representative (n + 1) L Z)
  split_ifs with hs
  · exact euclideanCutoff_gradient_bound n L ha i _
  · have hz := euclideanCutoff_gradient_off_shell n L ha i
      (flatten (n + 1) (representative (n + 1) L Z)) (by simpa only [hproj] using hs)
    simp only [hz, ContinuousLinearMap.zero_apply, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, le_refl]

theorem CutoffShellGradientStatement_holds : SFLean.Full.Normal.CutoffShellGradientStatement := by
  intro n L a ha i
  obtain ⟨K, hf⟩ := cutoffReal_lipschitz n L ha i
  have hcomplex : LipschitzWith (1 * K) (singleCutoff n L a i) :=
    Complex.isometry_ofReal.lipschitz.comp hf
  refine ⟨1 * K, fun p => (realGradient_memLp (cutoffReal n L a i) K hf p).toLp
    (fun Z => (realGradient (n + 1) L (cutoffReal n L a i) p Z : ℂ)), hcomplex, ?_, ?_⟩
  · exact bounded_real_weakGradient (cutoffReal n L a i) K hf (cutoffReal_norm_le n L ha i)
  · have heq : ∀ᵐ Z ∂torusLaw (n + 1) L, ∀ p : Direction (n + 1),
        (realGradient_memLp (cutoffReal n L a i) K hf p).toLp
          (fun Z => (realGradient (n + 1) L (cutoffReal n L a i) p Z : ℂ)) Z =
          (realGradient (n + 1) L (cutoffReal n L a i) p Z : ℂ) :=
      (ae_all_iff).mpr fun p => (realGradient_memLp (cutoffReal n L a i) K hf p).coeFn_toLp
    filter_upwards [heq] with Z hZ
    simp only [hZ]
    exact cutoffReal_gradient_shell n L ha i Z

end SFLean.Full.W.NIX033
