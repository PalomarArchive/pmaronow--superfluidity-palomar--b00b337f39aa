module

public import SFLean.Full.Magnetic.GraphNodes
public import OAI.Analysis.HardSphere.Comparison.LaplaceIntegrand

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.MGX053

open SFLean.Full.Magnetic

lemma laplace_eq_semigroupLaplace (p : Problem) (f : Hilbert p) :
    laplace p f = OAI.HardSphere.semigroupLaplace (shiftedTransition p) f := by
  rfl

lemma laplace_norm_le (p : Problem) (hp : SemigroupPackage p) (f : Hilbert p) :
    ‖laplace p f‖ ≤ ‖f‖ := by
  rw [laplace_eq_semigroupLaplace]
  exact OAI.HardSphere.semigroupLaplace_norm_le (shiftedTransition p) hp.2.1 hp.2.2.1 f

lemma laplace_norm_sub_le (p : Problem) (hp : SemigroupPackage p) (f : Hilbert p)
    {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    ‖laplace p f - shiftedTransition p h (laplace p f)‖ ≤
      (2 * Real.exp 1) * h * ‖f‖ := by
  simpa only [laplace_eq_semigroupLaplace] using
    OAI.HardSphere.semigroupLaplace_norm_sub_le (shiftedTransition p)
      hp.1 hp.2.1 hp.2.2.1 f hh hh1

lemma magneticDefect_le_norm_mul (p : Problem) (h : ℝ) (u : Hilbert p) :
    magneticDefect p h u ≤ ‖u‖ * ‖u - shiftedTransition p h u‖ := by
  have hi := re_inner_le_norm (𝕜 := ℂ) u (u - shiftedTransition p h u)
  change (inner ℂ u (u - shiftedTransition p h u)).re ≤ _ at hi
  have he : (inner ℂ u u).re = ‖u‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
  rw [inner_sub_right, Complex.sub_re, he] at hi
  exact hi

theorem N13LaplaceDefectStatement_holds :
    SFLean.Full.Magnetic.N13LaplaceDefectStatement := by
  intro p hp f h hh hh1
  have hn := laplace_norm_le p hp f
  refine ⟨hn, ?_⟩
  calc
    magneticDefect p h (laplace p f) ≤
        ‖laplace p f‖ * ‖laplace p f - shiftedTransition p h (laplace p f)‖ :=
      magneticDefect_le_norm_mul p h (laplace p f)
    _ ≤ ‖f‖ * ((2 * Real.exp 1) * h * ‖f‖) :=
      mul_le_mul hn (laplace_norm_sub_le p hp f hh.le hh1)
        (norm_nonneg _) (norm_nonneg _)
    _ = 2 * Real.exp 1 * h * ‖f‖ ^ 2 := by ring

end SFLean.Full.W.MGX053
