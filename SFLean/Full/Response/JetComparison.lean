module

public import SFLean.Full.Response.Easy

@[expose] public section

/-! Equality of the two differentiated MGFs supplies the real moment identities. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Response
open SFLean.Full.Operators SFLean.Full.Defs

theorem gaussianProductJets (A : ℝ) (f : ℝ → ℂ) (f₁ f₂ : ℂ)
    (hc : ContDiff ℝ 2 f) (hf : HasDerivAt f f₁ 0) (hf₂ : HasDerivAt (deriv f) f₂ 0) :
    HasDerivAt (fun s => (Real.exp (A * s ^ 2) : ℂ) * f s) f₁ 0 ∧
    HasDerivAt (deriv (fun s => (Real.exp (A * s ^ 2) : ℂ) * f s))
      ((2 * A : ℝ) * f 0 + f₂) 0 := by
  let G : ℝ → ℂ := fun s => (Real.exp (A * s ^ 2) : ℂ)
  let G' : ℝ → ℂ := fun s => (2 * A * s * Real.exp (A * s ^ 2) : ℝ)
  have hG (s : ℝ) : HasDerivAt G (G' s) s := by
    have h := ((((hasDerivAt_id s).pow 2).const_mul A).exp).ofReal_comp
    simp only [Pi.pow_apply, id_eq] at h
    change HasDerivAt G _ s at h
    apply h.congr_deriv
    dsimp [G']
    congr 1
    ring
  have hG' : HasDerivAt G' ((2 * A : ℝ) : ℂ) 0 := by
    convert ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * A)).mul
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul A).exp).ofReal_comp) using 1
    all_goals simp [G', Pi.pow_apply]
  have hD : deriv (fun s => G s * f s) = (fun s => G' s * f s + G s * deriv f s) := by
    funext s
    exact ((hG s).mul ((hc.differentiable (by norm_num) s).hasDerivAt)).deriv
  constructor
  · convert! (hG 0).mul hf using 1
    all_goals simp [G, G']
  · change HasDerivAt (deriv (fun s => G s * f s)) _ 0
    rw [hD]
    convert! (hG'.mul hf).add ((hG 0).mul hf₂) using 1
    all_goals simp [G, G']

theorem mgfJetComparison : MGFJetComparisonStatement := by
  intro N L a T B hZ hp ho he
  let Z := (torusPartition N L a T 0).toReal
  let A := T.val⁻¹ * N / L.val ^ 2
  let M := scalarMGF N L a T
  let m := ∫ x, firstWinding N L x ∂Paths.bose N L a (inverseTemperature T)
  let q := ∫ x, firstWinding N L x ^ 2 ∂Paths.bose N L a (inverseTemperature T)
  obtain ⟨_, _, _, _, hMC, hM₁, hM₂⟩ := hp
  obtain ⟨hOzero, hOC, hO₁, hO₂⟩ := ho
  have hfun : (fun s => ((Z * M s : ℝ) : ℂ)) =
      (fun s => (Real.exp (A * s ^ 2) : ℂ) * overlapAxis B T s) := by
    funext s
    convert he s using 1
    all_goals dsimp [A]
    all_goals congr 3
    all_goals ring
  obtain ⟨hR₁, hR₂⟩ := gaussianProductJets A (overlapAxis B T) _ _ hOC hO₁ hO₂
  have hL₁ : HasDerivAt (fun s => ((Z * M s : ℝ) : ℂ)) ((Z * m : ℝ) : ℂ) 0 :=
    (hM₁.const_mul Z).ofReal_comp
  have hLD : deriv (fun s => ((Z * M s : ℝ) : ℂ)) =
      (fun s => ((Z * deriv M s : ℝ) : ℂ)) := by
    funext s
    exact (((hMC.differentiable (by norm_num) s).hasDerivAt.const_mul Z).ofReal_comp).deriv
  have hL₂ : HasDerivAt (deriv (fun s => ((Z * M s : ℝ) : ℂ))) ((Z * q : ℝ) : ℂ) 0 := by
    rw [hLD]
    exact (hM₂.const_mul Z).ofReal_comp
  rw [← hfun] at hR₁ hR₂
  have hfirst := hL₁.unique hR₁
  have hsecond := hL₂.unique hR₂
  constructor
  · apply (mul_left_cancel₀ (show (Z : ℂ) ≠ 0 by exact_mod_cast hZ.ne'))
    convert hfirst using 1
    all_goals dsimp [Z]
    all_goals push_cast
    all_goals ring
  · have hre := congrArg Complex.re hsecond
    rw [hOzero] at hre
    have hscalar : Z * q = Z *
        (2 * T.val⁻¹ * N / L.val ^ 2 -
          4 * (T.val⁻¹) ^ 2 / L.val ^ 2 * momentumMoment B T 2) := by
      convert hre using 1
      all_goals simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      all_goals dsimp [A, Z]
      all_goals ring
    exact mul_left_cancel₀ hZ.ne' hscalar

end SFLean.Full.Response
