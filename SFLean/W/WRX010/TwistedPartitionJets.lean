module

public import SFLean.W.WRX010.Series
public import SFLean.W.WRX010.Blocks
public import SFLean.Full.Response.JetComparison

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.WRX010
open SFLean.Full.Response SFLean.Full.Operators SFLean.Full.Defs

theorem real_jets (f : ℝ → ℂ) (hc : ContDiff ℝ 2 f) (v₁ v₂ : ℂ)
    (h₁ : HasDerivAt f v₁ 0) (h₂ : HasDerivAt (deriv f) v₂ 0) :
    HasDerivAt (fun s => (f s).re) v₁.re 0 ∧
    HasDerivAt (deriv (fun s => (f s).re)) v₂.re 0 := by
  have hD : deriv (fun s => (f s).re) = fun s => (deriv f s).re := by
    funext s
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      ((hc.differentiable (by norm_num) s).hasDerivAt)).deriv
  constructor
  · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h₁
  · rw [hD]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h₂

theorem TwistedPartitionJetsStatement_holds :
    SFLean.Full.Response.TwistedPartitionJetsStatement := by
  intro hfinite N L a T B hB hH hseries hid hs
  let β := inverseTemperature T
  let f : ℝ → ℂ := fun s => ∑' k, blockTraceTerm B β (axialTwist s) k
  let c₁ : ℝ := -2 * T.val⁻¹ / L.val
  let c₂ : ℝ := 4 * (T.val⁻¹) ^ 2 / L.val ^ 2
  let A : ℝ := -T.val⁻¹ * N / L.val ^ 2
  let Z : ℝ → ℝ := fun s => (torusPartition N L a T (axialTwist s)).toReal
  let S (j : ℕ) : ℝ := ∑' k, momentumTerm B β j k
  have haxis0 : axialTwist 0 = 0 := by rw [← axis_eq, map_zero]
  have hterm₁ (k : ℕ) :
      deriv ((fun x => blockTraceTerm B β x k) ∘ axis) 0 =
        ((c₁ * momentumTerm B β 1 k : ℝ) : ℂ) := by
    simpa only [Function.comp_def, axis_eq] using
      (finite_block_jets hfinite B T hH k).1.deriv
  have hterm₂ (k : ℕ) :
      deriv (deriv ((fun x => blockTraceTerm B β x k) ∘ axis)) 0 =
        ((c₂ * momentumTerm B β 2 k : ℝ) : ℂ) := by
    simpa only [Function.comp_def, axis_eq] using
      (finite_block_jets hfinite B T hH k).2.deriv
  obtain ⟨hf₁, hf₂⟩ := line_series_jets
    (fun k x => blockTraceTerm B β x k) axis
    (blockTraceTerm_contDiff B β) hseries.1 hseries.2.1
  simp only [axis_eq] at hf₁ hf₂
  simp_rw [hterm₁, ← Complex.ofReal_tsum, tsum_mul_left] at hf₁
  simp_rw [hterm₂, ← Complex.ofReal_tsum, tsum_mul_left] at hf₂
  change HasDerivAt f ((c₁ * S 1 : ℝ) : ℂ) 0 at hf₁
  change HasDerivAt (deriv f) ((c₂ * S 2 : ℝ) : ℂ) 0 at hf₂
  have hpart : (fun s => blockPartition B β (axialTwist s)) =
      (fun s => (Real.exp (A * s ^ 2) : ℂ) * f s) := by
    funext s
    simp only [blockPartition, norm_axis_sq, f]
    congr 3
    dsimp [A, β, inverseTemperature]
    ring
  have hpc : ContDiff ℝ 2 (fun s => blockPartition B β (axialTwist s)) := by
    simpa only [Function.comp_def, axis_eq] using hseries.2.2.comp axis.contDiff
  have hgc : ContDiff ℝ 2 (fun s : ℝ => (Real.exp (A * s ^ 2) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_id.pow 2)).exp
  have hgn (s : ℝ) : (Real.exp (A * s ^ 2) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hfc : ContDiff ℝ 2 f := by
    have heq : f = (fun s => blockPartition B β (axialTwist s) /
        (Real.exp (A * s ^ 2) : ℂ)) := by
      funext s
      rw [congrFun hpart s]
      exact (mul_div_cancel_left₀ _ (hgn s)).symm
    rw [heq]
    simp_rw [div_eq_mul_inv]
    exact hpc.mul (hgc.inv hgn)
  have hfzero : f 0 = ((torusPartition N L a T 0).toReal : ℂ) := by
    simpa [blockPartition, f, haxis0] using (hid 0).symm
  obtain ⟨hp₁, hp₂⟩ := gaussianProductJets A f _ _ hfc hf₁ hf₂
  have hprodC : ContDiff ℝ 2 (fun s => (Real.exp (A * s ^ 2) : ℂ) * f s) := hgc.mul hfc
  obtain ⟨hr₁, hr₂⟩ := real_jets _ hprodC _ _ hp₁ hp₂
  have hZeq : Z = (fun s => ((Real.exp (A * s ^ 2) : ℂ) * f s).re) := by
    funext s
    rw [← congrFun hpart s, ← hid]
    rfl
  have hZpos := partition_zero_pos B T hB (hid 0) (hs 0 (by omega))
  have hmoment (j : ℕ) : S j = (torusPartition N L a T 0).toReal * momentumMoment B T j := by
    dsimp [S, momentumMoment, β]
    field_simp [hZpos.ne']
  refine ⟨?_, ?_, ?_⟩
  · change ContDiff ℝ 2 Z
    rw [hZeq]
    exact Complex.reCLM.contDiff.comp hprodC
  · change HasDerivAt Z _ 0
    rw [hZeq]
    convert hr₁ using 1
    simp only [Complex.ofReal_re]
    rw [hmoment]
    dsimp [c₁]
    ring
  · change HasDerivAt (deriv Z) _ 0
    rw [hZeq]
    convert hr₂ using 1
    rw [hfzero]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    rw [hmoment]
    dsimp [A, c₂]
    ring

end SFLean.Full.W.WRX010
