module

public import SFLean.Full.Response.DerivativeNodes

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.WRX010
open SFLean.Full.Response SFLean.Full.Operators SFLean.Full.Defs

theorem blockTraceTerm_contDiff {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (β : Paths.Duration) (k : ℕ) :
    ContDiff ℝ 2 (fun x => blockTraceTerm B β x k) := by
  let _ := Matrix.linftyOpNormedRing (n := Fin (B.size k)) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin (B.size k)) (R := ℂ) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin (B.size k)) (R := ℝ) (α := ℂ)
  have hexp : ContDiff ℝ 2
      (NormedSpace.exp : Matrix (Fin (B.size k)) (Fin (B.size k)) ℂ →
        Matrix (Fin (B.size k)) (Fin (B.size k)) ℂ) :=
    (show AnalyticOnNhd ℝ NormedSpace.exp Set.univ from
      fun x _ => NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiff
  let tr := (Matrix.traceLinearMap (Fin (B.size k)) ℝ ℂ).toContinuousLinearMap
  apply contDiff_const.mul
  change ContDiff ℝ 2 (tr ∘ NormedSpace.exp ∘
    (fun x => ((-2 * β.val / L.val : ℝ) : ℂ) • blockMomentum B k x))
  apply tr.contDiff.comp
  apply hexp.comp
  apply ContDiff.const_smul (𝕜 := ℝ) ((-2 * β.val / L.val : ℝ) : ℂ)
  unfold blockMomentum
  apply ContDiff.sum
  intro b _
  exact (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj b).contDiff).smul_const
    (B.momentum k b)

def axis : ℝ →L[ℝ] R3 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (axialTwist 1)

theorem axis_eq (s : ℝ) : axis s = axialTwist s := by
  ext b
  change s * (if b = 0 then 1 else 0) = (if b = 0 then s else 0)
  split_ifs <;> simp

theorem blockMomentum_axis {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (k : ℕ) (s : ℝ) :
    blockMomentum B k (axialTwist s) = (s : ℂ) • B.momentum k 0 := by
  simp [blockMomentum, axialTwist]

theorem norm_axis_sq (s : ℝ) : ‖axialTwist s‖ ^ 2 = s ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [axialTwist, Real.norm_eq_abs, sq_abs]

theorem trace_pow_real (d : ℕ) (P : Matrix (Fin d) (Fin d) ℂ)
    (hP : P.IsHermitian) (j : ℕ) :
    ((Matrix.trace (P ^ j)).re : ℂ) = Matrix.trace (P ^ j) := by
  have h : star (Matrix.trace (P ^ j)) = Matrix.trace (P ^ j) := by
    rw [← Matrix.trace_conjTranspose, hP.pow j]
  have hi := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at hi
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using (show 0 = (Matrix.trace (P ^ j)).im by
      linarith)

theorem blockTraceTerm_zero {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (β : Paths.Duration) (k : ℕ) :
    blockTraceTerm B β 0 k = (momentumTerm B β 0 k : ℂ) := by
  simp [blockTraceTerm, blockMomentum, momentumTerm, Matrix.trace_one]

theorem partition_zero {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (T : Temperature)
    (hid : ((torusPartition N L a T 0).toReal : ℂ) =
      blockPartition B (inverseTemperature T) 0) :
    (torusPartition N L a T 0).toReal =
      ∑' k, momentumTerm B (inverseTemperature T) 0 k := by
  apply Complex.ofReal_injective
  rw [hid, blockPartition]
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div,
    Real.exp_zero, Complex.ofReal_one, one_mul]
  simp_rw [blockTraceTerm_zero, ← Complex.ofReal_tsum]

theorem partition_zero_pos {N : ℕ} {L : Length} {a : ℝ}
    (B : EnergyBlocks N L a) (T : Temperature) (hB : SpectralBlocks B)
    (hid : ((torusPartition N L a T 0).toReal : ℂ) =
      blockPartition B (inverseTemperature T) 0)
    (hs : Summable (momentumTerm B (inverseTemperature T) 0)) :
    0 < (torusPartition N L a T 0).toReal := by
  rw [partition_zero B T hid]
  apply hs.tsum_pos (i := 0)
  · intro k
    simp only [momentumTerm, pow_zero, Matrix.trace_one, Fintype.card_fin,
      Complex.natCast_re]
    positivity
  · simp only [momentumTerm, pow_zero, Matrix.trace_one, Fintype.card_fin,
      Complex.natCast_re]
    exact mul_pos (Real.exp_pos _) (Nat.cast_pos.mpr (hB.2.1 0).2)

theorem finite_block_jets (hfinite : FiniteTraceJetsStatement)
    {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (T : Temperature) (hH : HermitianMomenta B) (k : ℕ) :
    HasDerivAt (fun s => blockTraceTerm B (inverseTemperature T) (axialTwist s) k)
      ((-2 * T.val⁻¹ / L.val * momentumTerm B (inverseTemperature T) 1 k : ℝ) : ℂ) 0 ∧
    HasDerivAt (deriv (fun s =>
      blockTraceTerm B (inverseTemperature T) (axialTwist s) k))
      ((4 * (T.val⁻¹) ^ 2 / L.val ^ 2 *
        momentumTerm B (inverseTemperature T) 2 k : ℝ) : ℂ) 0 := by
  let c : ℂ := ((-2 * T.val⁻¹ / L.val : ℝ) : ℂ)
  let w : ℂ := (Real.exp (-T.val⁻¹ * B.energy k) : ℂ)
  let f : ℝ → ℂ := fun s =>
    Matrix.trace (NormedSpace.exp (((s : ℂ) * c) • B.momentum k 0))
  obtain ⟨hc, h₁, h₂⟩ := hfinite (B.size k) (B.momentum k 0) c
  have heq : (fun s => blockTraceTerm B (inverseTemperature T) (axialTwist s) k) =
      (fun s => w * f s) := by
    funext s
    simp only [blockTraceTerm, blockMomentum_axis, smul_smul, inverseTemperature,
      c, w, f, mul_comm (c) (s : ℂ)]
  have hD : deriv (fun s => w * f s) = fun s => w * deriv f s := by
    funext s
    exact (((hc.differentiable (by norm_num) s).hasDerivAt).const_mul w).deriv
  rw [heq]
  constructor
  · convert h₁.const_mul w using 1
    have htr : ((Matrix.trace (B.momentum k 0)).re : ℂ) =
        Matrix.trace (B.momentum k 0) := by
      simpa only [pow_one] using trace_pow_real _ _ (hH.1 k 0) 1
    rw [← htr]
    simp only [pow_one, momentumTerm, inverseTemperature, c, w]
    push_cast
    ring
  · rw [hD]
    convert h₂.const_mul w using 1
    rw [← trace_pow_real _ _ (hH.1 k 0) 2]
    simp only [momentumTerm, inverseTemperature, c, w]
    push_cast
    ring

end SFLean.Full.W.WRX010
