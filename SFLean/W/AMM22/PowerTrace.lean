module

public import SFLean.Full.Contrib.AMM.OperatorLeaves
public import SFLean.W.SDX007.HeatPowerTrace
public import SFLean.W.SDX017.Heat
public import SFLean.W.SDX027.RectangularTrace
public import SFLean.W.SDX028.BasisPowerTrace

@[expose] public section

noncomputable section
open scoped BigOperators ComplexOrder
open SFLean.Full.Thermal.Sandwich

namespace SFLean.Full.W.AMM22

variable {H F I B : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- A finite positive trace controls every power strictly greater than one. -/
theorem finitePowerTrace_of_summable_diagonal (b : HilbertBasis B ℂ H)
    {T : H →L[ℂ] H} (hT : T.IsPositive) (hs : Summable (diagonal b T))
    {q : ℝ} (hq : 1 < q) : FinitePowerTrace b T q := by
  obtain ⟨J, c, x, hx, hsum, he⟩ :=
    SFLean.Full.Entropy.Vendor.QuantumTrace.exists_positive_eigenbasis b hT hs.hasSum
  have hbound (j : J) : x j ≤ ‖T‖ := by
    have h := T.le_opNorm (c j)
    rw [he, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hx j), c.orthonormal.norm_eq_one, mul_one, mul_one] at h
    exact h
  have hp : Summable (fun j => x j ^ q) := by
    apply (hsum.summable.mul_right (‖T‖ ^ (q-1))).of_nonneg_of_le
      (fun j => Real.rpow_nonneg (hx j) q)
    intro j
    calc
      x j ^ q = x j * x j ^ (q-1) := by
        calc
          x j ^ q = x j ^ (1+(q-1)) := by congr 1; ring
          _ = _ := by rw [Real.rpow_add_of_nonneg (hx j)
            (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ q-1), Real.rpow_one]
      _ ≤ x j * ‖T‖ ^ (q-1) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hx j) (hbound j) (by linarith)) (hx j)
  exact (SFLean.Full.W.SDX028.hasSum_power_diagonal b c hT he
    (by linarith : 0 ≤ q) hp).summable

/-- Bounded pullbacks of positive-time heat have a finite positive trace. -/
theorem heat_pullback_summable (b : HilbertBasis B ℂ H)
    (K : Hamiltonian F I) (hK : HeatRegular K) (V : H →L[ℂ] F)
    {t : ℝ} (ht : 0 < t) :
    Summable (diagonal b (V.adjoint.comp ((heat K t).comp V))) := by
  have hp := SFLean.Full.W.SDX007.heat_positive K ht
  have hb (j : I) :
      ‖V.adjoint (K.basis j)‖ * ‖V.adjoint (heat K t (K.basis j))‖ ≤
        ‖V.adjoint‖ ^ 2 * Real.exp (-t * K.energy j) := by
    rw [SFLean.Full.W.SDX007.heat_basis K hK ht j, map_smul, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hv : ‖V.adjoint (K.basis j)‖ ≤ ‖V.adjoint‖ := by
      simpa only [K.basis.orthonormal.norm_eq_one, mul_one] using
        V.adjoint.le_opNorm (K.basis j)
    nlinarith [(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hv,
      Real.exp_pos (-t * K.energy j)]
  have hs : Summable (fun j => ‖V.adjoint (K.basis j)‖ *
      ‖(V.adjoint.comp (heat K t)) (K.basis j)‖) :=
    ((hK.2 t ht).mul_left (‖V.adjoint‖ ^ 2)).of_nonneg_of_le
      (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hb
  have h := (SFLean.Full.W.SDX027.trace_rectangular_product b K.basis
    V.adjoint (V.adjoint.comp (heat K t)) hs).1
  simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    hp.isSelfAdjoint.adjoint_eq, ContinuousLinearMap.comp_assoc] using h

/-- The finite power bound needed by the labelled product realization. -/
theorem heat_pullback_finitePowerTrace (b : HilbertBasis B ℂ H)
    (K : Hamiltonian F I) (hK : HeatRegular K) (V : H →L[ℂ] F)
    {t q : ℝ} (ht : 0 < t) (hq : 1 < q) :
    FinitePowerTrace b (V.adjoint.comp ((heat K t).comp V)) q := by
  exact finitePowerTrace_of_summable_diagonal b
    ((SFLean.Full.W.SDX007.heat_positive K ht).adjoint_conj V)
    (heat_pullback_summable b K hK V ht) hq

end SFLean.Full.W.AMM22
