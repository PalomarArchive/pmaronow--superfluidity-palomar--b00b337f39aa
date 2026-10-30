module

public import SFLean.Full.Fix2.OP.Paths
public import SFLean.W.FOX011.KernelBounds
public import SFLean.W.FOX010.KernelFinite

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2OP007

open SFLean.Full.Operators

theorem torusKernel_finite : SFLean.Full.Fix2.OP.TorusKernelFiniteStatementV2 :=
  SFLean.Full.W.FOX010.TorusKernelFiniteStatementV2_holds

theorem torusKernel_eq_phase_zero (N : ℕ) (L : Length) (a t : ℝ) (ht : 0 < t)
    (X Y : Configuration N L) :
    SFLean.Full.Fix2.OP.torusKernel N L a t X Y =
      SFLean.Full.Operators.Fix.torusPhaseKernel N L a
        ⟨t⁻¹, inv_pos.mpr ht⟩ 0 X Y := by
  rw [SFLean.Full.W.FOX011.torusPhaseKernel_zero]
  simp only [SFLean.Full.Fix2.OP.torusKernel, dif_pos ht,
    SFLean.Full.Operators.Fix.duration, inv_inv]

theorem torusKernel_measurable (N : ℕ) (L : Length) (a t : ℝ) :
    Measurable (fun z : Configuration N L × Configuration N L =>
      SFLean.Full.Fix2.OP.torusKernel N L a t z.1 z.2) := by
  by_cases ht : 0 < t
  · simp_rw [torusKernel_eq_phase_zero N L a t ht]
    exact SFLean.Full.W.FOX011.measurable_torusPhaseKernel N L a ⟨t⁻¹, inv_pos.mpr ht⟩ 0
  · simp only [SFLean.Full.Fix2.OP.torusKernel, dif_neg ht]
    exact measurable_const

theorem torusKernel_uniform_bound (N : ℕ) (L : Length) (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ a X Y,
      ‖SFLean.Full.Fix2.OP.torusKernel N L a t X Y‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := SFLean.Full.W.FOX011.torusBridge_uniform_bound N L ⟨t, ht⟩
  refine ⟨C, hC, fun a X Y => ?_⟩
  rw [SFLean.Full.Fix2.OP.torusKernel, dif_pos ht, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  have hk (σ : Equiv.Perm (Fin N)) :
      SFLean.Full.Defs.Paths.killedKernel N L a ⟨t, ht⟩ X (fun i => Y (σ i)) ≤
        ENNReal.ofReal C :=
    (measure_mono (subset_univ _)).trans (hb _ _)
  have hs : SFLean.Full.Defs.Paths.symmetrizedKernel N L a ⟨t, ht⟩ X Y ≤
      ENNReal.ofReal C := by
    unfold SFLean.Full.Defs.Paths.symmetrizedKernel
    calc
      _ ≤ (N.factorial : ℝ≥0∞)⁻¹ * ∑ _ : Equiv.Perm (Fin N), ENNReal.ofReal C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hk σ) zero_le
      _ = ENNReal.ofReal C := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.card_perm, Fintype.card_fin]
        rw [← mul_assoc, ENNReal.inv_mul_cancel
          (by exact_mod_cast Nat.factorial_ne_zero N) (ENNReal.natCast_ne_top _), one_mul]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq (ENNReal.toReal_ofReal hC.le)

theorem torusKernel_pairing_integrable (N : ℕ) (L : Length) (a t : ℝ) (ht : 0 < t)
    (f g : TorusL2 N L) :
    Integrable (fun z => star (g z.1) * SFLean.Full.Fix2.OP.torusKernel N L a t z.1 z.2 *
      f z.2) ((torusLaw N L).prod (torusLaw N L)) := by
  let := SFLean.Full.W.OPW009.torusLaw_finite N L
  obtain ⟨C, hC, hb⟩ := torusKernel_uniform_bound N L t ht
  have hi : Integrable (fun z : Configuration N L × Configuration N L =>
      C * (‖g z.1‖ * ‖f z.2‖)) ((torusLaw N L).prod (torusLaw N L)) :=
    (((Lp.memLp g).integrable (by norm_num)).norm.mul_prod
      ((Lp.memLp f).integrable (by norm_num)).norm).const_mul C
  refine hi.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · exact ((Complex.continuous_conj.measurable.comp
      ((Lp.stronglyMeasurable g).measurable.comp measurable_fst)).mul
      (torusKernel_measurable N L a t)).mul
        ((Lp.stronglyMeasurable f).measurable.comp measurable_snd) |>.aestronglyMeasurable
  · rw [norm_mul, norm_mul, norm_star]
    calc
      _ ≤ ‖g z.1‖ * C * ‖f z.2‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb a z.1 z.2)
          (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring

end SFLean.Full.W.F2OP007
