module

public import SFLean.W.MGX049.Averages
public import SFLean.W.MGX049.PathBounds

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX049
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem killing_error_L2_order4 (h8 : N8ConstructionStatement)
    (p : Problem) (hp : Regular p) (f : State p → ℂ) (hf : Test p f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖freeApprox p t f - transition p t (Operators.scalar (testJet p f))‖ ≤ C*t^4 := by
  letI := torus_finite p
  let g : C(State p, ℂ) := ⟨f, test_continuous hf⟩
  obtain ⟨δ, hδpos, hδ⟩ := hf.2.1.exists_cthickening_subset_open hp.1.2.1 hf.2.2
  let Cg : ℝ := ‖g‖ * OAI.HardSphere.pathTailConstant p.N *
    (2 * OAI.HardSphere.Wiener.normMultiplier / δ)^8 * 16
  have hCg : 0 ≤ Cg := by
    have hc := OAI.HardSphere.pathTailConstant_nonneg p.N
    dsimp [Cg]
    positivity
  let C0 : ℝ := Real.exp p.bound * Cg
  have hC0 : 0 ≤ C0 := mul_nonneg (Real.exp_pos _).le hCg
  let M : ℝ := (measureUnivNNReal (Operators.torusLaw p.N p.M) : ℝ) ^
    (2 : ℝ≥0∞).toReal⁻¹
  have hM : 0 ≤ M := Real.rpow_nonneg (NNReal.coe_nonneg _) _
  refine ⟨M*C0, mul_nonneg hM hC0, ?_⟩
  intro t ht ht1
  have hfree := freeAverage_memLp p hp.1 ht.le (test_continuous hf).measurable
    (norm_nonneg g) g.norm_coe_le_norm
  have hkilled := killedLiftAverage_memLp p hp.1 ht.le (test_continuous hf).measurable
    (norm_nonneg g) g.norm_coe_le_norm
  have htr : transition p t (Operators.scalar (testJet p f)) =
      toL2 (Operators.torusLaw p.N p.M) (killedLiftAverage p t f) := by
    exact transition_eq_killedLiftAverage p hp.1 ht.le (transition p t)
      (h8 p hp.1 t ht.le).1 (test_continuous hf).measurable
      (norm_nonneg g) g.norm_coe_le_norm
  have hb : ∀ᵐ X ∂Operators.torusLaw p.N p.M,
      ‖(freeApprox p t f - transition p t (Operators.scalar (testJet p f))) X‖ ≤
        C0*t^4 := by
    filter_upwards [Lp.coeFn_sub (freeApprox p t f)
      (transition p t (Operators.scalar (testJet p f))),
      toL2_coe _ (freeAverage p t f) hfree,
      toL2_coe _ (killedLiftAverage p t f) hkilled] with X hsub hfreeX hkilledX
    rw [hsub, Pi.sub_apply]
    change ‖toL2 (Operators.torusLaw p.N p.M) (freeAverage p t f) X -
      transition p t (Operators.scalar (testJet p f)) X‖ ≤ _
    rw [hfreeX, htr, hkilledX]
    calc
      _ ≤ Real.exp (p.bound*t) * Cg * t^4 :=
        killing_error_order4 p hp.1 g hδpos hδ ht X
      _ ≤ C0*t^4 := by
        have he : Real.exp (p.bound*t) ≤ Real.exp p.bound :=
          Real.exp_le_exp.mpr (by nlinarith [hp.1.2.2.2.2.1])
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right he hCg) (pow_nonneg ht.le 4)
  exact (Lp.norm_le_of_ae_bound (mul_nonneg hC0 (pow_nonneg ht.le 4)) hb).trans_eq
    (by dsimp [M]; ring)

theorem N12KillRemovalStatement_holds : SFLean.Full.Magnetic.N12KillRemovalStatement := by
  intro h8 _ _ p hp f hf
  obtain ⟨C, hC, hb⟩ := killing_error_L2_order4 h8 p hp f hf
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (g := fun t : ℝ => C*t^3)
    (Eventually.of_forall (fun t => norm_nonneg _)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
        nhdsWithin_le_nhds] with t ht ht1
    have ht' : 0 < t := ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht')]
    calc
      _ ≤ t⁻¹ * (C*t^4) :=
        mul_le_mul_of_nonneg_left (hb t ht' ht1.le) (inv_nonneg.mpr ht'.le)
      _ = C*t^3 := by field_simp
  · have h := (tendsto_const_nhds (x := C)).mul
      ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).pow 3)
    simpa only [id_eq, zero_pow (by norm_num : 3 ≠ 0), mul_zero] using
      h.mono_left nhdsWithin_le_nhds

end SFLean.Full.W.MGX049
