module

public import SFLean.W.MGX047.Domination
public import SFLean.W.MGX047.L2Limit

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX047
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem memLp_remainderAverage (h7 : N7FreeMomentStatement) {p : Problem}
    (hp : Regular p) {f : State p → ℂ} (hf : Test p f) (t : ℝ) (ht : 0 < t) :
    MemLp (remainderAverage p t f) 2 (Operators.torusLaw p.N p.M) := by
  obtain ⟨ha, hb⟩ := averages_memLp h7 p hp f hf t ht
  refine MemLp.ae_eq ?_ ((ha.sub hb).const_smul t⁻¹)
  exact Filter.Eventually.of_forall fun X =>
    (integral_remainderIntegrand h7 hp hf t ht X).symm

theorem remainderAverage_toL2 (h7 : N7FreeMomentStatement) {p : Problem}
    (hp : Regular p) {f : State p → ℂ} (hf : Test p f) (t : ℝ) (ht : 0 < t) :
    toL2 (Operators.torusLaw p.N p.M) (remainderAverage p t f) =
      t⁻¹ • (freeApprox p t f-quadraticApprox p t f) := by
  obtain ⟨ha, hb⟩ := averages_memLp h7 p hp f hf t ht
  have hfun : remainderAverage p t f = t⁻¹ • (freeAverage p t f-quadraticAverage p t f) := by
    funext X
    exact integral_remainderIntegrand h7 hp hf t ht X
  rw [hfun]
  simp only [freeApprox, quadraticApprox, toL2, dif_pos ha, dif_pos hb,
    dif_pos ((ha.sub hb).const_smul t⁻¹)]
  rfl

theorem N12PhaseRemainderStatement_holds : SFLean.Full.Magnetic.N12PhaseRemainderStatement := by
  intro _h1 h3 h7 p hp f hf
  refine ⟨fun t ht => averages_memLp h7 p hp f hf t ht, ?_⟩
  letI : Fact (0 < p.M.val) := ⟨p.M.property⟩
  letI := finite_torusLaw p
  let fc : C(State p, ℂ) := ⟨f, continuous_test hf⟩
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 ∧ t*p.bound ≤ 1 := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      (ht.mul_const p.bound).eventually (gt_mem_nhds (by norm_num : (0 : ℝ)*p.bound < 1))]
      with t ht ht1 htB
    exact ⟨ht, ht1.le, htB.le⟩
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0,
      MemLp (remainderAverage p t f) 2 (Operators.torusLaw p.N p.M) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact memLp_remainderAverage h7 hp hf t ht
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ X ∂Operators.torusLaw p.N p.M,
      ‖remainderAverage p t f X‖ ≤
        ((4+p.bound)*phaseMomentConstant p+p.bound^2+3*p.bound)*‖fc‖ := by
    filter_upwards [hsmall] with t ht
    exact Filter.Eventually.of_forall fun X => norm_remainderAverage_le h7 hp hf
      (norm_nonneg fc) (ContinuousMap.norm_coe_le_norm fc) ht.1 ht.2.1 ht.2.2 X
  have h := tendsto_toL2_zero_of_bound (Operators.torusLaw p.N p.M)
    (fun t : ℝ => remainderAverage p t f) hmem
    (((4+p.bound)*phaseMomentConstant p+p.bound^2+3*p.bound)*‖fc‖) hbound
    (Filter.Eventually.of_forall fun X => tendsto_remainderAverage h3 h7 hp hf X)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact remainderAverage_toL2 h7 hp hf t ht

end SFLean.Full.W.MGX047
