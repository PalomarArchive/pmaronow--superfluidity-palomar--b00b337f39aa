module

public import SFLean.Full.Entropy.Vendor.EntropyBounds

@[expose] public section

noncomputable section
open scoped BigOperators

namespace SFLean.Full.W.ACAL19
open SFLean.Full.Entropy.Vendor.QuantumTrace

/-- The scalar Gibbs inequality also proves summability of the entropy terms. -/
theorem entropy_control_of_heat {ι : Type*} [Nonempty ι]
    {p E : ι → ℝ} {T : ℝ} (_hT : 0 < T)
    (hp : ∀ i, 0 ≤ p i) (hp1 : HasSum p 1)
    (hE : Summable (fun i => p i * E i))
    (hh : Summable (fun i => Real.exp (-E i / T))) :
    Summable (fun i => Real.negMulLog (p i)) ∧
      (∑' i, Real.negMulLog (p i)) ≤
        (∑' i, p i * E i) / T + Real.log (∑' i, Real.exp (-E i / T)) := by
  let u : ι → ℝ := fun i => E i / T
  have hu : Summable (fun i => Real.exp (-u i)) := by
    simpa only [u, neg_div] using hh
  have hc : HasSum (fun i => p i * (-Real.log (gibbsWeight u i)))
      ((∑' i, p i * E i) / T + Real.log (heatPartition u)) := by
    convert (hE.hasSum.div_const T).add (hp1.mul_right (Real.log (heatPartition u)))
      using 1
    · funext i
      rw [log_gibbsWeight u hu]
      dsimp only [u]
      ring
    · simp only [one_mul]
  have he := entropy_summable_and_le_crossEntropy p (gibbsWeight u)
    hp (gibbsWeight_pos u hu) hp1 (gibbsWeight_hasSum u hu) hc.summable
  refine ⟨he.1, ?_⟩
  have hb := he.2.trans_eq hc.tsum_eq
  simpa only [heatPartition, u, neg_div] using hb

/-- A finite exponential budget suffices; entropy finiteness is a conclusion. -/
theorem entropy_control_of_heat_budget {ι : Type*} [Nonempty ι]
    {p E : ι → ℝ} {T B : ℝ} (hT : 0 < T)
    (hp : ∀ i, 0 ≤ p i) (hp1 : HasSum p 1)
    (hE : Summable (fun i => p i * E i))
    (hh : Summable (fun i => Real.exp (-E i / T)))
    (hB : (∑' i, Real.exp (-E i / T)) ≤ Real.exp B) :
    Summable (fun i => Real.negMulLog (p i)) ∧
      T * (∑' i, Real.negMulLog (p i)) ≤
        (∑' i, p i * E i) + T * B := by
  obtain ⟨hs, hb⟩ := entropy_control_of_heat hT hp hp1 hE hh
  have hZ : 0 < ∑' i, Real.exp (-E i / T) := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact hh.tsum_pos (fun _ => Real.exp_nonneg _) i (Real.exp_pos _)
  have hl : Real.log (∑' i, Real.exp (-E i / T)) ≤ B := by
    calc
      _ ≤ Real.log (Real.exp B) := Real.log_le_log hZ hB
      _ = B := Real.log_exp B
  refine ⟨hs, ?_⟩
  have ht := mul_le_mul_of_nonneg_left (hb.trans (add_le_add le_rfl hl)) hT.le
  rwa [mul_add, mul_div_cancel₀ _ hT.ne'] at ht

end SFLean.Full.W.ACAL19
