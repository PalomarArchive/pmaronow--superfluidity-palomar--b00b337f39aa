module

public import SFLean.W.THW016.EntropySums
public import SFLean.Full.Entropy.Vendor.EntropyBounds
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD12
open SFLean.Full.Thermal.Energy
open SFLean.Full.Entropy.Vendor.QuantumTrace

/-- Finite heat bounds give entropy finiteness before entropy is evaluated. -/
theorem scalar_entropy_of_finite_heat {I : Type*} [Nonempty I]
    (p e : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : HasSum p 1)
    (hE : Summable (fun i => p i * e i)) (H : ℝ)
    (htrace : ∀ s : Finset I, (∑ i ∈ s, Real.exp (-e i)) ≤ Real.exp H) :
    Summable (fun i => Real.negMulLog (p i)) ∧
      (∑' i, Real.negMulLog (p i)) ≤ (∑' i, p i * e i) + H := by
  have hh : Summable (fun i => Real.exp (-e i)) :=
    summable_of_sum_le (fun i => Real.exp_nonneg _) htrace
  have hc : HasSum (fun i => p i * (-Real.log (gibbsWeight e i)))
      ((∑' i, p i * e i) + Real.log (heatPartition e)) := by
    convert hE.hasSum.add (hp1.mul_right (Real.log (heatPartition e))) using 1
    · funext i
      rw [log_gibbsWeight e hh]
      ring
    · ring
  obtain ⟨hS, hle⟩ := entropy_summable_and_le_crossEntropy p (gibbsWeight e)
    hp (gibbsWeight_pos e hh) hp1 (gibbsWeight_hasSum e hh) hc.summable
  have hlog : Real.log (heatPartition e) ≤ H := by
    calc
      _ ≤ Real.log (Real.exp H) := Real.log_le_log (heatPartition_pos e hh)
        (Real.tsum_le_of_sum_le (fun i => Real.exp_nonneg _) htrace)
      _ = H := Real.log_exp H
  exact ⟨hS, (hle.trans_eq hc.tsum_eq).trans (add_le_add le_rfl hlog)⟩

/-- The heat bound is needed only for the state's positive spectral support. -/
theorem state_entropy_of_finite_heat {g : Geometry} {j : ℕ} {r : ℝ}
    {O : Set Point} {σ : State g j} (hσ : stateValid r O σ)
    (hK : finiteKinetic σ) (b H : ℝ)
    (htrace : ∀ s : Finset {k : ℕ // 0 < σ.weight k},
      (∑ k ∈ s, Real.exp (-b * kinetic (σ.vector k.val))) ≤ Real.exp H) :
    finiteEntropy σ ∧ entropy σ ≤ b * stateKinetic σ + H := by
  have hspec := THW016.stateValid_spectral hσ
  have hpos : ∃ k, 0 < σ.weight k := by
    by_contra hn
    have hz : σ.weight = 0 := by
      funext k
      exact le_antisymm (le_of_not_gt (fun hk => hn ⟨k, hk⟩)) (hσ.1 k)
    have hh := hσ.2.1.tsum_eq
    simp only [hz, Pi.zero_apply, tsum_zero] at hh
    exact zero_ne_one hh
  let : Nonempty {k : ℕ // 0 < σ.weight k} := ⟨⟨hpos.choose, hpos.choose_spec⟩⟩
  have hp : HasSum (fun k : {k : ℕ // 0 < σ.weight k} => σ.weight k.val) 1 := by
    apply (hasSum_subtype_iff_of_support_subset ?_).mpr hσ.2.1
    intro k hk
    exact lt_of_le_of_ne (hσ.1 k) (Ne.symm hk)
  have he : HasSum (fun k : {k : ℕ // 0 < σ.weight k} =>
      σ.weight k.val * kinetic (σ.vector k.val)) (stateKinetic σ) := by
    apply (hasSum_subtype_iff_of_support_subset ?_).mpr hK.hasSum
    intro k hk
    have hn : σ.weight k ≠ 0 := by
      intro hz
      exact hk (by simp [hz])
    exact lt_of_le_of_ne (hσ.1 k) (Ne.symm hn)
  have he' : HasSum (fun k : {k : ℕ // 0 < σ.weight k} =>
      σ.weight k.val * (b * kinetic (σ.vector k.val))) (b * stateKinetic σ) := by
    convert he.mul_left b using 1
    funext k
    ring
  obtain ⟨hS, hle⟩ := scalar_entropy_of_finite_heat
    (fun k : {k : ℕ // 0 < σ.weight k} => σ.weight k.val)
    (fun k => b * kinetic (σ.vector k.val)) (fun k => hσ.1 k.val)
    hp he'.summable H (by simpa only [neg_mul] using htrace)
  have hsupp : Function.support (fun k => Real.negMulLog (σ.weight k)) ⊆
      {k | 0 < σ.weight k} := by
    intro k hk
    have hn : σ.weight k ≠ 0 := by
      intro hz
      exact hk (by simp [hz])
    exact lt_of_le_of_ne (hσ.1 k) (Ne.symm hn)
  have hfull := ((hasSum_subtype_iff_of_support_subset hsupp).mp hS.hasSum).summable
  have hf : finiteEntropy σ := (THW016.finiteEntropy_iff_summable hspec).mpr hfull
  have hsub : (∑' k : {k : ℕ // 0 < σ.weight k}, Real.negMulLog (σ.weight k.val)) =
      entropy σ := ((hasSum_subtype_iff_of_support_subset hsupp).mpr
        (THW016.hasSum_entropy hspec hf)).tsum_eq
  rw [hsub, he'.tsum_eq] at hle
  exact ⟨hf, hle⟩

end SFLean.Full.W.AFD12
