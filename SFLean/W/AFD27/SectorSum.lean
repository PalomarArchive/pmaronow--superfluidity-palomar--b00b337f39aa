module

public import SFLean.W.AFD27.MixedIMS
public import SFLean.W.AFD27.Permutation

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD27
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.THW071

theorem mixed_numberSector_ims {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} {r : ℝ} {σ : State g J}
    (hσ : stateValid r univ σ) (hk : finiteKinetic σ) :
    stateKinetic σ + expect σ (particleSum (maskCost m)) =
      ∑ j : Fin (J+1), (Nat.choose J j.val : ℝ) *
        ∑' k, σ.weight k * kinetic (colorJet hm (firstLabels J j.val) (σ.vector k)) := by
  rw [← mixed_color_ims hm hσ hk]
  calc
    _ = ∑' k, σ.weight k * ∑ j : Fin (J+1), (Nat.choose J j.val : ℝ) *
        kinetic (colorJet hm (firstLabels J j.val) (σ.vector k)) := by
      apply tsum_congr
      intro k
      by_cases hw : 0 < σ.weight k
      · rw [colorJet_numberSectors hm (hσ.2.2.1 k hw).1]
      · have hz : σ.weight k = 0 := le_antisymm (le_of_not_gt hw) (hσ.1 k)
        simp [hz]
    _ = ∑' k, ∑ j : Fin (J+1), (Nat.choose J j.val : ℝ) *
        (σ.weight k * kinetic (colorJet hm (firstLabels J j.val) (σ.vector k))) := by
      apply tsum_congr
      intro k
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ j : Fin (J+1), ∑' k, (Nat.choose J j.val : ℝ) *
        (σ.weight k * kinetic (colorJet hm (firstLabels J j.val) (σ.vector k))) :=
      Summable.tsum_finsetSum (fun j _ =>
        (weighted_color_summable hm hσ hk (firstLabels J j.val)).mul_left _)
    _ = _ := by simp only [tsum_mul_left]

end SFLean.Full.W.AFD27
