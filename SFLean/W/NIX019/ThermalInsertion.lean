module

public import SFLean.Full.Normal.TraceNodes
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

noncomputable section

open scoped ENNReal BigOperators

namespace SFLean.Full.W.NIX019

open SFLean.Full.Operators SFLean.Full.Normal

theorem canonicalHeat_eq_tsum (n : ℕ) (hn : 0 < n) (L : Length) (a β : ℝ)
    (hlevels : finiteLevels scalar (torusFormDomain n L a) kinetic) :
    canonicalHeat n L a β =
      ∑' k : ℕ, ENNReal.ofReal
        (Real.exp (-β * (minmax scalar (torusFormDomain n L a) kinetic k).toReal)) := by
  classical
  simp only [canonicalHeat, ite_eq_right (Nat.ne_of_gt hn), heatSum]
  apply tsum_congr
  intro k
  simp only [heatWeight, ite_eq_right (hlevels k).2, ite_eq_right (hlevels k).1]

theorem ThermalInsertionAssemblyStatement_holds :
    SFLean.Full.Normal.ThermalInsertionAssemblyStatement := by
  intro hdomain hold htrial henergy hdist hjensen hframe hbound hfree
    n hn L a β ha hβ hex hne
  have hne' := hdomain n L a ha hex hne
  have hlevels := (hold n hn L a ha hne).1
  have hpoint (k : ℕ) (p : Fin 3 → ℤ) :
      ENNReal.ofReal
          (Real.exp (-β * (minmax scalar (torusFormDomain n L a) kinetic k).toReal)) *
        ENNReal.ofReal (Real.exp (-β * ‖momentum L p‖ ^ 2)) *
        ENNReal.ofReal (Real.exp (-β * gradientCost n L a)) ≤
          ENNReal.ofReal (trialHeat n L a β k p) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    calc
      Real.exp (-β * (minmax scalar (torusFormDomain n L a) kinetic k).toReal) *
          Real.exp (-β * ‖momentum L p‖ ^ 2) *
          Real.exp (-β * gradientCost n L a) =
          Real.exp (-β * ((minmax scalar (torusFormDomain n L a) kinetic k).toReal +
            ‖momentum L p‖ ^ 2 + gradientCost n L a)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-β * kinetic (trialJet n L a k p)) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonpos_left (henergy n hn L a ha hex hne k p)
          (neg_nonpos.mpr hβ.le)
      _ ≤ trialHeat n L a β k p :=
        hjensen n L a β ha hβ hne' (trialJet n L a k p)
          (htrial n hn L a ha hex hne k p).1
          (htrial n hn L a ha hex hne k p).2.1
  -- Nonnegative infinite sums factor without a convergence premise.
  have hproduct :
      canonicalHeat n L a β * freeHeat L β *
        ENNReal.ofReal (Real.exp (-β * gradientCost n L a)) ≤
          ENNReal.ofReal ((distinguishedHeat n L a β).toReal / (1 - exclusion n L a)) := by
    calc
      _ = ∑' k : ℕ, ∑' p : Fin 3 → ℤ,
          ENNReal.ofReal
              (Real.exp (-β * (minmax scalar (torusFormDomain n L a) kinetic k).toReal)) *
            ENNReal.ofReal (Real.exp (-β * ‖momentum L p‖ ^ 2)) *
            ENNReal.ofReal (Real.exp (-β * gradientCost n L a)) := by
        rw [canonicalHeat_eq_tsum n hn L a β hlevels]
        simp only [freeHeat, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
      _ ≤ ∑' k, ∑' p : Fin 3 → ℤ, ENNReal.ofReal (trialHeat n L a β k p) :=
        ENNReal.tsum_le_tsum (fun k => ENNReal.tsum_le_tsum (hpoint k))
      _ ≤ _ := hframe hdomain hdist htrial hbound n hn L a β ha hβ hex hne
  -- Positive factors transfer the finite upper bound to the old heat sum.
  have hfreePos : 0 < freeHeat L β :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le
      (ENNReal.le_tsum (f := fun p : Fin 3 → ℤ =>
        ENNReal.ofReal (Real.exp (-β * ‖momentum L p‖ ^ 2))) 0)
  have hcostPos : 0 < ENNReal.ofReal (Real.exp (-β * gradientCost n L a)) :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hproductFinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hproduct
  have hpairFinite := (ENNReal.lt_top_of_mul_ne_top_left hproductFinite hcostPos.ne').ne
  have hcanonicalFinite := (ENNReal.lt_top_of_mul_ne_top_left hpairFinite hfreePos.ne').ne
  have hfinite : canonicalHeat n L a β * freeHeat L β *
      ENNReal.ofReal (Real.exp (-β * gradientCost n L a)) ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hcanonicalFinite (hfree L β hβ).1) ENNReal.ofReal_ne_top
  have hreal := (ENNReal.toReal_le_toReal hfinite ENNReal.ofReal_ne_top).mpr hproduct
  have hden : 0 ≤ 1 - exclusion n L a := sub_nonneg.mpr hex.le
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hden)] at hreal
  calc
    canonicalZ n L a β * (L.val ^ 3 / SFLean.Normal.lam β ^ 3) *
        Real.exp (-β * gradientCost n L a) ≤
        canonicalZ n L a β * (freeHeat L β).toReal *
          Real.exp (-β * gradientCost n L a) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hfree L β hβ).2 ENNReal.toReal_nonneg)
        (Real.exp_nonneg _)
    _ ≤ _ := hreal

end SFLean.Full.W.NIX019
