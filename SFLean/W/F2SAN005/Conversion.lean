module

public import SFLean.W.F2SAN005.Algebra

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical Set MeasureTheory
open scoped BigOperators ENNReal

namespace SFLean.Full.W.F2SAN005

open SFLean.Full.Defs.Paths (R3 Time)
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Thermal.Slab
open SFLean.Full.Fix2.SAND

def colorTermENN (P : PathJob) (σ : Assignment P.q.N (P.nstar + 1))
    (x y : Configuration R3 P.q.N) : ℝ≥0∞ :=
  if x ∈ colorAllowed P.geometry σ ∧ y ∈ colorAllowed P.geometry σ then
    ENNReal.ofReal (colorAmplitude P.geometry σ x * colorAmplitude P.geometry σ y) *
      P.sectorENN (delta P.q) σ x y
  else 0

def coloredENN (P : PathJob) (x y : Configuration R3 P.q.N) : ℝ≥0∞ :=
  ∑ σ, colorTermENN P σ x y

theorem colorTermENN_ne_top (P : PathJob) (σ : Assignment P.q.N (P.nstar + 1))
    (x y : Configuration R3 P.q.N) (hfinite : P.sectorENN (delta P.q) σ x y ≠ ⊤) :
    colorTermENN P σ x y ≠ ⊤ := by
  unfold colorTermENN
  split_ifs
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite
  · exact ENNReal.zero_ne_top

theorem coloredENN_ne_top (P : PathJob) (x y : Configuration R3 P.q.N)
    (hfinite : ∀ σ, P.sectorENN (delta P.q) σ x y ≠ ⊤) :
    coloredENN P x y ≠ ⊤ := by
  exact ENNReal.sum_ne_top.mpr (fun σ _ => colorTermENN_ne_top P σ x y (hfinite σ))

theorem coloredENN_toReal (P : PathJob) (x y : Configuration R3 P.q.N)
    (hfinite : ∀ σ, P.sectorENN (delta P.q) σ x y ≠ ⊤) :
    (coloredENN P x y).toReal = P.colored x y := by
  rw [coloredENN, ENNReal.toReal_sum
    (fun σ _ => colorTermENN_ne_top P σ x y (hfinite σ))]
  unfold PathJob.colored expandedColorKernel
  apply Finset.sum_congr rfl
  intro σ _
  unfold colorTermENN
  split_ifs
  · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (mul_nonneg (colorAmplitude_nonneg P σ x) (colorAmplitude_nonneg P σ y))]
    rfl
  · rfl

theorem real_domination_of_enn (P : PathJob) (x y : Configuration R3 P.q.N)
    (hfinite : ∀ σ, P.sectorENN (delta P.q) σ x y ≠ ⊤)
    (hbound : P.testedENN x y ≤ coloredENN P x y) :
    P.tested x y ≤ P.colored x y := by
  rw [← coloredENN_toReal P x y hfinite]
  exact ENNReal.toReal_mono (coloredENN_ne_top P x y hfinite) hbound

theorem labelled_domination_of_enn (P : PathJob) (hfinite : P.KernelFinite)
    (hbound : ∀ᵐ xy ∂P.law.prod P.law, P.testedENN xy.1 xy.2 ≤ coloredENN P xy.1 xy.2) :
    LabelledDominationStatement P.law P.tested P.colored := by
  have hsector : ∀ᵐ xy ∂P.law.prod P.law,
      ∀ σ, P.sectorENN (delta P.q) σ xy.1 xy.2 ≠ ⊤ :=
    (ae_all_iff).mpr hfinite.2.2
  filter_upwards [hsector, hbound] with xy hf hb
  exact real_domination_of_enn P xy.1 xy.2 hf hb

theorem amplitude_gap_cancellation (P : PathJob) (hP : P.Valid)
    (σ : Assignment P.q.N (P.nstar + 1)) (x y : Configuration R3 P.q.N) :
    colorAmplitude P.geometry σ x * colorAmplitude P.geometry σ y *
        Real.exp (-delta P.q * sectorGap P.geometry σ) =
      ∏ i, match σ i with
        | none => (1 : ℝ)
        | some n => ell P.constants P.q P.event P.lam n *
            P.geometry.cutoff n (x i) * P.geometry.cutoff n (y i) := by
  rw [colorAmplitude, colorAmplitude, sectorGap, Finset.mul_sum, Real.exp_sum,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases hσ : σ i with
  | none => simp
  | some n =>
    simp only
    have hs := Real.mul_self_sqrt (geometry_weight_nonneg P hP n)
    calc
      _ = (Real.sqrt (P.geometry.weight n) * Real.sqrt (P.geometry.weight n)) *
          Real.exp (-delta P.q * P.geometry.gap n) *
          P.geometry.cutoff n (x i) * P.geometry.cutoff n (y i) := by ring
      _ = _ := by rw [hs, pathColorCoefficientCancellation P (valid_delta_pos P hP)]

def sectorBridgeMass (P : PathJob) (σ : Assignment P.q.N (P.nstar + 1))
    (x y : Configuration R3 P.q.N) : ℝ≥0∞ :=
  (Measure.pi (fun i : Fin P.q.N => freeBridge P.q.geometry 1
    (kineticCoefficient 3 σ i * delta P.q) (fun _ => x i) (fun _ => y i)))
    {w | ∀ u : Time, (fun i => canonical P.q.geometry (w i u 0)) ∈ colorAllowed P.geometry σ}

theorem colorTermENN_cancellation (P : PathJob) (hP : P.Valid)
    (σ : Assignment P.q.N (P.nstar + 1)) (x y : Configuration R3 P.q.N) :
    colorTermENN P σ x y =
      if x ∈ colorAllowed P.geometry σ ∧ y ∈ colorAllowed P.geometry σ then
        ENNReal.ofReal (∏ i, match σ i with
          | none => (1 : ℝ)
          | some n => ell P.constants P.q P.event P.lam n *
              P.geometry.cutoff n (x i) * P.geometry.cutoff n (y i)) *
          sectorBridgeMass P σ x y
      else 0 := by
  unfold colorTermENN
  split_ifs
  · rw [PathJob.sectorENN, ← mul_assoc, ← ENNReal.ofReal_mul
      (mul_nonneg (colorAmplitude_nonneg P σ x) (colorAmplitude_nonneg P σ y)),
      amplitude_gap_cancellation P hP]
    rfl
  · rfl

end SFLean.Full.W.F2SAN005
