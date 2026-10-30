module

public import SFLean.W.RESID01.Levels
public import SFLean.W.RESID01.FiniteGrand

@[expose] public section

noncomputable section
open Classical
open scoped BigOperators

namespace SFLean.Full.W.RESID01
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID01

def modeWeight {g : Geometry} {O : Set Point} {a : ℝ} (T : ℝ)
    (k : Mode g O a) : ℝ :=
  Real.exp (-1 - (oneParticleLevel g O a k.val).toReal / T)

theorem modeWeight_nonneg {g : Geometry} {O : Set Point} {a T : ℝ}
    (_hT : 0 < T) (k : Mode g O a) : 0 ≤ modeWeight T k := Real.exp_nonneg _

theorem modeWeight_lt_one {g : Geometry} (hg : geometryValid g)
    {O : Set Point} {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T)
    (k : Mode g O a) : modeWeight T k < 1 := by
  apply Real.exp_lt_one_iff.mpr
  have hn := div_nonneg (modeEnergy_nonneg hg ha k) hT.le
  linarith

theorem finite_mode_heat_bound {g : Geometry} {O : Set Point} {a T : ℝ}
    (_hT : 0 < T) (hfinite : idealHeatSum g O a T ≠ ⊤) (R : Finset (Mode g O a)) :
    (∑ k ∈ R, Real.exp (-(oneParticleLevel g O a k.val).toReal / T)) ≤
      (idealHeatSum g O a T).toReal := by
  have he (k : Mode g O a) :
      (heatWeight T (oneParticleLevel g O a k.val)).toReal =
        Real.exp (-(oneParticleLevel g O a k.val).toReal / T) := by
    simp only [heatWeight, ite_eq_right k.property.1, ite_eq_right k.property.2,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hs : Summable (fun k : ℕ => (heatWeight T (oneParticleLevel g O a k)).toReal) :=
    ENNReal.summable_toReal hfinite
  have hsum := hs.sum_le_tsum (R.image Subtype.val) (fun _ _ => ENNReal.toReal_nonneg)
  rw [Finset.sum_image (f := fun k : ℕ => (heatWeight T (oneParticleLevel g O a k)).toReal)
    (fun _ _ _ _ h => Subtype.ext h)] at hsum
  simp_rw [he] at hsum
  change _ ≤ (∑' k, heatWeight T (oneParticleLevel g O a k)).toReal
  rw [ENNReal.tsum_toReal_eq (f := fun k => heatWeight T (oneParticleLevel g O a k))
    (fun k => ne_top_of_le_ne_top hfinite
      (ENNReal.le_tsum (f := fun k => heatWeight T (oneParticleLevel g O a k)) k))]
  exact hsum

theorem mode_moment_bound {g : Geometry} {O : Set Point} {a T : ℝ}
    (hT : 0 < T)
    (hfinite : ∀ m : ℕ, idealHeatSum g O a (T / (m + 1 : ℝ)) ≠ ⊤)
    (R : Finset (Mode g O a)) (m : ℕ) :
    (∑ k ∈ R, modeWeight T k ^ (m + 1) / (m + 1 : ℝ)) ≤
      idealGrandTerm g O a T m := by
  have he (k : Mode g O a) :
      modeWeight T k ^ (m + 1) / (m + 1 : ℝ) =
        (Real.exp (-(m + 1 : ℝ)) / (m + 1 : ℝ)) *
          Real.exp (-(oneParticleLevel g O a k.val).toReal / (T / (m + 1 : ℝ))) := by
    rw [modeWeight, ← Real.exp_nat_mul, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (finite_mode_heat_bound (div_pos hT (by positivity)) (hfinite m) R) (by positivity)

theorem occupationWeight_modeWeight {g : Geometry} {O : Set Point} {a T : ℝ}
    {j : ℕ} (_hT : 0 < T) (n : Occupation g O a j) :
    occupationWeight (modeWeight T) n.val =
      Real.exp (-(j : ℝ) - occupationEnergy n / T) := by
  unfold occupationWeight Finsupp.prod modeWeight
  simp_rw [← Real.exp_nat_mul]
  rw [← Real.exp_sum]
  congr 1
  simp only [mul_sub, mul_neg_one, ← mul_div_assoc]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div]
  have hcard : (∑ k ∈ n.val.support, (n.val k : ℝ)) = (j : ℝ) := by
    exact_mod_cast n.property
  rw [hcard]
  rfl

theorem canonical_heat_bound {g : Geometry} (hg : geometryValid g)
    {O : Set Point} {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T) (j : ℕ)
    (hfinite : ∀ m : ℕ, idealHeatSum g O a (T / (m + 1 : ℝ)) ≠ ⊤)
    (hsum : Summable (idealGrandTerm g O a T)) :
    Summable (fun n : Occupation g O a j => Real.exp (-occupationEnergy n / T)) ∧
      (∑' n : Occupation g O a j, Real.exp (-occupationEnergy n / T)) ≤
        Real.exp ((j : ℝ) + ∑' m, idealGrandTerm g O a T m) := by
  have hgrand := occupation_grand_bound (modeWeight (g := g) (O := O) (a := a) T)
    (modeWeight_nonneg hT) (modeWeight_lt_one hg ha hT) _ hsum (mode_moment_bound hT hfinite)
  have he (n : Occupation g O a j) : Real.exp (-occupationEnergy n / T) =
      Real.exp (j : ℝ) * occupationWeight (modeWeight T) n.val := by
    rw [occupationWeight_modeWeight hT, ← Real.exp_add]
    congr 1
    ring
  have hbound (s : Finset (Occupation g O a j)) :
      (∑ n ∈ s, Real.exp (-occupationEnergy n / T)) ≤
        Real.exp ((j : ℝ) + ∑' m, idealGrandTerm g O a T m) := by
    have hs := hgrand.1.sum_le_tsum (s.image Subtype.val)
      (fun n _ => occupationWeight_nonneg _ (modeWeight_nonneg hT) n)
    rw [Finset.sum_image
      (f := occupationWeight (modeWeight (g := g) (O := O) (a := a) T))
      (fun _ _ _ _ h => Subtype.ext h)] at hs
    calc
      ∑ n ∈ s, Real.exp (-occupationEnergy n / T) =
          Real.exp (j : ℝ) * ∑ n ∈ s, occupationWeight (modeWeight T) n.val := by
        simp_rw [he]
        exact (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (j : ℝ) * ∑' n, occupationWeight (modeWeight T) n :=
        mul_le_mul_of_nonneg_left hs (Real.exp_nonneg _)
      _ ≤ Real.exp (j : ℝ) * Real.exp (∑' m, idealGrandTerm g O a T m) :=
        mul_le_mul_of_nonneg_left hgrand.2 (Real.exp_nonneg _)
      _ = _ := (Real.exp_add _ _).symm
  exact ⟨summable_of_sum_le (fun _ => Real.exp_nonneg _) hbound,
    Real.tsum_le_of_sum_le (fun _ => Real.exp_nonneg _) hbound⟩

end SFLean.Full.W.RESID01
