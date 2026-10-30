module

public import SFLean.W.RTW064.Tests
public import SFLean.W.RTW064.Weighted

@[expose] public section

noncomputable section
open SFLean.Full.Routes
open scoped BigOperators Classical

namespace SFLean.Full.W.RTW064

theorem winding_encounter_le {K : ℕ} (hK : 2 ≤ K) (R : ℕ) (ω η : WindingSeed K) :
    (encounter R (winding K ω) (winding K η) : ℝ) ≤
      3 * ∑ s ∈ Finset.range K,
        hardTest (R+1) (winding K η) (project K (windingBase K ω s)) := by
  rw [encounter_eq_sum]
  exact winding_weight_sum_le hK ω _ _ (hardTest_nonneg _ _)
    (hardTest_close R (winding K η))

theorem winding_softContact_le {K : ℕ} (hK : 2 ≤ K) (Rc : ℕ) (hRc : 1 ≤ Rc)
    (ω η : WindingSeed K) :
    softContact Rc (winding K ω) (winding K η) ≤
      3 * Real.exp (1/(Rc : ℝ)) * ∑ s ∈ Finset.range K,
        softTest Rc (winding K η) (project K (windingBase K ω s)) := by
  calc
    _ ≤ ((winding K ω).map (softTest Rc (winding K η))).sum := softContact_le_sum Rc hRc _ _
    _ ≤ 3 * ∑ s ∈ Finset.range K, Real.exp (1/(Rc : ℝ)) *
        softTest Rc (winding K η) (project K (windingBase K ω s)) := by
      apply winding_weight_sum_le hK ω (softTest Rc (winding K η))
        (fun b => Real.exp (1/(Rc : ℝ)) * softTest Rc (winding K η) b)
      · intro b
        exact mul_nonneg (Real.exp_pos _).le (softTest_nonneg _ _ _)
      · exact softTest_close Rc hRc (winding K η)
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem WindingTestDominanceStatement_holds :
    SFLean.Full.Routes.WindingTestDominanceStatement := by
  intro R Rc hRc
  let dH : ℝ := 6 * (2*(R : ℝ)+3)
  let dS : ℝ := 12 * ((Rc : ℝ)+1)
  let E : ℝ := Real.exp (1/(Rc : ℝ))
  let A : ℝ := 3*dH + 3*E*dS
  have hdH : 0 < dH := by dsimp [dH]; positivity
  have hdS : 0 < dS := by dsimp [dS]; positivity
  have hE : 0 < E := Real.exp_pos _
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro K hK z
  let h : ℕ → ℝ := fun t =>
    hardTest (R+1) (winding K z.2) (project K (windingBase K z.1 t))
  let s : ℕ → ℝ := fun t =>
    softTest Rc (winding K z.2) (project K (windingBase K z.1 t))
  let H : ℝ := ∑ u ∈ Finset.range (K/2+1), ∑ t ∈ ({u,K-u} : Finset ℕ), h t
  let S : ℝ := ∑ u ∈ Finset.range (K/2+1), ∑ t ∈ ({u,K-u} : Finset ℕ), s t
  have hh : ∀ t, 0 ≤ h t := fun _ => hardTest_nonneg _ _ _
  have hs : ∀ t, 0 ≤ s t := fun _ => softTest_nonneg _ _ _
  have hH : 0 ≤ H := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun t _ => hh t))
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun t _ => hs t))
  have hj : (encounter R (winding K z.1) (winding K z.2) : ℝ) ≤ 3*H := by
    exact (winding_encounter_le (by omega) R z.1 z.2).trans
      (mul_le_mul_of_nonneg_left (sum_le_folded K h hh) (by norm_num))
  have hc : softContact Rc (winding K z.1) (winding K z.2) ≤ 3*E*S := by
    exact (winding_softContact_le (by omega) Rc hRc z.1 z.2).trans
      (mul_le_mul_of_nonneg_left (sum_le_folded K s hs) (by positivity))
  have hnH : (∑ u ∈ Finset.range ((windingTests K R Rc).horizon+1),
      (windingTests K R Rc).hard u z) = H/dH := by
    exact (Finset.sum_div _ _ _).symm
  have hnS : (∑ u ∈ Finset.range ((windingTests K R Rc).horizon+1),
      (windingTests K R Rc).soft u z) = S/dS := by
    exact (Finset.sum_div _ _ _).symm
  constructor
  · rw [hnH]
    calc
      _ ≤ 3*H := hj
      _ = (3*dH)*(H/dH) := by field_simp
      _ ≤ A*(H/dH) := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (div_nonneg hH hdH.le)
  · rw [hnS]
    calc
      _ ≤ 3*E*S := hc
      _ = (3*E*dS)*(S/dS) := by field_simp
      _ ≤ A*(S/dS) := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (div_nonneg hS hdS.le)

end SFLean.Full.W.RTW064
