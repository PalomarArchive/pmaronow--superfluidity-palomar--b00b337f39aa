module

public import SFLean.W.RTW067.Averaging

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTW067
open SFLean.Full.Routes

theorem hardTest_root_sum (Rc D M : ℕ) (hRc : 1 ≤ Rc) (a : Fin 3 → ℤ) (P : List Vertex) :
    (∑ r : Fin 3 → Fin M, hardTest D P (ofInt fun i => a i + (r i).val)) ≤
      P.length * (Real.exp ((D:ℝ)/Rc) * (lineMass Rc)^3) := by
  calc
    _ ≤ ∑ r : Fin 3 → Fin M,
        Real.exp ((D:ℝ)/Rc) * softTest Rc P (ofInt fun i => a i + (r i).val) := by
      exact Finset.sum_le_sum (fun r _ => hardTest_le_softTest Rc D hRc P _)
    _ = Real.exp ((D:ℝ)/Rc) * ∑ r : Fin 3 → Fin M,
        softTest Rc P (ofInt fun i => a i + (r i).val) := by rw [Finset.mul_sum]
    _ ≤ Real.exp ((D:ℝ)/Rc) * (P.length * (lineMass Rc)^3) :=
      mul_le_mul_of_nonneg_left (softTest_root_sum Rc M hRc a P) (Real.exp_pos _).le
    _ = _ := by ring

theorem normalized_raw_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (C D : ℝ) (hf : Integrable f μ) (hf0 : ∀ z, 0 ≤ f z)
    (hC : (∫ z, f z ∂μ) ≤ C) (hD : 1 ≤ D) :
    Integrable (fun z => f z / D) μ ∧ (∫ z, f z / D ∂μ) ≤ C := by
  refine ⟨hf.div_const D, ?_⟩
  rw [integral_div]
  exact (div_le_self (integral_nonneg hf0) hD).trans hC

theorem area_hard_sum_eq (H R Rc : ℕ) (x : Vertex) (z : AreaSeed H × AreaSeed H) :
    (∑ u ∈ Finset.range ((areaTests H R Rc x).horizon+1), (areaTests H R Rc x).hard u z) =
      rawArea H x (hardTest (R+3)) z / (80*(2*(R:ℝ)+7)) := by
  simp only [areaTests, rawArea, Finset.sum_div]

theorem area_soft_sum_eq (H R Rc : ℕ) (x : Vertex) (z : AreaSeed H × AreaSeed H) :
    (∑ u ∈ Finset.range ((areaTests H R Rc x).horizon+1), (areaTests H R Rc x).soft u z) =
      rawArea H x (softTest Rc) z / (160*((Rc:ℝ)+1)) := by
  simp only [areaTests, rawArea, Finset.sum_div]

theorem AreaRootMeanStatement_holds : SFLean.Full.Routes.AreaRootMeanStatement := by
  intro R Rc hRc
  let A : ℝ := (Real.exp (((R+3:ℕ):ℝ)/Rc)+1) * (lineMass Rc)^3
  have hL : 0 ≤ (lineMass Rc)^3 := pow_nonneg (lineMass_nonneg Rc) _
  have hA : 0 ≤ A := mul_nonneg (by positivity) hL
  have hsA : (lineMass Rc)^3 ≤ A := by
    dsimp [A]
    nlinarith [Real.exp_pos (((R+3:ℕ):ℝ)/Rc)]
  have hhA : Real.exp (((R+3:ℕ):ℝ)/Rc) * (lineMass Rc)^3 ≤ A := by
    dsimp [A]
    nlinarith
  refine ⟨2744*A, mul_nonneg (by norm_num) hA, ?_⟩
  intro H hH x
  have hh0 := hardTest_nonneg (R+3)
  have hh1 := hardTest_le_length (R+3)
  have hs0 : ∀ P y, 0 ≤ softTest Rc P y := fun P y => (softTest_bounds Rc P y).1
  have hs1 : ∀ P y, softTest Rc P y ≤ P.length := fun P y => (softTest_bounds Rc P y).2
  have hhi := integrable_rawArea H x (hardTest (R+3)) hh0 hh1
  have hsi := integrable_rawArea H x (softTest Rc) hs0 hs1
  have hhm := integral_rawArea_bound H hH x (hardTest (R+3)) A hA hh0 hh1 (fun P a =>
    (hardTest_root_sum Rc (R+3) (rootWidth H) hRc a P).trans
      (mul_le_mul_of_nonneg_left hhA (Nat.cast_nonneg _)))
  have hsm := integral_rawArea_bound H hH x (softTest Rc) A hA hs0 hs1 (fun P a =>
    (softTest_root_sum Rc (rootWidth H) hRc a P).trans
      (mul_le_mul_of_nonneg_left hsA (Nat.cast_nonneg _)))
  have hd : (1:ℝ) ≤ 80*(2*(R:ℝ)+7) := by nlinarith [Nat.cast_nonneg (α := ℝ) R]
  have hds : (1:ℝ) ≤ 160*((Rc:ℝ)+1) := by nlinarith [Nat.cast_nonneg (α := ℝ) Rc]
  have hh := normalized_raw_bound _ _ _ _ hhi (rawArea_nonneg H x _ hh0) hhm hd
  have hs := normalized_raw_bound _ _ _ _ hsi (rawArea_nonneg H x _ hs0) hsm hds
  unfold testFirst
  simp_rw [area_hard_sum_eq, area_soft_sum_eq]
  exact ⟨hh.1, hs.1, hh.2, hs.2⟩

end SFLean.Full.W.RTW067
