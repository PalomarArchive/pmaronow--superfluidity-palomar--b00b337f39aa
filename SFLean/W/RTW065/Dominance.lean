module

public import SFLean.W.RTW065.Weights
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
open scoped BigOperators Classical
namespace SFLean.Full.W.RTW065
open SFLean.Full.Routes

theorem folded_sum (n : ℕ) (f : ℕ → ℝ) :
    (∑ u ∈ Finset.range (n/2+1), ∑ s ∈ ({u,n-u} : Finset ℕ), f s) =
      ∑ s ∈ Finset.range (n+1), f s := by
  have hdis : (Finset.range (n/2+1) : Set ℕ).PairwiseDisjoint
      (fun u => ({u,n-u} : Finset ℕ)) := by
    intro u hu v hv huv
    simp only [Finset.mem_coe, Finset.mem_range] at hu hv
    apply Finset.disjoint_left.mpr
    intro s hs ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
    omega
  have hcover : (Finset.range (n/2+1)).biUnion (fun u => ({u,n-u} : Finset ℕ)) =
      Finset.range (n+1) := by
    ext s
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨u,hu,hs⟩
      omega
    · intro hs
      by_cases h : s ≤ n/2
      · exact ⟨s,by omega,Or.inl rfl⟩
      · exact ⟨n-s,by omega,Or.inr (by omega)⟩
  rw [← Finset.sum_biUnion hdis, hcover]

theorem normalized_folded_sum (n : ℕ) (f : Fin 4 → ℕ → ℝ) (D : ℝ) :
    (∑ u ∈ Finset.range (n/2+1), (∑ b : Fin 4, ∑ s ∈ ({u,n-u} : Finset ℕ), f b s) / D) =
      (∑ b : Fin 4, ∑ s ∈ Finset.range (n+1), f b s) / D := by
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro b hb
  exact folded_sum n (f b)

theorem normalize_bound (J W D C A : ℝ) (hW : 0 ≤ W) (hD : 0 < D)
    (hJ : J ≤ C*W) (hA : C*D ≤ A) : J ≤ A*(W/D) := by
  calc
    J ≤ C*W := hJ
    _ = (C*D)*(W/D) := by field_simp
    _ ≤ A*(W/D) := mul_le_mul_of_nonneg_right hA (div_nonneg hW hD.le)

theorem AreaTestDominanceStatement_holds : SFLean.Full.Routes.AreaTestDominanceStatement := by
  intro R Rc _hRc
  let Dh : ℝ := 80*(2*(R:ℝ)+7)
  let Ds : ℝ := 160*((Rc:ℝ)+1)
  let E : ℝ := Real.exp (3/(Rc:ℝ))
  have hDh : 0 < Dh := by dsimp [Dh]; positivity
  have hDs : 0 < Ds := by dsimp [Ds]; positivity
  have hE : 0 < E := Real.exp_pos _
  refine ⟨10*Dh+(10*E)*Ds, by positivity, ?_⟩
  intro H _hH x z
  let Q := polygon H x z.2
  let fh : Fin 4 → ℕ → ℝ := fun b s =>
    hardTest (R+3) Q (translate (areaRoot H x z.1) (areaBase H z.1 b s))
  let fs : Fin 4 → ℕ → ℝ := fun b s =>
    softTest Rc Q (translate (areaRoot H x z.1) (areaBase H z.1 b s))
  have hh : (encounter R (polygon H x z.1) Q : ℝ) ≤
      10 * ∑ b : Fin 4, ∑ s ∈ Finset.range (H/64+1), fh b s := by
    rw [encounter_eq_tests]
    exact polygon_weight_bound H x z.1 (hardTest R Q) (hardTest (R+3) Q)
      (hardTest_nonneg (R+3) Q) (hardTest_near R Q)
  have hs : softContact Rc (polygon H x z.1) Q ≤
      (10*E) * ∑ b : Fin 4, ∑ s ∈ Finset.range (H/64+1), fs b s := by
    calc
      _ ≤ ((polygon H x z.1).map (softTest Rc Q)).sum := softContact_le_tests _ _ _
      _ ≤ 10 * ∑ b : Fin 4, ∑ s ∈ Finset.range (H/64+1), E * fs b s :=
        polygon_weight_bound H x z.1 (softTest Rc Q) (fun a => E * softTest Rc Q a)
          (fun a => mul_nonneg hE.le (softTest_nonneg Rc Q a)) (softTest_near Rc Q)
      _ = _ := by simp_rw [← Finset.mul_sum]; ring
  have hfh : 0 ≤ ∑ b : Fin 4, ∑ s ∈ Finset.range (H/64+1), fh b s :=
    Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun s _ => hardTest_nonneg _ _ _
  have hfs : 0 ≤ ∑ b : Fin 4, ∑ s ∈ Finset.range (H/64+1), fs b s :=
    Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun s _ => softTest_nonneg _ _ _
  constructor
  · change (encounter R (polygon H x z.1) Q : ℝ) ≤ (10*Dh+(10*E)*Ds) *
      ∑ u ∈ Finset.range ((H/64)/2+1), (∑ b : Fin 4, ∑ s ∈ ({u,H/64-u} : Finset ℕ), fh b s) / Dh
    rw [normalized_folded_sum]
    exact normalize_bound _ _ Dh 10 _ hfh hDh hh (le_add_of_nonneg_right (by positivity))
  · change softContact Rc (polygon H x z.1) Q ≤ (10*Dh+(10*E)*Ds) *
      ∑ u ∈ Finset.range ((H/64)/2+1), (∑ b : Fin 4, ∑ s ∈ ({u,H/64-u} : Finset ℕ), fs b s) / Ds
    rw [normalized_folded_sum]
    exact normalize_bound _ _ Ds (10*E) _ hfs hDs hs (le_add_of_nonneg_left (by positivity))

end SFLean.Full.W.RTW065
