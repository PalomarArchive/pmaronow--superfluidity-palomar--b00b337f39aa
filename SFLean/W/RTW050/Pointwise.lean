module

public import SFLean.W.RTW050.Scalar
public import SFLean.W.RTW050.LevelWeights
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section
open scoped BigOperators Classical
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW050

theorem hardTest_sum {K : ℕ} (P : List (Cell K)) (r : ℕ) (x : Cell K) :
    hardTest r P x = (P.map fun y => if dist x y ≤ r then (1 : ℝ) else 0).sum := by
  induction P with
  | nil => simp [hardTest]
  | cons y P ih =>
    by_cases h : dist x y ≤ r <;> simp [hardTest, List.filter_cons, h, ← ih, add_comm]

theorem winding_hard_bound {K : ℕ} [NeZero K] (ω : WindingSeed K) (r : ℕ) (x : Cell K) :
    0 ≤ hardTest r (winding K ω) x ∧ hardTest r (winding K ω) x ≤ 3*(2*(r : ℝ)+1) := by
  constructor
  · unfold hardTest
    positivity
  · rw [hardTest_sum]
    calc
      _ ≤ ((winding K ω).map fun y =>
        if cyclic (x.coord 0) (y.coord 0) ≤ r then (1 : ℝ) else 0).sum := by
          apply List.sum_le_sum
          intro y _
          by_cases h : dist x y ≤ r
          · simp [h, (cyclic_le_dist x y 0).trans h]
          · simp only [h, ite_false]
            split_ifs <;> norm_num
      _ ≤ 3 * ∑ s : Fin K, if cyclic (x.coord 0) (s.val : ZMod K) ≤ r then (1 : ℝ) else 0 :=
        winding_level_weight K ω (fun t => if cyclic (x.coord 0) t ≤ r then (1 : ℝ) else 0)
          (fun _ => by split_ifs <;> norm_num)
      _ ≤ 3*(2*(r : ℝ)+1) := by gcongr; exact scalar_hard_sum (x.coord 0) r

theorem winding_soft_bound {K : ℕ} [NeZero K] (ω : WindingSeed K) (Rc : ℕ)
    (hRc : 1 ≤ Rc) (x : Cell K) :
    0 ≤ softTest Rc (winding K ω) x ∧
      softTest Rc (winding K ω) x ≤ 6*((Rc : ℝ)+1) := by
  have hc : 0 < (Rc : ℝ) := by exact_mod_cast (show 0 < Rc by omega)
  constructor
  · unfold softTest
    apply List.sum_nonneg
    intro a ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
    exact (Real.exp_pos _).le
  · unfold softTest
    calc
      _ ≤ ((winding K ω).map fun y =>
        Real.exp (-(cyclic (x.coord 0) (y.coord 0) : ℝ)/Rc)).sum := by
          apply List.sum_le_sum
          intro y _
          apply Real.exp_le_exp.mpr
          apply div_le_div_of_nonneg_right _ hc.le
          exact neg_le_neg (by exact_mod_cast cyclic_le_dist x y 0)
      _ ≤ 3 * ∑ s : Fin K, Real.exp (-(cyclic (x.coord 0) (s.val : ZMod K) : ℝ)/Rc) :=
        winding_level_weight K ω
          (fun t => Real.exp (-(cyclic (x.coord 0) t : ℝ)/Rc))
          (fun _ => (Real.exp_pos _).le)
      _ ≤ 3 * (2*((Rc : ℝ)+1)) := by gcongr; exact scalar_soft_sum (x.coord 0) Rc hRc
      _ = 6*((Rc : ℝ)+1) := by ring

def transverseCell {K : ℕ} (t : ZMod K) (w : Fin 2 → Fin K) : Cell K :=
  ⟨![t, (w 0).val, (w 1).val]⟩

theorem transverse_succ {K : ℕ} (t : ZMod K) (w : Fin 2 → Fin K) (i : Fin 2) :
    (transverseCell t w).coord i.succ = ((w i).val : ZMod K) := by
  fin_cases i <;> rfl

theorem transverse_ball_sum {K : ℕ} [NeZero K] (t : ZMod K) (y : Cell K) (r : ℕ) :
    (∑ w : Fin 2 → Fin K, if dist (transverseCell t w) y ≤ r then (1 : ℝ) else 0) ≤
      if cyclic t (y.coord 0) ≤ r then (2*(r : ℝ)+1)^2 else 0 := by
  by_cases h₀ : cyclic t (y.coord 0) ≤ r
  · rw [if_pos h₀]
    let F := Finset.univ.filter fun w : Fin 2 → Fin K => dist (transverseCell t w) y ≤ r
    let cube := Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(r : ℤ)) (r : ℤ)
    have hcube : cube.card = (2*r+1)^2 := by
      dsimp [cube]
      rw [Fintype.card_piFinset_const, Int.card_Icc]
      have he : ((r : ℤ)+1 - -(r : ℤ)).toNat = 2*r+1 := by omega
      rw [he]
    have hcard : F.card ≤ (2*r+1)^2 := by
      rw [← hcube]
      apply Finset.card_le_card_of_injOn
        (fun w : Fin 2 → Fin K => fun i : Fin 2 =>
          (((w i).val : ZMod K)-y.coord i.succ).valMinAbs)
      · intro w hw
        apply Fintype.mem_piFinset.mpr
        intro i
        have hi := (cyclic_le_dist (transverseCell t w) y i.succ).trans
          ((Finset.mem_filter.mp hw).2)
        have ha : (((w i).val : ZMod K)-y.coord i.succ).valMinAbs.natAbs ≤ r := by
          simpa only [cyclic, transverse_succ] using hi
        exact Finset.mem_Icc.mpr (by dsimp only; omega)
      · intro w _ v _ he
        funext i
        apply residue_injective
        exact sub_left_injective (ZMod.injective_valMinAbs (congrFun he i))
    calc
      _ = (F.card : ℝ) := by simp [F]
      _ ≤ (2*(r : ℝ)+1)^2 := by exact_mod_cast hcard
  · rw [if_neg h₀]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro w _
    apply if_neg
    intro hw
    apply h₀
    exact (cyclic_le_dist (transverseCell t w) y 0).trans hw

theorem list_fin_sum {A B : Type*} (L : List A) (S : Finset B) (f : A → B → ℝ) :
    (∑ b ∈ S, (L.map fun a => f a b).sum) =
      (L.map fun a => ∑ b ∈ S, f a b).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Finset.sum_add_distrib, ih]

theorem winding_transverse_bound {K : ℕ} [NeZero K] (ω : WindingSeed K)
    (r : ℕ) (t : ZMod K) :
    (∑ w : Fin 2 → Fin K, hardTest r (winding K ω) (transverseCell t w)) ≤
      3*(2*(r : ℝ)+1)^3 := by
  simp_rw [hardTest_sum]
  rw [list_fin_sum]
  let B : ℝ := (2*(r : ℝ)+1)^2
  have hsum : (∑ s : Fin K, if cyclic t (s.val : ZMod K) ≤ r then B else 0) =
      B * ∑ s : Fin K, if cyclic t (s.val : ZMod K) ≤ r then (1 : ℝ) else 0 := by
    simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
  calc
    _ ≤ ((winding K ω).map fun y => if cyclic t (y.coord 0) ≤ r then B else 0).sum :=
      List.sum_le_sum (fun y _ => transverse_ball_sum t y r)
    _ ≤ 3 * ∑ s : Fin K, if cyclic t (s.val : ZMod K) ≤ r then B else 0 :=
      winding_level_weight K ω (fun a => if cyclic t a ≤ r then B else 0)
        (fun _ => by
          split_ifs
          · exact sq_nonneg _
          · exact le_rfl)
    _ = 3 * B * ∑ s : Fin K, if cyclic t (s.val : ZMod K) ≤ r then (1 : ℝ) else 0 := by
      rw [hsum]
      ring
    _ ≤ 3 * B * (2*(r : ℝ)+1) := by
      apply mul_le_mul_of_nonneg_left (scalar_hard_sum t r)
      dsimp [B]
      positivity
    _ = 3*(2*(r : ℝ)+1)^3 := by ring

theorem WindingPointwiseTestsStatement_holds :
    SFLean.Full.Routes.WindingPointwiseTestsStatement := by
  intro R Rc K hRc hK ω
  letI : NeZero K := ⟨by omega⟩
  constructor
  · constructor
    · intro z
      exact winding_hard_bound ω (R+1) z
    · intro z
      simpa only [show (2 : ℝ)*3 = 6 by norm_num] using winding_soft_bound ω Rc hRc z
  · intro t
    change (∑ w : Fin 2 → Fin K,
      hardTest (R+1) (winding K ω) (transverseCell t w)) ≤ _
    convert winding_transverse_bound ω (R+1) t using 1 <;> push_cast <;> ring

end SFLean.Full.W.RTW050
