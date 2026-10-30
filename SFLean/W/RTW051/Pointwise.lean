module

public import SFLean.W.RTW051.Levels
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

noncomputable section
open scoped BigOperators Classical

namespace SFLean.Full.W.RTW051

open SFLean.Full.Routes

theorem intCoord_le_dist (x y : Vertex) (i : Fin 3) :
    (intCoord x i - intCoord y i).natAbs ≤ dist x y := by
  exact Finset.le_sup (f := coordDist x y) (Finset.mem_univ i)

theorem dist_le_iff (x y : Vertex) (r : ℕ) :
    dist x y ≤ r ↔ ∀ i, (intCoord x i - intCoord y i).natAbs ≤ r := by
  simp [SFLean.Full.Routes.dist, Finset.sup_le_iff, coordDist, intCoord]
  rfl

theorem intBand_mem (t k : ℤ) (r : ℕ) :
    k ∈ Finset.Icc (t-r) (t+r) ↔ (t-k).natAbs ≤ r := by
  simp only [Finset.mem_Icc]
  omega

theorem intBand_card (t : ℤ) (r : ℕ) :
    (Finset.Icc (t-r) (t+r)).card = 2*r+1 := by
  rw [Int.card_Icc]
  omega

theorem natAbs_sub_symm (a b : ℤ) : (a-b).natAbs = (b-a).natAbs := by
  rw [← Int.natAbs_neg (a-b), neg_sub]

theorem finite_indicator {A : Type*} [DecidableEq A] (s : Finset A) :
    Summable (fun k => if k ∈ s then (1 : ℝ) else 0) ∧
    (∑' k, if k ∈ s then (1 : ℝ) else 0) = s.card := by
  constructor
  · exact summable_of_ne_finset_zero (s := s) (fun k hk => ite_eq_right hk)
  · rw [tsum_eq_sum (s := s) (fun k hk => ite_eq_right hk)]
    simp

theorem band_summable (t : ℤ) (r : ℕ) :
    Summable (fun k : ℤ => if (t-k).natAbs ≤ r then (1 : ℝ) else 0) ∧
    (∑' k : ℤ, if (t-k).natAbs ≤ r then (1 : ℝ) else 0) = 2*(r:ℝ)+1 := by
  simpa only [intBand_mem, intBand_card, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat] using finite_indicator (Finset.Icc (t-r) (t+r))

theorem sum_indicator_eq_length {A : Type*} (P : List A) (p : A → Prop)
    [DecidablePred p] :
    (P.map fun y => if p y then (1 : ℝ) else 0).sum =
      ((P.filter fun y => p y).length : ℝ) := by
  induction P with
  | nil => simp
  | cons y P ih => by_cases hy : p y <;> simp [hy, ih, add_comm]

theorem polygon_hard_le (H : ℕ) (x : Vertex) (ω : AreaSeed H) (r : ℕ) (z : Vertex) :
    0 ≤ hardTest r (polygon H x ω) z ∧
    hardTest r (polygon H x ω) z ≤ 10*(2*(r:ℝ)+1) := by
  constructor
  · unfold hardTest
    positivity
  · have h := polygon_weight_le H x ω
      (fun k => if (intCoord z 0-k).natAbs ≤ r then (1:ℝ) else 0)
      (by intro k; split <;> norm_num) (band_summable (intCoord z 0) r).1
    rw [(band_summable (intCoord z 0) r).2] at h
    apply le_trans ?_ h
    rw [hardTest, ← sum_indicator_eq_length]
    apply List.sum_le_sum
    intro y hy
    by_cases hd : dist z y ≤ r
    · simp only [ite_eq_left hd, ite_eq_left ((intCoord_le_dist z y 0).trans hd), le_refl]
    · simp only [ite_eq_right hd]
      split <;> norm_num

theorem exp_natAbs_summable (c : ℝ) (hc : 0 < c) :
    Summable (fun k : ℤ => Real.exp (-(k.natAbs:ℝ)/c)) ∧
    (∑' k : ℤ, Real.exp (-(k.natAbs:ℝ)/c)) ≤ 2*(c+1) := by
  let q := Real.exp (-1/c)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num) hc)
  have heq (n : ℕ) : Real.exp (-(n:ℝ)/c) = q^n := by
    dsimp [q]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hp := hasSum_geometric_of_lt_one hq0.le hq1
  have hn := hp.mul_left q
  have hs : HasSum (fun k : ℤ => Real.exp (-(k.natAbs:ℝ)/c))
      ((1-q)⁻¹ + q*(1-q)⁻¹) := by
    apply HasSum.of_nat_of_neg_add_one
    · simpa only [Int.natAbs_natCast, heq] using hp
    · convert hn using 1
      funext n
      change Real.exp (-((-( (n:ℤ)+1)).natAbs : ℝ)/c) = q*q^n
      rw [show (-( (n:ℤ)+1)).natAbs = n+1 by omega, heq, pow_succ]
      ring
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  have hden : 0 < 1-q := sub_pos.mpr hq1
  have hbound : q ≤ c*(1-q) := by
    have hexp := Real.add_one_le_exp (1/c)
    have hprod : q * Real.exp (1/c) = 1 := by
      dsimp [q]
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    have hh := mul_le_mul_of_nonneg_left hexp hq0.le
    rw [hprod] at hh
    field_simp at hh
    nlinarith
  rw [show (1-q)⁻¹ + q*(1-q)⁻¹ = (1+q)/(1-q) by ring]
  apply (div_le_iff₀ hden).mpr
  nlinarith

theorem exp_shift_summable (t : ℤ) (c : ℝ) (hc : 0 < c) :
    Summable (fun k : ℤ => Real.exp (-((t-k).natAbs:ℝ)/c)) ∧
    (∑' k : ℤ, Real.exp (-((t-k).natAbs:ℝ)/c)) ≤ 2*(c+1) := by
  obtain ⟨hs, hb⟩ := exp_natAbs_summable c hc
  constructor
  · exact (Equiv.subLeft t).summable_iff.mpr hs
  · exact ((Equiv.subLeft t).tsum_eq
      (fun k : ℤ => Real.exp (-(k.natAbs:ℝ)/c))).le.trans hb

theorem polygon_soft_le (H : ℕ) (x : Vertex) (ω : AreaSeed H) (Rc : ℕ)
    (hRc : 1 ≤ Rc) (z : Vertex) :
    0 ≤ softTest Rc (polygon H x ω) z ∧
    softTest Rc (polygon H x ω) z ≤ 20*((Rc:ℝ)+1) := by
  have hc : 0 < (Rc:ℝ) := by exact_mod_cast hRc
  constructor
  · exact List.sum_nonneg (fun v hv => by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
      exact (Real.exp_pos _).le)
  · have h := polygon_weight_le H x ω
      (fun k => Real.exp (-((intCoord z 0-k).natAbs:ℝ)/Rc))
      (fun k => (Real.exp_pos _).le) (exp_shift_summable (intCoord z 0) Rc hc).1
    calc
      _ ≤ ((polygon H x ω).map fun y =>
          Real.exp (-((intCoord z 0-intCoord y 0).natAbs:ℝ)/Rc)).sum := by
        apply List.sum_le_sum
        intro y _
        apply Real.exp_le_exp.mpr
        apply div_le_div_of_nonneg_right _ hc.le
        have hh : ((intCoord z 0-intCoord y 0).natAbs:ℝ) ≤ dist z y := by
          exact_mod_cast intCoord_le_dist z y 0
        linarith
      _ ≤ 10*(2*((Rc:ℝ)+1)) := h.trans
        (mul_le_mul_of_nonneg_left (exp_shift_summable (intCoord z 0) Rc hc).2 (by norm_num))
      _ = _ := by ring

theorem transverse_indicator (t : ℤ) (r : ℕ) (y : Vertex) :
    Summable (fun w : Fin 2 → ℤ =>
      if dist (ofInt ![t,w 0,w 1]) y ≤ r then (1:ℝ) else 0) ∧
    (∑' w : Fin 2 → ℤ, if dist (ofInt ![t,w 0,w 1]) y ≤ r then (1:ℝ) else 0) =
      (2*(r:ℝ)+1)^2 * (if (t-intCoord y 0).natAbs ≤ r then 1 else 0) := by
  classical
  let B := Fintype.piFinset (fun j : Fin 2 =>
    Finset.Icc (intCoord y j.succ-r) (intCoord y j.succ+r))
  have hb (w : Fin 2 → ℤ) : dist (ofInt ![t,w 0,w 1]) y ≤ r ↔
      (t-intCoord y 0).natAbs ≤ r ∧ w ∈ B := by
    rw [dist_le_iff]
    constructor
    · intro h
      refine ⟨by simpa using h 0, Fintype.mem_piFinset.mpr ?_⟩
      intro j
      rw [intBand_mem]
      fin_cases j
      · simpa [natAbs_sub_symm] using h 1
      · simpa [natAbs_sub_symm] using h 2
    · rintro ⟨h0,hw⟩ i
      have h1 := (intBand_mem _ _ r).mp (Fintype.mem_piFinset.mp hw 0)
      have h2 := (intBand_mem _ _ r).mp (Fintype.mem_piFinset.mp hw 1)
      fin_cases i
      · simpa using h0
      · simpa [natAbs_sub_symm] using h1
      · simpa [natAbs_sub_symm] using h2
  have hcard : (B.card : ℝ) = (2*(r:ℝ)+1)^2 := by
    simp only [B, Fintype.card_piFinset, intBand_card, Fin.prod_univ_two,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  by_cases h0 : (t-intCoord y 0).natAbs ≤ r
  · have heq : (fun w : Fin 2 → ℤ =>
        if dist (ofInt ![t,w 0,w 1]) y ≤ r then (1:ℝ) else 0) =
        (fun w => if w ∈ B then 1 else 0) := by
      funext w
      simp only [hb, h0, true_and]
    rw [heq, ite_eq_left h0, mul_one]
    exact ⟨(finite_indicator B).1, (finite_indicator B).2.trans hcard⟩
  · have heq : (fun w : Fin 2 → ℤ =>
        if dist (ofInt ![t,w 0,w 1]) y ≤ r then (1:ℝ) else 0) = 0 := by
      funext w
      simp only [hb, h0, false_and, ite_false, Pi.zero_apply]
    rw [heq, ite_eq_right h0, mul_zero]
    exact ⟨summable_zero, tsum_zero⟩

theorem transverse_hard (P : List Vertex) (t : ℤ) (r : ℕ) :
    Summable (fun w : Fin 2 → ℤ => hardTest r P (ofInt ![t,w 0,w 1])) ∧
    (∑' w : Fin 2 → ℤ, hardTest r P (ofInt ![t,w 0,w 1])) =
      (2*(r:ℝ)+1)^2 * (P.map fun y => if (t-intCoord y 0).natAbs ≤ r then (1:ℝ) else 0).sum := by
  induction P with
  | nil => simp [hardTest, summable_zero]
  | cons y P ih =>
    obtain ⟨hs,he⟩ := transverse_indicator t r y
    have hfun : (fun w : Fin 2 → ℤ => hardTest r (y::P) (ofInt ![t,w 0,w 1])) =
        (fun w => if dist (ofInt ![t,w 0,w 1]) y ≤ r then (1:ℝ) else 0) +
        (fun w => hardTest r P (ofInt ![t,w 0,w 1])) := by
      funext w
      by_cases hd : dist (ofInt ![t,w 0,w 1]) y ≤ r <;>
        simp [hardTest, hd, add_comm]
    rw [hfun]
    refine ⟨hs.add ih.1, ?_⟩
    change (∑' w : Fin 2 → ℤ,
      ((if dist (ofInt ![t,w 0,w 1]) y ≤ r then (1:ℝ) else 0) +
      hardTest r P (ofInt ![t,w 0,w 1]))) = _
    rw [hs.tsum_add ih.1, he, ih.2]
    simp only [List.map_cons, List.sum_cons]
    ring

theorem polygon_transverse_hard (H : ℕ) (x : Vertex) (ω : AreaSeed H) (t : ℤ) (r : ℕ) :
    Summable (fun w : Fin 2 → ℤ => hardTest r (polygon H x ω) (ofInt ![t,w 0,w 1])) ∧
    (∑' w : Fin 2 → ℤ, hardTest r (polygon H x ω) (ofInt ![t,w 0,w 1])) ≤
      10*(2*(r:ℝ)+1)^3 := by
  obtain ⟨hs,he⟩ := transverse_hard (polygon H x ω) t r
  refine ⟨hs, ?_⟩
  rw [he]
  have h := polygon_weight_le H x ω
    (fun k => if (t-k).natAbs ≤ r then (1:ℝ) else 0)
    (by intro k; split <;> norm_num) (band_summable t r).1
  rw [(band_summable t r).2] at h
  calc
    _ ≤ (2*(r:ℝ)+1)^2 * (10*(2*(r:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

theorem AreaPointwiseTestsStatement_holds : SFLean.Full.Routes.AreaPointwiseTestsStatement := by
  intro R Rc H hRc _ x ω
  constructor
  · constructor
    · intro z
      exact polygon_hard_le H x ω (R+3) z
    · intro z
      simpa only [show (2:ℝ)*10 = 20 by norm_num] using polygon_soft_le H x ω Rc hRc z
  · intro t
    simpa only [Nat.cast_add, Nat.cast_ofNat, show (2:ℝ)*((R:ℝ)+3)+1 = 2*(R:ℝ)+7 by ring]
      using polygon_transverse_hard H x ω t (R+3)

end SFLean.Full.W.RTW051
