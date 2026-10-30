module

public import SFLean.Full.NCRI.InsertionRefinements
public import Mathlib.Analysis.PSeries

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.LNX030

open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem standing_mesh_facts (p : Parameters) (hp : standing p) :
    0 < D p ∧ 0 < r p ∧ 0 < (halfMesh p : ℝ) ∧
    r p^2/2 ≤ p.t.val/(halfMesh p : ℝ) ∧
    p.t.val/(halfMesh p : ℝ) ≤ (D p)⁻¹/2 := by
  rcases hp with ⟨_, hs, _, _, hD, hα, _, _, hscale, _, _⟩
  have hα0 := hs.1.1
  have hαp : 0 < p.alpha := by linarith [hα.1]
  have hDp : 0 < D p := by linarith
  have hr : 0 < r p := div_pos hαp hDp
  have hn : 0 < halfMesh p := by
    unfold halfMesh
    exact Nat.ceil_pos.mpr (div_pos p.t.property (sq_pos_of_pos hr))
  exact ⟨hDp, hr, by exact_mod_cast hn, hscale.1, hscale.2.1⟩

theorem collision_mesh_cover (p : Parameters) (hp : standing p)
    (a : Time) (ha : a.val ≤ 1/2) (hfirst : a ∉ firstWindow p) :
    ∃ q < halfMesh p, a ∈ window p q ∧ (D p)⁻¹/2 ≤
      (q : ℝ)*p.t.val/(halfMesh p : ℝ) := by
  obtain ⟨hD, _, hn, _, hτ⟩ := standing_mesh_facts p hp
  have ht := p.t.property
  have hfirst' : (D p)⁻¹/(2*p.t.val) < a.val := lt_of_not_ge hfirst
  have ha0 : 0 < a.val := lt_trans (by positivity) hfirst'
  let x := 2*(halfMesh p : ℝ)*a.val
  let q := ⌈x⌉₊-1
  have hx : 0 < x := by dsimp [x]; positivity
  have hc : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hx
  have hcn : ⌈x⌉₊ ≤ halfMesh p := by
    apply Nat.ceil_le.mpr
    dsimp [x]
    nlinarith
  have hq : q < halfMesh p := by dsimp [q]; omega
  have hqc : (q : ℝ)+1 = (⌈x⌉₊ : ℝ) := by
    dsimp [q]
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hxl : (q : ℝ) ≤ x := by
    have h := Nat.ceil_lt_add_one hx.le
    linarith
  have hxu : x ≤ (q : ℝ)+1 := hqc ▸ Nat.le_ceil x
  have hw : a ∈ window p q := by
    change (q : ℝ)/(2*(halfMesh p : ℝ)) ≤ a.val ∧
      a.val ≤ ((q+1 : ℕ) : ℝ)/(2*(halfMesh p : ℝ))
    push_cast
    constructor
    · apply (div_le_iff₀ (by positivity)).mpr
      dsimp [x] at hxl
      nlinarith
    · exact (le_div_iff₀ (by positivity)).mpr (by dsimp [x] at hxu; nlinarith)
  refine ⟨q, hq, hw, ?_⟩
  have hf := (div_lt_iff₀ (by positivity : 0 < 2*p.t.val)).mp hfirst'
  have hτ' := (div_le_iff₀ hn).mp hτ
  apply (le_div_iff₀ hn).mpr
  dsimp [x] at hxu
  nlinarith

theorem mesh_tail_summable (τ h : ℝ) (hτ : 0 < τ) :
    Summable (fun k : ℕ => if ⌈h/(2*τ)⌉₊ ≤ k then
      ((k : ℝ)*τ)^(-(3/2) : ℝ) else 0) := by
  have hs : Summable (fun k : ℕ => (k : ℝ)^(-(3/2) : ℝ) * τ^(-(3/2) : ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).mul_right _
  apply Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_) hs
  split_ifs
  · rw [Real.mul_rpow (Nat.cast_nonneg _) hτ.le]
  · positivity

theorem mesh_tail_finite (htail : MeshTailStatement) (τ h : ℝ)
    (hτ : 0 < τ) (hh : 0 < h) (hτh : τ ≤ h/2) (n : ℕ) :
    (∑ k ∈ Finset.range n, if ⌈h/(2*τ)⌉₊ ≤ k then
      ((k : ℝ)*τ)^(-(3/2) : ℝ) else 0) ≤ 3*Real.sqrt 2/(τ*Real.sqrt h) := by
  exact (Summable.sum_le_tsum _ (fun k _ => by split_ifs <;> positivity)
    (mesh_tail_summable τ h hτ)).trans (htail τ h hτ hh hτh)

theorem collision_coefficient_bound (C D α α0 t τ : ℝ)
    (hC : 0 < C) (hD : 0 < D) (hα : 0 < α) (hα0 : α ≤ 2*α0)
    (ht : 0 < t) (hτ : 0 < τ) (hrτ : (α/D)^2/2 ≤ τ) :
    (C*(α/D)^3*D^(1/4 : ℝ)/t^(3/2 : ℝ)) *
      (3*Real.sqrt 2/(τ*Real.sqrt D⁻¹)) ≤
    (12*Real.sqrt 2*C)*α0*t^(-(3/2) : ℝ)*D^(-(1/4) : ℝ) := by
  have hsqrt : 0 < Real.sqrt D⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr hD)
  have hpow : 0 < t^(3/2 : ℝ) := Real.rpow_pos_of_pos ht _
  have hp : D^(1/4 : ℝ) = D*Real.sqrt D⁻¹*D^(-(1/4) : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.inv_rpow hD.le, ← Real.rpow_neg hD.le]
    conv_rhs => lhs; lhs; rw [← Real.rpow_one D]
    rw [← Real.rpow_add hD, ← Real.rpow_add hD]
    norm_num
  have htinv : t^(-(3/2) : ℝ) = (t^(3/2 : ℝ))⁻¹ := Real.rpow_neg ht.le _
  rw [hp, htinv]
  have hstep : (α/D)^3 ≤ 2*(α/D)*τ := by
    have hr := div_pos hα hD
    nlinarith
  have hmain : (α/D)^3*D ≤ 4*α0*τ := by
    have hm := mul_le_mul_of_nonneg_right hstep hD.le
    have he : (α/D)*D = α := div_mul_cancel₀ α hD.ne'
    nlinarith
  calc
    _ = (3*Real.sqrt 2*C*D^(-(1/4) : ℝ)/t^(3/2 : ℝ)) *
        ((α/D)^3*D/τ) := by
      field_simp
    _ ≤ (3*Real.sqrt 2*C*D^(-(1/4) : ℝ)/t^(3/2 : ℝ)) * (4*α0) := by
      apply mul_le_mul_of_nonneg_left ((div_le_iff₀ hτ).mpr hmain)
      positivity
    _ = _ := by ring

end SFLean.Full.W.LNX030
