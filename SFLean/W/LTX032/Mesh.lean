module

public import SFLean.Full.Torus.InsertionNodes
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX032
open SFLean.Full.Torus SFLean.Full.Defs.Paths

theorem scales_positive {p : SlabParams} (hs : standing p) :
    0 < D p ∧ 0 < p.α ∧ 0 < r p ∧ 0 < mt p := by
  have hd : 0 < D p := lt_trans (by norm_num) hs.2.2.2.1
  have ha0 : 0 < p.sc.α0 := lt_of_lt_of_le (by norm_num) hs.1.1
  have ha : 0 < p.α := lt_of_lt_of_le (half_pos ha0) hs.2.2.2.2.1.1
  have hr : 0 < r p := div_pos ha hd
  refine ⟨hd, ha, hr, ?_⟩
  exact Nat.ceil_pos.mpr (div_pos p.t.property (sq_pos_of_pos hr))

theorem first_half_mesh {p : SlabParams} (hm : 0 < mt p) (s : Time)
    (hsp : 0 < s.val) (hs : s.val ≤ 1/2) :
    ∃ q < mt p, s ∈ meshWindow p q := by
  have hmr : 0 < (mt p : ℝ) := Nat.cast_pos.mpr hm
  let n := ⌈2*(mt p : ℝ)*s.val⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hnm : n ≤ mt p := Nat.ceil_le.mpr (by nlinarith)
  let q := n-1
  have hqn : q+1 = n := Nat.sub_add_cancel hn
  refine ⟨q, by omega, ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < 2*(mt p : ℝ))).mpr
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*(mt p : ℝ)*s.val)
    have hc : (n : ℝ) = (q : ℝ)+1 := by exact_mod_cast hqn.symm
    change (q : ℝ) ≤ s.val*(2*(mt p : ℝ))
    change (n : ℝ) < 2*(mt p : ℝ)*s.val+1 at h
    nlinarith
  · apply (le_div_iff₀ (by positivity : 0 < 2*(mt p : ℝ))).mpr
    have h := Nat.le_ceil (2*(mt p : ℝ)*s.val)
    change s.val*(2*(mt p : ℝ)) ≤ ((q+1 : ℕ) : ℝ)
    rw [hqn]
    nlinarith

theorem mesh_after_window {p : SlabParams} (hs : standing p) (s : Time)
    (hw : s ∉ firstWindow p) {q : ℕ} (hq : s ∈ meshWindow p q) :
    ⌈(D p)⁻¹/(2*(p.t.val/mt p))⌉₊ ≤ q := by
  obtain ⟨hd, _, _, hm⟩ := scales_positive hs
  have hmr : 0 < (mt p : ℝ) := Nat.cast_pos.mpr hm
  have ht := p.t.property
  have hτ : p.t.val/(mt p : ℝ) ≤ (D p)⁻¹/2 := hs.2.2.2.2.2.2.2.1.2.1
  have hstart : (D p)⁻¹/(2*p.t.val) < s.val := lt_of_not_ge hw
  have hend := hq.2
  change s.val ≤ ((q+1 : ℕ) : ℝ)/(2*(mt p : ℝ)) at hend
  have ha : (D p)⁻¹ < 2*p.t.val*s.val := by
    simpa [mul_comm] using
      (div_lt_iff₀ (by positivity : 0 < 2*p.t.val)).mp hstart
  have hb : 2*(mt p : ℝ)*s.val ≤ (q : ℝ)+1 := by
    have := (le_div_iff₀ (by positivity : 0 < 2*(mt p : ℝ))).mp hend
    norm_cast at this ⊢
    nlinarith
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ (by positivity : 0 < 2*(p.t.val/(mt p : ℝ)))).mpr
  have hτ' : p.t.val ≤ ((D p)⁻¹/2)*(mt p : ℝ) :=
    (div_le_iff₀ hmr).mp hτ
  have hc : (D p)⁻¹*(mt p : ℝ) < 2*p.t.val*((q : ℝ)+1) := by
    nlinarith [mul_le_mul_of_nonneg_left hb ht.le]
  convert (show (D p)⁻¹ ≤ ((q : ℝ)*(2*p.t.val))/(mt p : ℝ) from
    (le_div_iff₀ hmr).mpr (by nlinarith)) using 1
  ring

theorem mesh_collision_cover {p : SlabParams} (hs : standing p) (η ω : RowPath p)
    (hend : ¬ collidesOn p η ω (firstWindow p ∪ lastWindow p))
    (hc : collidesOn p η ω {s | s.val ≤ 1/2}) :
    ∃ q < mt p, ⌈(D p)⁻¹/(2*(p.t.val/mt p))⌉₊ ≤ q ∧
      collidesOn p η ω (meshWindow p q) := by
  obtain ⟨hd, _, _, hm⟩ := scales_positive hs
  obtain ⟨s, hs', hc⟩ := hc
  have hw : s ∉ firstWindow p := fun hw => hend ⟨s, Or.inl hw, hc⟩
  have hsp : 0 < s.val := by
    have hh : (D p)⁻¹/(2*p.t.val) < s.val := lt_of_not_ge hw
    exact lt_trans
      (div_pos (inv_pos.mpr hd) (mul_pos (by norm_num) p.t.property)) hh
  obtain ⟨q, hq, hsq⟩ := first_half_mesh hm s hsp hs'
  exact ⟨q, hq, mesh_after_window hs s hw hsq, s, hsq, hc⟩

theorem summable_mesh_tail (τ : ℝ) (hτ : 0 < τ) (n : ℕ) :
    Summable (fun k : ℕ => if n ≤ k then ((k : ℝ)*τ)^(-3/2 : ℝ) else 0) := by
  have hh : Summable (fun k : ℕ => ((k : ℝ)*τ)^(-3/2 : ℝ)) := by
    have h := (Real.summable_nat_rpow.mpr (by norm_num : (-3/2 : ℝ) < -1)).mul_right
      (τ^(-3/2 : ℝ))
    simpa only [Real.mul_rpow (Nat.cast_nonneg _) hτ.le] using h
  exact (hh.indicator {k | n ≤ k}).congr (fun k => by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq])

theorem finite_mesh_tail (htail : MeshTailStatement) (τ h : ℝ)
    (hτ : 0 < τ) (hh : 0 < h) (hscale : τ ≤ h/2) (S : Finset ℕ)
    (hS : ∀ k ∈ S, ⌈h/(2*τ)⌉₊ ≤ k) :
    (∑ k ∈ S, ((k : ℝ)*τ)^(-3/2 : ℝ)) ≤
      3*Real.sqrt 2/(τ*Real.sqrt h) := by
  let f : ℕ → ℝ := fun k => if ⌈h/(2*τ)⌉₊ ≤ k then ((k : ℝ)*τ)^(-3/2 : ℝ) else 0
  have hf : Summable f := summable_mesh_tail τ hτ _
  calc
    (∑ k ∈ S, ((k : ℝ)*τ)^(-3/2 : ℝ)) = ∑ k ∈ S, f k := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [f, ite_eq_left (hS k hk)]
    _ ≤ ∑' k, f k := hf.sum_le_tsum S (fun k _ => by
      dsimp [f]
      split_ifs <;> positivity)
    _ ≤ 3*Real.sqrt 2/(τ*Real.sqrt h) := htail τ h hτ hh hscale

end SFLean.Full.W.LTX032
