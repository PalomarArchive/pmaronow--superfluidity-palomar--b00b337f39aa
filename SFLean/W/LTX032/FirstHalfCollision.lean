module

public import SFLean.W.LTX032.Numerics

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX032
open SFLean.Full.Torus SFLean.Full.Defs.Paths

theorem mesh_cutoff_start {p : SlabParams} (hs : standing p) {q : ℕ}
    (hq : ⌈(D p)⁻¹/(2*(p.t.val/mt p))⌉₊ ≤ q) :
    (D p)⁻¹/2 ≤ (q : ℝ)*p.t.val/mt p := by
  have hm : 0 < (mt p : ℝ) := Nat.cast_pos.mpr (scales_positive hs).2.2.2
  have hτ : 0 < p.t.val/(mt p : ℝ) := div_pos p.t.property hm
  have hh : (D p)⁻¹/(2*(p.t.val/mt p)) ≤ (q : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hq)
  have hh' := (div_le_iff₀ (mul_pos (by norm_num) hτ)).mp hh
  calc
    (D p)⁻¹/2 ≤ (q : ℝ)*(p.t.val/mt p) := by linarith
    _ = (q : ℝ)*p.t.val/mt p := by ring

theorem FirstHalfCollisionStatement_holds :
    SFLean.Full.Torus.FirstHalfCollisionStatement := by
  intro hend htail hint
  obtain ⟨C, hC, hint⟩ := hint
  refine ⟨12*Real.sqrt 2*C, by positivity, ?_⟩
  intro p hs E hv hsep i hi j hj k hk hki l hl hlj η hη
  let S := (Finset.range (mt p)).filter
    (fun q => ⌈(D p)⁻¹/(2*(p.t.val/mt p))⌉₊ ≤ q)
  let A : ℕ → Set (RowPath p) := fun q =>
    {ω | ω ∈ widened p E i j ∧ collidesOn p η ω (meshWindow p q)}
  have hS (q : ℕ) (hq : q ∈ S) :
      q < mt p ∧ ⌈(D p)⁻¹/(2*(p.t.val/mt p))⌉₊ ≤ q := by
    exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hq).1,
      (Finset.mem_filter.mp hq).2⟩
  have hcover : {ω | ω ∈ widened p E i j ∧
      collidesOn p η ω {s | s.val ≤ 1/2}} ⊆ ⋃ q ∈ S, A q := by
    intro ω hω
    have he := hend p hs E hsep i hi j hj k hk hki l hl hlj η hη ω hω.1
    obtain ⟨q, hqm, hq, hc⟩ := mesh_collision_cover hs η ω he hω.2
    have hqs : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqm, hq⟩
    exact mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hqs, hω.1, hc⟩⟩
  calc
    (singleBridge p E i j) {ω | ω ∈ widened p E i j ∧
        collidesOn p η ω {s | s.val ≤ 1/2}} ≤
        (singleBridge p E i j) (⋃ q ∈ S, A q) := measure_mono hcover
    _ ≤ ∑ q ∈ S, (singleBridge p E i j) (A q) := measure_biUnion_finset_le S A
    _ ≤ ∑ q ∈ S, ENNReal.ofReal (C*r p^3*D p^(1/4 : ℝ) /
        (p.t.val^(3/2 : ℝ)*((q : ℝ)*p.t.val/mt p)^(3/2 : ℝ))) := by
      apply Finset.sum_le_sum
      intro q hq
      exact hint p hs E hv hsep i hi j hj k hk hki l hl hlj η hη q
        (hS q hq).1 (mesh_cutoff_start hs (hS q hq).2)
    _ ≤ ENNReal.ofReal ((12*Real.sqrt 2*C)*p.sc.α0*
        p.t.val^(-3/2 : ℝ)*D p^(-1/4 : ℝ)) :=
      interval_bound_sum hs hC htail S (fun q hq => (hS q hq).2)

end SFLean.Full.W.LTX032
