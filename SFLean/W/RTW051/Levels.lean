module

public import SFLean.Full.Routes.NominalNodes
public import SFLean.Full.Routes.DonorProofs

@[expose] public section

noncomputable section
open scoped BigOperators Classical

namespace SFLean.Full.W.RTW051

open SFLean.Full.Routes

@[simp] theorem intCoord_ofInt (v : Fin 3 → ℤ) (i : Fin 3) :
    intCoord (ofInt v) i = v i := rfl

@[simp] theorem intCoord_translate (x y : Vertex) (i : Fin 3) :
    intCoord (SFLean.Full.Routes.translate x y) i = intCoord x i + intCoord y i := rfl

theorem axisTail_eq (x : Vertex) (i : Fin 3) (d : ℤ) :
    axisTail x i d = (List.range d.natAbs).map (fun k : ℕ =>
      ofInt fun j => intCoord x j + if j = i then d.sign * ((k : ℤ)+1) else 0) := by
  change ((List.range d.natAbs).flatMap (fun k : ℕ => [(k : ℤ)])).map
    (fun k : ℤ => ofInt fun j => intCoord x j + if j = i then d.sign * (k+1) else 0) = _
  rw [← List.map_eq_flatMap, List.map_map]
  rfl

theorem perturb_step (n : ℕ) (ω : Noise) (j : Fin 2) (s : ℕ) (hs : s < n) :
    |perturb n ω j (s+1) - perturb n ω j s| ≤ 1 := by
  have hm : Nat.dist (min (s+1) (n-(s+1))) (min s (n-s)) ≤ 1 := by
    rw [Nat.dist_eq_max_sub_min]
    omega
  have hp := (velocityBounds_proved.2.2 ω j 0).2.2
    (min (s+1) (n-(s+1))) (min s (n-s))
  have hr : (Nat.dist (min (s+1) (n-(s+1))) (min s (n-s)) : ℝ) ≤ 1 := by
    exact_mod_cast hm
  have h1 := Int.floor_le (position ω j (min (s+1) (n-(s+1))) / 8)
  have h2 := Int.lt_floor_add_one (position ω j (min (s+1) (n-(s+1))) / 8)
  have h3 := Int.floor_le (position ω j (min s (n-s)) / 8)
  have h4 := Int.lt_floor_add_one (position ω j (min s (n-s)) / 8)
  obtain ⟨hlo,hhi⟩ := abs_le.mp hp
  have hh : |(perturb n ω j (s+1) : ℝ) - perturb n ω j s| < 2 := by
    unfold perturb
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hh' : |perturb n ω j (s+1) - perturb n ω j s| < 2 := by
    exact_mod_cast hh
  omega

theorem perturb_end (n : ℕ) (ω : Noise) (j : Fin 2) :
    perturb n ω j 0 = 0 ∧ perturb n ω j n = 0 := by
  simp [perturb, position]

theorem areaBase_step (H : ℕ) (ω : AreaSeed H) (b : Fin 4) (s : ℕ)
    (hs : s < H/64) :
    (intCoord (areaBase H ω b (s+1)) 0 - intCoord (areaBase H ω b s) 0 = 1 ∨
     intCoord (areaBase H ω b (s+1)) 0 - intCoord (areaBase H ω b s) 0 = -1) ∧
    (intCoord (areaBase H ω b (s+1)) 1 - intCoord (areaBase H ω b s) 1).natAbs ≤ 3 ∧
    (intCoord (areaBase H ω b (s+1)) 2 - intCoord (areaBase H ω b s) 2).natAbs ≤ 1 := by
  have hd := abs_le.mp (perturb_step (H/64) (ω.2 b) 0 s hs)
  have he := abs_le.mp (perturb_step (H/64) (ω.2 b) 1 s hs)
  fin_cases b <;> simp [areaBase] at * <;> omega

theorem refine_remainder (x y : Vertex)
    (h0 : intCoord y 0 - intCoord x 0 = 1 ∨ intCoord y 0 - intCoord x 0 = -1)
    (h1 : (intCoord y 1 - intCoord x 1).natAbs ≤ 3)
    (h2 : (intCoord y 2 - intCoord x 2).natAbs ≤ 1) :
    ∃ L : List Vertex, refine x y = x :: L ∧ L ≠ [] ∧ L.length ≤ 5 ∧
      ∀ z ∈ L, intCoord z 0 = intCoord y 0 := by
  let a := ofInt ![intCoord y 0, intCoord x 1, intCoord x 2]
  let b := ofInt ![intCoord y 0, intCoord y 1, intCoord x 2]
  let L := axisTail x 0 (intCoord y 0-intCoord x 0) ++
    axisTail a 1 (intCoord y 1-intCoord x 1) ++
    axisTail b 2 (intCoord y 2-intCoord x 2)
  have hn : (intCoord y 0 - intCoord x 0).natAbs = 1 := by
    rcases h0 with h | h <;> rw [h] <;> decide
  refine ⟨L, by simp [refine, L, a, b], ?_, ?_, ?_⟩
  · have : 0 < L.length := by simp [L, axisTail, hn]
    exact List.ne_nil_of_length_pos this
  · simp only [L, List.length_append, axisTail_eq, List.length_map, List.length_range, hn]
    omega
  · intro z hz
    simp only [L, List.mem_append, axisTail_eq, List.mem_map, List.mem_range] at hz
    rcases hz with (⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩) | ⟨k,hk,rfl⟩
    · have hk0 : k = 0 := by omega
      subst k
      rcases h0 with h | h <;> simp [h] <;> omega
    · simp [a]
    · simp [b]

theorem refine_weight_le (x y root : Vertex) (g : ℤ → ℝ) (hg : ∀ t, 0 ≤ g t)
    (h0 : intCoord y 0 - intCoord x 0 = 1 ∨ intCoord y 0 - intCoord x 0 = -1)
    (h1 : (intCoord y 1 - intCoord x 1).natAbs ≤ 3)
    (h2 : (intCoord y 2 - intCoord x 2).natAbs ≤ 1) :
    (((refine x y).dropLast).map fun z => g (intCoord (translate root z) 0)).sum ≤
      g (intCoord root 0 + intCoord x 0) + 4*g (intCoord root 0 + intCoord y 0) := by
  obtain ⟨L,hL,hne,hlen,hfirst⟩ := refine_remainder x y h0 h1 h2
  rw [hL, List.dropLast_cons_of_ne_nil hne, List.map_cons, List.sum_cons]
  have heq : (L.dropLast.map fun z => g (intCoord (translate root z) 0)).sum =
      (L.dropLast.length : ℝ) * g (intCoord root 0 + intCoord y 0) := by
    calc
      _ = (L.dropLast.map fun _ => g (intCoord root 0 + intCoord y 0)).sum := by
        congr 1
        apply List.map_congr_left
        intro z hz
        rw [intCoord_translate, hfirst z (List.mem_of_mem_dropLast hz)]
      _ = _ := by simp
  rw [heq]
  have hlen' : (L.dropLast.length : ℝ) ≤ 4 := by
    exact_mod_cast (show L.dropLast.length ≤ 4 by simp only [List.length_dropLast]; omega)
  simpa only [intCoord_translate] using
    add_le_add_right (mul_le_mul_of_nonneg_right hlen' (hg (intCoord root 0 + intCoord y 0)))
      (g (intCoord root 0 + intCoord x 0))

theorem sum_range_le_int_tsum (g : ℤ → ℝ) (hg : ∀ t, 0 ≤ g t) (hs : Summable g)
    (f : ℕ → ℤ) (hf : Function.Injective f) (N : ℕ) :
    ∑ s ∈ Finset.range N, g (f s) ≤ ∑' t, g t := by
  rw [← Finset.sum_image (fun a _ b _ h => hf h)]
  exact hs.sum_le_tsum _ (fun t _ => hg t)

theorem area_endpoints_weight_le (H : ℕ) (ω : AreaSeed H) (root : Vertex)
    (g : ℤ → ℝ) (hg : ∀ t, 0 ≤ g t) (hs : Summable g) (a : ℕ) :
    (∑ b : Fin 4, ∑ s ∈ Finset.range (H/64),
      g (intCoord root 0 + intCoord (areaBase H ω b (s+a)) 0)) ≤ 2 * ∑' t, g t := by
  let n := H/64
  let f : ℕ → ℝ := fun s => g (intCoord root 0 + (s:ℤ) + a)
  let f' : ℕ → ℝ := fun s => g (intCoord root 0 + 2*(n:ℤ) - s - a)
  have hlo := sum_range_le_int_tsum g hg hs
    (fun s => intCoord root 0 + (s:ℤ) + a) (by intro i j h; dsimp at h; omega) (n+n)
  have hhi := sum_range_le_int_tsum g hg hs
    (fun s => intCoord root 0 + 2*(n:ℤ) - s - a)
    (by intro i j h; dsimp at h; omega) (n+n)
  have heq : (∑ b : Fin 4, ∑ s ∈ Finset.range n,
      g (intCoord root 0 + intCoord (areaBase H ω b (s+a)) 0)) =
      (∑ s ∈ Finset.range (n+n), f s) + ∑ s ∈ Finset.range (n+n), f' s := by
    simp only [Fin.sum_univ_four, areaBase, intCoord_ofInt,
      Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Nat.cast_add]
    rw [Finset.sum_range_add, Finset.sum_range_add]
    dsimp [f, f']
    simp only [add_assoc]
    refine congrArg₂ (fun u v : ℝ => u+v) ?_ ?_
    · apply Finset.sum_congr rfl
      intro s _
      rfl
    · refine congrArg₂ (fun u v : ℝ => u+v) ?_ ?_
      · apply Finset.sum_congr rfl
        intro s _
        rfl
      · refine congrArg₂ (fun u v : ℝ => u+v) ?_ ?_ <;>
          apply Finset.sum_congr rfl <;> intro s _ <;> congr 1 <;>
          dsimp [n] <;> omega
  rw [heq]
  dsimp [f, f']
  linarith

@[simp] theorem list_sum_range (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ s ∈ Finset.range n, f s := by
  simpa only [List.toFinset_range] using
    (List.sum_toFinset f (l := List.range n) List.nodup_range).symm

theorem polygon_weight_eq (H : ℕ) (x : Vertex) (ω : AreaSeed H) (f : Vertex → ℝ) :
    ((polygon H x ω).map f).sum =
      ∑ b : Fin 4, ∑ s ∈ Finset.range (H/64),
        (((refine (areaBase H ω b s) (areaBase H ω b (s+1))).dropLast).map
          fun z => f (SFLean.Full.Routes.translate (areaRoot H x ω) z)).sum := by
  simp [polygon, areaSegment, SFLean.Full.Routes.segment, -List.map_dropLast,
    List.flatMap, List.map_flatten, List.sum_flatten, List.map_map,
    List.finRange, Fin.sum_univ_four, Function.comp_def, add_assoc]

theorem polygon_weight_le (H : ℕ) (x : Vertex) (ω : AreaSeed H)
    (g : ℤ → ℝ) (hg : ∀ t, 0 ≤ g t) (hs : Summable g) :
    ((polygon H x ω).map fun z => g (intCoord z 0)).sum ≤ 10 * ∑' t, g t := by
  rw [polygon_weight_eq]
  calc
    _ ≤ ∑ b : Fin 4, ∑ s ∈ Finset.range (H/64),
        (g (intCoord (areaRoot H x ω) 0 + intCoord (areaBase H ω b s) 0) +
        4*g (intCoord (areaRoot H x ω) 0 + intCoord (areaBase H ω b (s+1)) 0)) := by
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro s hs'
      obtain ⟨h0,h1,h2⟩ := areaBase_step H ω b s (Finset.mem_range.mp hs')
      exact refine_weight_le _ _ _ g hg h0 h1 h2
    _ = (∑ b : Fin 4, ∑ s ∈ Finset.range (H/64),
        g (intCoord (areaRoot H x ω) 0 + intCoord (areaBase H ω b s) 0)) +
        4*(∑ b : Fin 4, ∑ s ∈ Finset.range (H/64),
        g (intCoord (areaRoot H x ω) 0 + intCoord (areaBase H ω b (s+1)) 0)) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
      have h0 := area_endpoints_weight_le H ω (areaRoot H x ω) g hg hs 0
      have h1 := area_endpoints_weight_le H ω (areaRoot H x ω) g hg hs 1
      simp only [Nat.add_zero] at h0
      linarith

theorem polygon_level_count (H : ℕ) (x : Vertex) (ω : AreaSeed H) (t : ℤ) :
    ((polygon H x ω).filter fun z => intCoord z 0 = t).length ≤ 10 := by
  have hs : Summable (fun k : ℤ => if k = t then (1 : ℝ) else 0) :=
    (hasSum_ite_eq t (1 : ℝ)).summable
  have h := polygon_weight_le H x ω (fun k => if k = t then 1 else 0)
    (by intro k; split <;> norm_num) hs
  simp only [tsum_ite_eq, mul_one] at h
  have heq (L : List Vertex) : (L.map fun z => if intCoord z 0 = t then (1 : ℝ) else 0).sum =
      ((L.filter fun z => intCoord z 0 = t).length : ℝ) := by
    induction L with
    | nil => simp
    | cons z L ih =>
      by_cases hz : intCoord z 0 = t <;> simp [hz, ih, add_comm]
  rw [heq] at h
  exact_mod_cast h

end SFLean.Full.W.RTW051
