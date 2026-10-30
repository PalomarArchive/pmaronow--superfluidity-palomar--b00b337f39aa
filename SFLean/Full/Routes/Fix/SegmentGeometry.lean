module

public import SFLean.Full.Routes.Fix.Nodes
public import SFLean.Full.Routes.Fix.Reuse.RTW047.Counts
public import SFLean.Full.Routes.Fix.Reuse.RTW104.Endpoints

@[expose] public section

noncomputable section
open scoped Classical

namespace SFLean.Full.Routes.Fix

theorem complete_segment_level_cap (H : ℕ) (ω : AreaSeed H) (b : Fin 4) (u : ℤ) :
    Reuse.RTW047.levelCount (segment (H/64) (areaBase H ω b)) u ≤ 5 := by
  have hc := Reuse.RTW047.segment_count H ω b u
  have h0 := Reuse.RTW047.baseCount_le_one H ω b 0 u
  have h1 := Reuse.RTW047.baseCount_le_one H ω b 1 u
  have hsplit : Reuse.RTW047.levelCount (segment (H/64) (areaBase H ω b)) u =
      Reuse.RTW047.levelCount (segment (H/64) (areaBase H ω b)).dropLast u +
        (if intCoord (areaBase H ω b (H/64)) 0 = u then 1 else 0) := by
    simp [segment, Reuse.RTW047.levelCount]
  rw [hsplit]
  by_cases he : intCoord (areaBase H ω b (H/64)) 0 = u
  · have hz : Reuse.RTW047.baseCount H ω b 0 u = 0 := by
      by_contra hne
      obtain ⟨s, hs, hu⟩ := Reuse.RTW047.baseCount_pos H ω b 0 u (by omega)
      have hi := Reuse.RTW047.areaBase_level_injective H ω b (hu.trans he.symm)
      omega
    simp only [he, ite_true]
    omega
  · simp only [he, ite_false, Nat.add_zero]
    omega

theorem areaSegmentLevelCap_v2 : AreaSegmentLevelCapStatementV2 := by
  intro H _hH x ω b u
  rw [← Reuse.RTW047.levelCount_eq]
  change Reuse.RTW047.levelCount
    ((segment (H/64) (areaBase H ω b)).map (translate (areaRoot H x ω))) u ≤ 5
  rw [Reuse.RTW047.levelCount_translate]
  exact complete_segment_level_cap H ω b _

theorem refine_oriented (x y : Vertex) (ε : ℤ) (he : ε = 1 ∨ ε = -1)
    (hy : ε * intCoord y 0 = ε * intCoord x 0 + 1) :
    (refine x y).Pairwise (fun a b => ε * intCoord a 0 ≤ ε * intCoord b 0) ∧
    ∀ z ∈ refine x y,
      ε * intCoord x 0 ≤ ε * intCoord z 0 ∧ ε * intCoord z 0 ≤ ε * intCoord y 0 := by
  have hd : (intCoord y 0 - intCoord x 0).natAbs = 1 := by
    rcases he with rfl | rfl
    · have h : intCoord y 0 - intCoord x 0 = 1 := by linarith
      rw [h]; rfl
    · have h : intCoord y 0 - intCoord x 0 = -1 := by linarith
      rw [h]; rfl
  have hf : refine x y = x :: (refine x y).tail := by simp [refine, List.append_assoc]
  have ht : ∀ z ∈ (refine x y).tail, intCoord z 0 = intCoord y 0 :=
    fun z hz => Reuse.RTW047.refine_tail_level x y hd z hz
  constructor
  · rw [hf, List.pairwise_cons]
    constructor
    · intro z hz
      rw [ht z hz]
      omega
    · apply List.pairwise_of_forall_mem_list
      intro z hz w hw
      rw [ht z hz, ht w hw]
  · intro z hz
    rw [hf, List.mem_cons] at hz
    rcases hz with rfl | hz
    · omega
    · rw [ht z hz]
      omega

theorem segment_level_bounds (n : ℕ) (b : ℕ → Vertex) (ε c : ℤ)
    (he : ε = 1 ∨ ε = -1) (hb : ∀ s ≤ n, ε * intCoord (b s) 0 = c + s)
    {z : Vertex} (hz : z ∈ segment n b) :
    c ≤ ε * intCoord z 0 ∧ ε * intCoord z 0 ≤ c + n := by
  rw [segment] at hz
  rcases List.mem_append.mp hz with hz | hz
  · obtain ⟨s, hs, hz⟩ := List.mem_flatMap.mp hz
    have hs' := List.mem_range.mp hs
    have h0 := hb s (by omega)
    have h1 := hb (s+1) (by omega)
    have hstep : ε * intCoord (b (s+1)) 0 = ε * intCoord (b s) 0 + 1 := by
      simp only [Nat.cast_add, Nat.cast_one] at h1
      omega
    have hbound := (refine_oriented (b s) (b (s+1)) ε he hstep).2 z
      (List.mem_of_mem_dropLast hz)
    omega
  · have hz' : z = b n := by simpa using hz
    subst z
    rw [hb n le_rfl]
    constructor <;> omega

theorem segment_oriented_pairwise (n : ℕ) (b : ℕ → Vertex) (ε c : ℤ)
    (he : ε = 1 ∨ ε = -1) (hb : ∀ s ≤ n, ε * intCoord (b s) 0 = c + s) :
    (segment n b).Pairwise (fun a d => ε * intCoord a 0 ≤ ε * intCoord d 0) := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    have hb' : ∀ s ≤ n, ε * intCoord (b s) 0 = c + s := fun s hs => hb s (by omega)
    have h0 := hb n (by omega)
    have h1 := hb (n+1) le_rfl
    have hstep : ε * intCoord (b (n+1)) 0 = ε * intCoord (b n) 0 + 1 := by
      simp only [Nat.cast_add, Nat.cast_one] at h1
      omega
    have hr := refine_oriented (b n) (b (n+1)) ε he hstep
    rw [Reuse.RTW104.segment_succ, List.pairwise_append]
    refine ⟨(ih hb').sublist (List.dropLast_sublist _), hr.1, ?_⟩
    intro z hz w hw
    have hz' := segment_level_bounds n b ε c he hb' (List.mem_of_mem_dropLast hz)
    have hw' := hr.2 w hw
    omega

theorem areaBase_oriented (H : ℕ) (ω : AreaSeed H) (b : Fin 4) :
    ∃ ε c : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ s : ℕ, ε * intCoord (areaBase H ω b s) 0 = c + s := by
  fin_cases b
  · refine ⟨1, 0, Or.inl rfl, ?_⟩
    intro s; simp [areaBase, intCoord, ofInt]
  · refine ⟨1, (H/64 : ℕ), Or.inl rfl, ?_⟩
    intro s; simp [areaBase, intCoord, ofInt]
  · refine ⟨-1, -2*(H/64 : ℕ), Or.inr rfl, ?_⟩
    intro s; simp [areaBase, intCoord, ofInt]; ring
  · refine ⟨-1, -(H/64 : ℕ), Or.inr rfl, ?_⟩
    intro s; simp [areaBase, intCoord, ofInt]; ring

theorem areaSegmentBetween_v2 : AreaSegmentBetweenStatementV2 := by
  intro H _hH x ω b
  obtain ⟨ε, c, he, hb⟩ := areaBase_oriented H ω b
  have hbase := segment_oriented_pairwise (H/64) (areaBase H ω b) ε c he (fun s _ => hb s)
  have hp : (areaSegment H x ω b).Pairwise
      (fun a d => ε * intCoord a 0 ≤ ε * intCoord d 0) := by
    change ((segment (H/64) (areaBase H ω b)).map (translate (areaRoot H x ω))).Pairwise _
    rw [List.pairwise_map]
    apply hbase.imp
    intro a d had
    change ε * (intCoord (areaRoot H x ω) 0 + intCoord a 0) ≤
      ε * (intCoord (areaRoot H x ω) 0 + intCoord d 0)
    nlinarith
  have hmono : ∀ i j, i ≤ j → j < (areaSegment H x ω b).length →
      ε * intCoord (atCell (areaSegment H x ω b) i) 0 ≤
      ε * intCoord (atCell (areaSegment H x ω b) j) 0 := by
    intro i j hij hj
    by_cases heq : i = j
    · simp [heq]
    · have hi : i < (areaSegment H x ω b).length := by omega
      have h := hp.rel_getElem_of_lt hi hj (by omega)
      simpa [atCell, hi, hj] using h
  intro a c hac hc r har hrc
  have h1 := hmono a r har (by omega)
  have h2 := hmono r c hrc hc
  rcases he with rfl | rfl <;> simp only [one_mul, neg_one_mul] at h1 h2 <;> omega

end SFLean.Full.Routes.Fix
