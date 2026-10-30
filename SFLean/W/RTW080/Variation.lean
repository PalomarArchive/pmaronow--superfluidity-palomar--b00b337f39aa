module

public import SFLean.W.RTW080.RepeatLists
public import Mathlib.Algebra.BigOperators.Ring.List

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes
namespace SFLean.Full.W.RTW080

variable {α : Type*}

def pathVariation (f : α → ℝ) (W : List α) : ℝ :=
  ((pathEdges W).map fun e => |f e.2 - f e.1|).sum

def cyclicVariation (f : Vertex → ℝ) (P : List Vertex) : ℝ :=
  ((edges P).map fun e => |f e.2 - f e.1|).sum

lemma pathVariation_nonneg (f : α → ℝ) (W : List α) : 0 ≤ pathVariation f W := by
  exact List.sum_nonneg (fun _ h => by obtain ⟨e, _, rfl⟩ := List.mem_map.mp h; positivity)

lemma cyclicVariation_nonneg (f : Vertex → ℝ) (P : List Vertex) :
    0 ≤ cyclicVariation f P := by
  exact List.sum_nonneg (fun _ h => by obtain ⟨e, _, rfl⟩ := List.mem_map.mp h; positivity)

lemma pathVariation_split (f : α → ℝ) (A : List α) (u : α) (B : List α) :
    pathVariation f (A ++ u :: B) = pathVariation f (A ++ [u]) + pathVariation f (u :: B) := by
  unfold pathVariation
  rw [pathEdges_split]
  simp only [List.map_append, List.sum_append]

lemma pathVariation_distance (f : α → ℝ) (a b : α) (W : List α) :
    |f b - f a| ≤ pathVariation f (a :: W ++ [b]) := by
  induction W generalizing a with
  | nil => simp [pathVariation, pathEdges]
  | cons c W ih =>
    have h := abs_sub_le (f b) (f c) (f a)
    have hi := ih c
    have he : pathVariation f (a :: c :: W ++ [b]) =
        |f c - f a| + pathVariation f (c :: W ++ [b]) := by
      simp [pathVariation, pathEdges]
    rw [he]
    linarith

lemma cyclicVariation_rotate (f : Vertex → ℝ) (P : List Vertex) (n : ℕ) :
    cyclicVariation f (P.rotate n) = cyclicVariation f P := by
  unfold cyclicVariation
  rw [edges_rotate]
  exact ((List.rotate_perm (edges P) n).map _).sum_eq

lemma cyclicVariation_span_head (f : Vertex → ℝ) (a b : Vertex) (P : List Vertex)
    (hb : b ∈ a :: P) : 2 * |f b - f a| ≤ cyclicVariation f (a :: P) := by
  rcases List.mem_cons.mp hb with he | hb
  · subst b
    simpa using cyclicVariation_nonneg f (a :: P)
  · obtain ⟨A,B,he⟩ := List.mem_iff_append.mp hb
    subst P
    have h₁ := pathVariation_distance f a b A
    have h₂ := pathVariation_distance f b a B
    have heq : cyclicVariation f (a :: (A ++ b :: B)) =
        pathVariation f (a :: A ++ [b]) + pathVariation f (b :: B ++ [a]) := by
      unfold cyclicVariation
      rw [← pathEdges_loop]
      simpa only [pathVariation, List.append_assoc, List.cons_append] using
        pathVariation_split f (a :: A) b (B ++ [a])
    rw [heq]
    rw [abs_sub_comm (f a) (f b)] at h₂
    linarith

lemma cyclicVariation_span (f : Vertex → ℝ) (P : List Vertex) (a b : Vertex)
    (ha : a ∈ P) (hb : b ∈ P) : 2 * |f b - f a| ≤ cyclicVariation f P := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem ha
  have hrot : P.rotate i = a :: (P.drop (i+1) ++ P.take i) := by
    rw [List.rotate_eq_drop_append_take hi.le, ← List.getElem_cons_drop hi, he]
    rfl
  have hb' : b ∈ a :: (P.drop (i+1) ++ P.take i) := by
    rw [← hrot]
    exact List.mem_rotate.mpr hb
  have h := cyclicVariation_span_head f a b _ hb'
  rw [← hrot, cyclicVariation_rotate] at h
  exact h

lemma path_delta_sum (f : α → ℝ) (a b : α) (W : List α) :
    ((pathEdges (a :: W ++ [b])).map fun e => f e.2 - f e.1).sum = f b - f a := by
  induction W generalizing a with
  | nil => simp [pathEdges]
  | cons c W ih =>
    simp only [List.cons_append, pathEdges, List.map_cons, List.sum_cons]
    have h := ih c
    simp only [List.cons_append] at h
    rw [h]
    ring

lemma cyclic_delta_sum (f : Vertex → ℝ) (P : List Vertex) :
    ((edges P).map fun e => f e.2 - f e.1).sum = 0 := by
  cases P with
  | nil => rfl
  | cons a P =>
    rw [← pathEdges_loop]
    simpa using path_delta_sum f a a P

lemma centered_sum (L : List (α × α)) (f g : α → ℝ) (m : ℝ) :
    (L.map fun e => f e.1 * (g e.2 - g e.1)).sum =
      (L.map fun e => (f e.1 - m) * (g e.2 - g e.1)).sum +
        m * (L.map fun e => g e.2 - g e.1).sum := by
  induction L with
  | nil => simp
  | cons e L ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring

lemma face_xy_bound (a b : Vertex) (h : face a b) :
    |(intCoord b 0 : ℝ) - intCoord a 0| + |(intCoord b 1 : ℝ) - intCoord a 1| ≤ 1 := by
  obtain ⟨i, hi, hrest⟩ := h
  change (intCoord a i - intCoord b i).natAbs = 1 at hi
  have hstep : |(intCoord b i : ℝ) - intCoord a i| = 1 := by
    have hi' : |intCoord a i - intCoord b i| = (1 : ℤ) := by
      rw [← Int.natCast_natAbs, hi]
      rfl
    have hr : |(intCoord a i : ℝ) - intCoord b i| = 1 := by exact_mod_cast hi'
    simpa only [abs_sub_comm] using hr
  have heq : ∀ j : Fin 3, j ≠ i → (intCoord b j : ℝ) - intCoord a j = 0 := by
    intro j hj
    have he : intCoord b j = intCoord a j := (hrest j hj).symm
    rw [he, sub_self]
  by_cases hi₀ : i = 0
  · subst i
    rw [hstep, heq 1 (by decide)]
    norm_num
  · by_cases hi₁ : i = 1
    · subst i
      rw [hstep, heq 0 (by decide)]
      norm_num
    · rw [heq 0 (Ne.symm hi₀), heq 1 (Ne.symm hi₁)]
      norm_num

lemma coordinate_variation_budget (P : List Vertex) (hP : closed P) :
    cyclicVariation (fun a => (intCoord a 0 : ℝ)) P +
      cyclicVariation (fun a => (intCoord a 1 : ℝ)) P ≤ P.length := by
  unfold cyclicVariation
  rw [← List.sum_map_add]
  calc
    _ ≤ ((edges P).map fun _ => (1 : ℝ)).sum :=
      List.sum_le_sum (fun e he => face_xy_bound e.1 e.2 ((closed_iff_edges P).mp hP e he))
    _ = (P.length : ℝ) := by simp [length_edges]

lemma cyclicVariation_center (f : Vertex → ℝ) (P : List Vertex) (hne : P ≠ []) :
    ∃ m : ℝ, ∀ a ∈ P, |f a - m| ≤ cyclicVariation f P / 4 := by
  obtain ⟨b,hb,hmax⟩ : ∃ b ∈ P, ∀ a ∈ P, f a ≤ f b := by
    cases hm : P.argmax f with
    | none => exact (hne (List.argmax_eq_none.mp hm)).elim
    | some b => exact ⟨b, List.argmax_mem hm, fun a ha => List.le_of_mem_argmax ha hm⟩
  obtain ⟨a,ha,hmin⟩ : ∃ a ∈ P, ∀ b ∈ P, f a ≤ f b := by
    cases hm : P.argmin f with
    | none => exact (hne (List.argmin_eq_none.mp hm)).elim
    | some a => exact ⟨a, List.argmin_mem hm, fun b hb => List.le_of_mem_argmin hb hm⟩
  have hspan := cyclicVariation_span f P a b ha hb
  have hab : 0 ≤ f b - f a := sub_nonneg.mpr (hmax a ha)
  rw [abs_of_nonneg hab] at hspan
  refine ⟨(f a + f b)/2, ?_⟩
  intro z hz
  have hlo := hmin z hz
  have hhi := hmax z hz
  apply abs_le.mpr
  constructor <;> linarith

lemma abs_sum_map_le (L : List α) (f : α → ℝ) :
    |(L.map f).sum| ≤ (L.map fun a => |f a|).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (le_refl _) ih)

end SFLean.Full.W.RTW080
