module

-- Reused proof work from RTW026.
public import SFLean.Full.Routes.GeometryNodes
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace SFLean.Full.Routes.Fix.Reuse.RTW026

open SFLean.Full.Routes

def pathSum {α : Type*} (g : α → α → ℝ) (a b : α) : List α → ℝ
  | [] => g a b
  | c :: l => g a c + pathSum g c b l

def cyclicSum {α : Type*} (g : α → α → ℝ) (P : List α) : ℝ :=
  ((P.zip (P.drop 1 ++ P.take 1)).map fun e => g e.1 e.2).sum

theorem zip_pathSum {α : Type*} (g : α → α → ℝ) (a b : α) (l : List α) :
    (((a :: l).zip (l ++ [b])).map fun e => g e.1 e.2).sum = pathSum g a b l := by
  induction l generalizing a with
  | nil => simp [pathSum]
  | cons c l ih => simpa [pathSum] using congrArg (g a c + ·) (ih c)

theorem cyclicSum_cons {α : Type*} (g : α → α → ℝ) (a : α) (l : List α) :
    cyclicSum g (a :: l) = pathSum g a a l := by
  simpa [cyclicSum] using zip_pathSum g a a l

theorem pathSum_delta {α : Type*} (f : α → ℝ) (a b : α) (l : List α) :
    pathSum (fun x y => f y - f x) a b l = f b - f a := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => simp [pathSum, ih]

theorem cyclicSum_delta {α : Type*} (f : α → ℝ) (P : List α) :
    cyclicSum (fun x y => f y - f x) P = 0 := by
  cases P with
  | nil => rfl
  | cons a l => simp [cyclicSum_cons, pathSum_delta]

theorem pathSum_abs_bound {α : Type*} (f : α → ℝ) (a b : α) (l : List α) :
    |f a - f b| ≤ pathSum (fun x y => |f x - f y|) a b l := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons c l ih =>
    have h := ih c
    have ht := abs_sub_le (f a) (f c) (f b)
    simp only [pathSum]
    linarith

theorem pathSum_endpoint {α : Type*} (f : α → ℝ) (a b c : α) (l : List α) :
    pathSum (fun x y => |f x - f y|) a b l ≤
      pathSum (fun x y => |f x - f y|) a c l + |f c - f b| := by
  induction l generalizing a with
  | nil => exact abs_sub_le (f a) (f c) (f b)
  | cons d l ih =>
    have h := ih d
    simp only [pathSum]
    linarith

theorem pathSum_visit {α : Type*} (f : α → ℝ) (a b x : α) (l : List α)
    (hx : x ∈ l) :
    |f a - f x| + |f x - f b| ≤ pathSum (fun u v => |f u - f v|) a b l := by
  induction l generalizing a with
  | nil => simp at hx
  | cons c l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · have h := pathSum_abs_bound f x b l
      simp only [pathSum]
      linarith
    · have h := ih c hx
      have ht := abs_sub_le (f a) (f c) (f x)
      simp only [pathSum]
      linarith

theorem cyclicSum_span {α : Type*} (f : α → ℝ) (P : List α)
    (x : α) (hx : x ∈ P) (y : α) (hy : y ∈ P) :
    2 * |f x - f y| ≤ cyclicSum (fun u v => |f u - f v|) P := by
  induction P with
  | nil => simp at hx
  | cons a l ih =>
    rw [cyclicSum_cons]
    rcases List.mem_cons.mp hx with hxa | hxl
    · subst x
      rcases List.mem_cons.mp hy with hya | hyl
      · subst y
        simpa using pathSum_abs_bound f a a l
      · have h := pathSum_visit f a a y l hyl
        rw [abs_sub_comm (f y) (f a)] at h
        linarith
    · rcases List.mem_cons.mp hy with hya | hyl
      · subst y
        have h := pathSum_visit f a a x l hxl
        rw [abs_sub_comm (f a) (f x)] at h
        linarith
      · have h := ih hxl hyl
        cases l with
        | nil => simp at hxl
        | cons b t =>
          rw [cyclicSum_cons] at h
          have he := pathSum_endpoint f b b a t
          simp only [pathSum]
          linarith

theorem pathSum_translate {α : Type*} (f g : α → ℝ) (c : ℝ)
    (a b : α) (l : List α) :
    pathSum (fun u v => (f u - c) * (g v - g u)) a b l =
      pathSum (fun u v => f u * (g v - g u)) a b l - c * (g b - g a) := by
  induction l generalizing a with
  | nil => simp only [pathSum]; ring
  | cons d l ih => simp only [pathSum, ih]; ring

theorem cyclicSum_translate {α : Type*} (f g : α → ℝ) (c : ℝ) (P : List α) :
    cyclicSum (fun u v => (f u - c) * (g v - g u)) P =
      cyclicSum (fun u v => f u * (g v - g u)) P := by
  cases P with
  | nil => rfl
  | cons a l => simp [cyclicSum_cons, pathSum_translate]

theorem abs_sum_map_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, |f x| ≤ g x) : |(l.map f).sum| ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have hl := ih (fun y hy => h y (by simp [hy]))
    simpa using (abs_add_le (f x) (l.map f).sum).trans (add_le_add hx hl)

theorem cyclicSum_area_bound {α : Type*} (f g : α → ℝ) (P : List α) :
    |cyclicSum (fun u v => f u * (g v - g u)) P| ≤
      cyclicSum (fun u v => |f u - f v|) P *
        cyclicSum (fun u v => |g u - g v|) P / 4 := by
  classical
  by_cases hp : P = []
  · simp [hp, cyclicSum]
  have hn : P.toFinset.Nonempty := by
    simpa using hp
  obtain ⟨a, ha, hmin⟩ := P.toFinset.exists_min_image f hn
  obtain ⟨b, hb, hmax⟩ := P.toFinset.exists_max_image f hn
  have ha' : a ∈ P := by simpa using ha
  have hb' : b ∈ P := by simpa using hb
  let c := (f a + f b) / 2
  let V := cyclicSum (fun u v => |f u - f v|) P
  have hspan : 2 * |f b - f a| ≤ V := cyclicSum_span f P b hb' a ha'
  have hcenter : ∀ x ∈ P, |f x - c| ≤ V / 4 := by
    intro x hx
    have hlo := hmin x (by simpa using hx)
    have hhi := hmax x (by simpa using hx)
    have hab := hmax a ha
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hspan
    apply abs_le.mpr
    dsimp [c]
    constructor <;> linarith
  rw [← cyclicSum_translate f g c P]
  have hsum := abs_sum_map_le (P.zip (P.drop 1 ++ P.take 1))
    (fun e => (f e.1 - c) * (g e.2 - g e.1))
    (fun e => (V / 4) * |g e.1 - g e.2|) (by
      intro e he
      have he' : e.1 ∈ P := (List.of_mem_zip he).1
      rw [abs_mul, abs_sub_comm (g e.2) (g e.1)]
      exact mul_le_mul_of_nonneg_right (hcenter e.1 he') (abs_nonneg _))
  rw [List.sum_map_mul_left] at hsum
  change |cyclicSum (fun u v => (f u - c) * (g v - g u)) P| ≤
    V * cyclicSum (fun u v => |g u - g v|) P / 4
  dsimp only [cyclicSum] at *
  nlinarith

end SFLean.Full.Routes.Fix.Reuse.RTW026
