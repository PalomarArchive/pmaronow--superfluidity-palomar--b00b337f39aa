module

public import SFLean.W.RTW065.Geometry
public import Mathlib.Algebra.Order.BigOperators.Group.List

@[expose] public section

noncomputable section
open scoped BigOperators Classical
namespace SFLean.Full.W.RTW065
open SFLean.Full.Routes

theorem hardTest_nonneg (R : ℕ) (Q : List Vertex) (x : Vertex) :
    0 ≤ hardTest R Q x := Nat.cast_nonneg _

theorem softTest_nonneg (Rc : ℕ) (Q : List Vertex) (x : Vertex) :
    0 ≤ softTest Rc Q x := by
  exact List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨y,hy,rfl⟩; positivity)

theorem hardTest_near (R : ℕ) (Q : List Vertex) (v a : Vertex) (hva : dist v a ≤ 3) :
    hardTest R Q v ≤ hardTest (R+3) Q a := by
  have himp (y : Vertex) (hy : dist v y ≤ R) : dist a y ≤ R+3 := by
    have := dist_triangle a v y
    rw [dist_comm a v] at this
    omega
  unfold hardTest
  induction Q with
  | nil => simp
  | cons y Q ih =>
    by_cases hv : dist v y ≤ R
    · have ha := himp y hv
      simpa [hv, ha] using add_le_add ih (show (1:ℝ) ≤ 1 from le_rfl)
    · by_cases ha : dist a y ≤ R+3
      · simp [hv, ha]
        exact ih.trans (by norm_cast; omega)
      · simpa [hv, ha] using ih

theorem softTest_near (Rc : ℕ) (Q : List Vertex) (v a : Vertex) (hva : dist v a ≤ 3) :
    softTest Rc Q v ≤ Real.exp (3/(Rc:ℝ)) * softTest Rc Q a := by
  unfold softTest
  rw [← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro y hy
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hdist := dist_triangle a v y
  rw [dist_comm a v] at hdist
  have hdist' : (dist a y : ℝ) ≤ 3 + (dist v y : ℝ) := by
    exact_mod_cast (by omega : dist a y ≤ 3+dist v y)
  calc
    -(dist v y : ℝ) / Rc ≤ (3 - (dist a y : ℝ)) / Rc :=
      div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    _ = 3/(Rc:ℝ) + -(dist a y : ℝ)/Rc := by ring

theorem foldl_min_mem (L : List ℕ) (a : ℕ) : L.foldl min a ∈ a :: L := by
  induction L generalizing a with
  | nil => simp
  | cons b L ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases List.mem_cons.mp (ih (min a b)) with h | h
    · rw [h]
      omega
    · exact Or.inr (Or.inr h)

theorem cast_foldl_min (L : List ℕ) (a : ℕ) :
    ((L.foldl min a : ℕ) : ℝ) = (L.flatMap fun n : ℕ => [(n:ℝ)]).foldl min (a:ℝ) := by
  induction L generalizing a with
  | nil => rfl
  | cons b L ih =>
    simpa only [List.foldl_cons, List.flatMap_cons, List.singleton_append, Nat.cast_min]
      using ih (min a b)

theorem sum_map_flatMap {α β : Type*} (L : List α) (h : α → List β) (f : β → ℝ) :
    ((L.flatMap h).map f).sum = (L.map fun a => ((h a).map f).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

theorem softContact_le_tests (Rc : ℕ) (P Q : List Vertex) :
    softContact Rc P Q ≤ (P.map (softTest Rc Q)).sum := by
  by_cases hQ : Q = []
  · rw [softContact, ite_eq_left hQ]
    exact List.sum_nonneg (by
      simp only [List.mem_map]
      rintro _ ⟨v,hv,rfl⟩
      exact softTest_nonneg _ _ _)
  rw [softContact, ite_eq_right hQ]
  apply List.sum_le_sum
  intro v hv
  change Real.exp (-(List.foldl min (dist v (atCell Q 0):ℝ)
    ((Q.map (dist v)).flatMap (fun n:ℕ => [(n:ℝ)]))) / Rc) ≤ _
  rw [← cast_foldl_min]
  have hhead : atCell Q 0 ∈ Q := by
    cases Q with
    | nil => contradiction
    | cons a L => simp [atCell]
  have hmin := foldl_min_mem (Q.map (dist v)) (dist v (atCell Q 0))
  have hm : (Q.map (dist v)).foldl min (dist v (atCell Q 0)) ∈ Q.map (dist v) := by
    rcases List.mem_cons.mp hmin with h | h
    · rw [h]
      exact List.mem_map.mpr ⟨_,hhead,rfl⟩
    · exact h
  obtain ⟨y,hy,heq⟩ := List.mem_map.mp hm
  rw [← heq]
  apply List.single_le_sum (l := Q.map fun y => Real.exp (-(dist v y:ℝ)/Rc))
  · simp only [List.mem_map]
    rintro _ ⟨z,hz,rfl⟩
    positivity
  · exact List.mem_map.mpr ⟨y,hy,rfl⟩

theorem sum_map_finRange (n : ℕ) (f : Fin n → ℝ) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  congr 1
  ext i
  simp

theorem sum_map_range (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  rw [← List.sum_toFinset _ (List.nodup_range (n := n))]
  congr 1
  ext i
  simp

theorem polygon_expansion (H : ℕ) (x : Vertex) (ω : AreaSeed H) :
    polygon H x ω = (List.finRange 4).flatMap (fun b =>
      (List.range (H/64)).flatMap fun s =>
        ((refine (areaBase H ω b s) (areaBase H ω b (s+1))).dropLast).map
          (translate (areaRoot H x ω))) := by
  simp [polygon, areaSegment, Routes.segment, List.map_flatMap]

theorem encounter_eq_tests (R : ℕ) (P Q : List Vertex) :
    (encounter R P Q : ℝ) = (P.map (hardTest R Q)).sum := by
  induction P with
  | nil => simp [encounter]
  | cons a P ih => simpa [encounter, hardTest] using ih

theorem polygon_weight_bound (H : ℕ) (x : Vertex) (ω : AreaSeed H)
    (f g : Vertex → ℝ) (hg : ∀ v, 0 ≤ g v)
    (hfg : ∀ v a, dist v a ≤ 3 → f v ≤ g a) :
    ((polygon H x ω).map f).sum ≤ 10 * ∑ b : Fin 4, ∑ s ∈ Finset.range (H/64+1),
      g (translate (areaRoot H x ω) (areaBase H ω b s)) := by
  rw [polygon_expansion, sum_map_flatMap, sum_map_finRange, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b hb
  rw [sum_map_flatMap, sum_map_range, Finset.mul_sum]
  calc
    _ ≤ ∑ s ∈ Finset.range (H/64), 10 * g (translate (areaRoot H x ω) (areaBase H ω b s)) := by
      apply Finset.sum_le_sum
      intro s hs
      have hs' : s < H/64 := Finset.mem_range.mp hs
      have hstep := areaBase_step H ω b s hs'
      have hlen := refine_length_le _ _ 3 hstep
      have hlen' : ((refine (areaBase H ω b s) (areaBase H ω b (s+1))).dropLast).length ≤ 10 :=
        (List.dropLast_sublist _).length_le.trans hlen
      simp only [List.map_map, Function.comp_def]
      calc
        _ ≤ (((refine (areaBase H ω b s) (areaBase H ω b (s+1))).dropLast).length : ℝ) *
            g (translate (areaRoot H x ω) (areaBase H ω b s)) := by
          have hsum := List.sum_le_length_nsmul
            (((refine (areaBase H ω b s) (areaBase H ω b (s+1))).dropLast).map
              (fun v => f (translate (areaRoot H x ω) v)))
            (g (translate (areaRoot H x ω) (areaBase H ω b s))) (by
              intro z hz
              simp only [List.mem_map] at hz
              obtain ⟨v,hv,rfl⟩ := hz
              apply hfg
              rw [dist_translate]
              exact refine_dist_start _ _ _ 3 hstep (List.mem_of_mem_dropLast hv))
          simpa only [List.length_map, nsmul_eq_mul] using hsum
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hlen') (hg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (by
      intro s hs hn
      exact mul_nonneg (by norm_num) (hg _))

end SFLean.Full.W.RTW065
