module

public import SFLean.W.RTW022.EdgeGeometry

@[expose] public section

namespace SFLean.Full.W.RTW022

open SFLean.Full.Routes

theorem cycle_edge_sum {K : ℕ} {A : Type*} [AddCommMonoid A]
    (f : Cell K × Cell K → A) (P : List (Cell K)) :
    ((edges P).map f).sum =
      ((cycles P).map fun c => ((edges c).map f).sum).sum := by
  have hs (L : List (List (Cell K))) :
      ((L.flatMap edges).map f).sum =
        (L.map fun c => ((edges c).map f).sum).sum := by
    induction L with
    | nil => rfl
    | cons c L ih => simp [ih]
  exact ((cycles_edges_perm P).map f).sum_eq.symm.trans (hs _)

theorem sum_divisible_quotients {α : Type*} (L : List α) (f : α → ℤ) (k : ℤ)
    (_hk : 0 < k) (h : ∀ x ∈ L, k ∣ f x) :
    (L.map f).sum / k = (L.map fun x => f x / k).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Int.add_ediv_of_dvd_left (h x (by simp)), ih (fun y hy => h y (by simp [hy]))]

theorem cycles_homology {K : ℕ} (hK : 3 ≤ K) (P : List (Cell K))
    (hc : closed P) (i : Fin 3) :
    homology P i = ((cycles P).map fun c => homology c i).sum := by
  have hf (c : List (Cell K)) (hc' : c ∈ cycles P) (e : Cell K × Cell K)
      (he : e ∈ edges c) : face e.1 e.2 := by
    apply edge_face hc
    apply (cycles_edges_perm P).mem_iff.mp
    exact List.mem_flatMap.mpr ⟨c, hc', he⟩
  simp only [homology, show K ≠ 0 by omega, ite_false]
  rw [cycle_edge_sum (fun e => intCoord (stepDelta e.1 e.2) i) P]
  apply sum_divisible_quotients
  · exact_mod_cast (by omega : 0 < K)
  · intro c hc'
    exact step_sum_divisible hK c (hf c hc') i

theorem cycles_area (P : List Vertex) :
    area P = ((cycles P).map area).sum :=
  cycle_edge_sum (fun e => (intCoord e.1 0 : ℝ) *
    ((intCoord e.2 1 : ℝ) - (intCoord e.1 1 : ℝ))) P

theorem two_step_area (P : List Vertex) (hc : closed P) (hl : P.length = 2) :
    area P = 0 := by
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hl
  apply area_two
  simpa [closed, atCell] using hc 0 (by simp)

theorem two_step_homology {K : ℕ} (hK : 3 ≤ K) (P : List (Cell K))
    (hl : P.length = 2) (i : Fin 3) : homology P i = 0 := by
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hl
  simp [homology, show K ≠ 0 by omega, edges, step_reverse hK x y i]

theorem CycleFunctionalsStatement_holds : SFLean.Full.Routes.CycleFunctionalsStatement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K P hK hc i
    exact cycles_homology hK P hc i
  · intro P _
    exact cycles_area P
  · exact two_step_area
  · intro K P hK _ hl i
    exact two_step_homology hK P hl i

end SFLean.Full.W.RTW022
