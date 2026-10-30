module

public import SFLean.W.RTW073.Homology
public import SFLean.Full.Routes.RouterNodes
public import Mathlib.Algebra.Order.BigOperators.Group.List

@[expose] public section

noncomputable section

namespace SFLean.Full.W.RTW073

open SFLean.Full.Routes
open scoped Classical

theorem positive_cycle {K : ℕ} (hK : 3 ≤ K) (P : List (Cell K))
    (hP : closed P) (hh : homology P 0 = 1) :
    ∃ c ∈ cycles P, 0 < homology c 0 := by
  by_contra h
  push Not at h
  have hs : ((cycles P).map fun c => homology c 0).sum ≤ 0 := by
    simpa using (List.sum_le_sum (g := fun _ => (0 : ℤ)) h)
  rw [← homology_cycles hK P hP 0, hh] at hs
  omega

theorem WindingSelectionStatement_holds : WindingSelectionStatement := by
  intro K hK P hP hh
  obtain ⟨d, hd, hdpos⟩ := positive_cycle hK P hP hh
  cases hf : (cycles P).find? (fun c => 0 < homology c 0) with
  | none =>
    have hnone := List.find?_eq_none.mp hf d hd
    simp [hdpos] at hnone
  | some c =>
    have hc := List.mem_of_find?_eq_some hf
    have hcpos : 0 < homology c 0 := by simpa using List.find?_some hf
    obtain ⟨hcc, hcn, hcl, hsub⟩ := (cycles_partition P hP).2.1 c hc
    have hcl3 : 3 ≤ c.length := by
      by_contra hlt
      have heq : c.length = 2 := by omega
      have hz := homology_two hK c heq 0
      omega
    obtain ⟨hroute, _, hcells, hhom⟩ :=
      CanonicalRotationStatement_holds K c (Or.inr hK) hcc hcn hcl3
    refine ⟨canonical c, ?_, hroute, ?_, ?_⟩
    · simp [selectWinding, hf]
    · rw [hcells]
      exact hsub
    · rw [hhom 0]
      omega

end SFLean.Full.W.RTW073
