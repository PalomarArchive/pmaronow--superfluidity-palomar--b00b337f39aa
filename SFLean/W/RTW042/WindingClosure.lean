module

public import SFLean.W.RTW042.Refinement

@[expose] public section

noncomputable section
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW042

lemma winding_project_endpoints (K : ℕ) (ω : WindingSeed K) :
    project K (windingBase K ω K) = project K (windingBase K ω 0) := by
  unfold project
  congr 1
  funext i
  fin_cases i <;> simp [windingBase, position, intCoord, ofInt]

lemma winding_closed (K : ℕ) (hK : 20 ≤ K) (ω : WindingSeed K) :
    closed (winding K ω) := by
  obtain ⟨hc,hh,hl⟩ := segment_chain_data
    (fun x y => face (project K x) (project K y)) K (windingBase K ω)
    (fun s hs => winding_refine_data K hK ω s hs)
  change (windingLift K ω).IsChain
    (fun x y => face (project K x) (project K y)) at hc
  change (windingLift K ω).head? = some (windingBase K ω 0) at hh
  change (windingLift K ω).getLast? = some (windingBase K ω K) at hl
  have hend : (windingLift K ω).dropLast ++ [windingBase K ω K] = windingLift K ω :=
    List.dropLast_append_getLast? _ (by rw [hl]; rfl)
  have hmap : (winding K ω ++ [project K (windingBase K ω 0)]).IsChain face := by
    have h := List.isChain_map_of_isChain (project K) (fun _ _ h => h) hc
    rw [← hend, List.map_append, List.map_singleton, winding_project_endpoints] at h
    exact h
  have hlen : 1 < (windingLift K ω).length := by
    have h := (winding_length_bounds K ω).1
    simp only [winding, List.length_map, List.length_dropLast] at h
    omega
  have hhead : (winding K ω).head? = some (project K (windingBase K ω 0)) := by
    simp only [winding, List.head?_map, List.head?_dropLast, ite_eq_left hlen, hh,
      Option.map_some]
  exact closed_of_chain _ _ hmap hhead

theorem WindingClosureStatement_holds : SFLean.Full.Routes.WindingClosureStatement := by
  intro K hK ω
  exact ⟨winding_closed K hK ω, winding_length_bounds K ω⟩

end SFLean.Full.W.RTW042
