module

public import SFLean.W.RTW046.Segments

@[expose] public section

noncomputable section
namespace SFLean.Full.W.RTW046
open SFLean.Full.Routes

def joinedBase (n : ℕ) (b c : ℕ → Vertex) (s : ℕ) : Vertex :=
  if s < n then b s else c (s-n)

lemma joinedBase_left {n : ℕ} {b c : ℕ → Vertex} (h : b n = c 0)
    {s : ℕ} (hs : s ≤ n) : joinedBase n b c s = b s := by
  unfold joinedBase
  split_ifs with hh
  · rfl
  · have he : s = n := by omega
    simp [he, h]

lemma joinedBase_right (n : ℕ) (b c : ℕ → Vertex) (s : ℕ) :
    joinedBase n b c (n+s) = c s := by
  simp [joinedBase]

lemma segment_congr (n : ℕ) (b c : ℕ → Vertex) (h : ∀ s ≤ n, b s = c s) :
    segment n b = segment n c := by
  unfold Routes.segment
  congr 1
  · apply List.flatMap_congr
    intro s hs
    rw [h s (by have := List.mem_range.mp hs; omega),
      h (s+1) (by have := List.mem_range.mp hs; omega)]
  · rw [h n (by omega)]

lemma segment_append (n m : ℕ) (b : ℕ → Vertex) :
    segment (n+m) b = (segment n b).dropLast ++ segment m (fun s => b (n+s)) := by
  rw [segment_dropLast]
  simp only [Routes.segment, List.range_add,
    List.flatMap_append, List.flatMap_map, List.append_assoc,
    Nat.add_assoc]

lemma segment_join (n : ℕ) (b c : ℕ → Vertex) (h : b n = c 0) :
    segment (n+n) (joinedBase n b c) = (segment n b).dropLast ++ segment n c := by
  rw [segment_append]
  have hl := segment_congr n (joinedBase n b c) b (fun s hs => joinedBase_left h hs)
  have hr := segment_congr n (fun s => joinedBase n b c (n+s)) c
    (fun s _ => joinedBase_right n b c s)
  rw [hl, hr]

end SFLean.Full.W.RTW046
