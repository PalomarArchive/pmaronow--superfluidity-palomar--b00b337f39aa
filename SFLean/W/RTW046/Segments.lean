module

public import SFLean.W.RTW046.Refinement

@[expose] public section

noncomputable section
namespace SFLean.Full.W.RTW046
open SFLean.Full.Routes

lemma segment_dropLast (n : ℕ) (b : ℕ → Vertex) :
    (segment n b).dropLast =
      (List.range n).flatMap (fun s => (refine (b s) (b (s+1))).dropLast) := by
  simp [Routes.segment]

lemma segment_last (n : ℕ) (b : ℕ → Vertex) : (segment n b).getLast? = some (b n) := by
  simp [Routes.segment]

lemma mem_segment_dropLast {n : ℕ} {b : ℕ → Vertex} {z : Vertex} :
    z ∈ (segment n b).dropLast ↔
      ∃ s < n, z ∈ (refine (b s) (b (s+1))).dropLast := by
  simp [segment_dropLast, List.mem_flatMap]

lemma segment_nodup (n : ℕ) (b : ℕ → Vertex) (f : Vertex → ℤ)
    (hb : ∀ s ≤ n, f (b s) = (s:ℤ))
    (hr : ∀ s < n, ∀ z ∈ refine (b s) (b (s+1)), z = b s ∨ f z = f (b (s+1))) :
    (segment n b).Nodup := by
  have hdis : ∀ s t, s < t → t < n →
      List.Disjoint (refine (b s) (b (s+1))).dropLast
        (refine (b t) (b (t+1))).dropLast := by
    intro s t hst ht
    rw [List.disjoint_left]
    intro z hzs hzt
    have hs : s < n := by omega
    have hls := hr s hs z (List.mem_of_mem_dropLast hzs)
    have hlt := hr t ht z (List.mem_of_mem_dropLast hzt)
    have hbs := hb s (by omega)
    have hbs' := hb (s+1) (by omega)
    have hbt := hb t (by omega)
    have hbt' := hb (t+1) (by omega)
    rcases hlt with rfl | hlt
    · have he : s+1 = t := by
        rcases hls with hls | hls <;> simp_all
        omega
      subst t
      exact refine_endpoint_not_mem _ _ hzs
    · rcases hls with rfl | hls <;> simp_all
      omega
  have hflat : ((List.range n).flatMap fun s =>
      (refine (b s) (b (s+1))).dropLast).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun s _ => (refine_nodup _ _).sublist (List.dropLast_sublist _), ?_⟩
    apply List.pairwise_lt_range.imp_of_mem
    intro s t hs ht hst
    exact hdis s t hst (List.mem_range.mp ht)
  unfold Routes.segment
  rw [List.nodup_append]
  refine ⟨hflat, by simp, ?_⟩
  intro z hz y hy hzy
  have hy' : y = b n := List.mem_singleton.mp hy
  subst y
  subst z
  obtain ⟨s, hs, hz⟩ := List.mem_flatMap.mp hz
  have hs' := List.mem_range.mp hs
  have hl := hr s hs' (b n) (List.mem_of_mem_dropLast hz)
  have hbn := hb n (by omega)
  have hbs := hb s (by omega)
  have hbs' := hb (s+1) (by omega)
  have he : s+1 = n := by
    rcases hl with hl | hl <;> simp_all
    omega
  subst n
  exact refine_endpoint_not_mem _ _ hz

end SFLean.Full.W.RTW046
