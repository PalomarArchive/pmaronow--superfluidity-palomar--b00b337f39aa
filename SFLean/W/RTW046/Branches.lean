module

public import SFLean.W.RTW046.Segments

@[expose] public section

noncomputable section
namespace SFLean.Full.W.RTW046
open SFLean.Full.Routes

lemma segment_up_nodup (n : ℕ) (b : ℕ → Vertex)
    (hb : ∀ s ≤ n, intCoord (b s) 0 = (s:ℤ)) : (segment n b).Nodup := by
  apply segment_nodup n b (fun z => intCoord z 0) hb
  intro s hs z hz
  apply refine_levels _ _ _ hz
  rw [hb s (by omega), hb (s+1) (by omega)]
  simp

lemma segment_down_nodup (n : ℕ) (b : ℕ → Vertex)
    (hb : ∀ s ≤ n, intCoord (b s) 0 = (n:ℤ)-s) : (segment n b).Nodup := by
  apply segment_nodup n b (fun z => (n:ℤ)-intCoord z 0)
  · intro s hs
    rw [hb s hs]
    omega
  · intro s hs z hz
    have hh : |intCoord (b (s+1)) 0-intCoord (b s) 0| = 1 := by
      rw [hb s (by omega), hb (s+1) (by omega)]
      simp
    rcases refine_levels _ _ hh hz with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h])

lemma separated_loop_nodup (n : ℕ) (hn : 3 ≤ n) (b c : ℕ → Vertex)
    (hb : ∀ s ≤ n, intCoord (b s) 0 = (s:ℤ))
    (hc : ∀ s ≤ n, intCoord (c s) 0 = (n:ℤ)-s)
    (hyb : ∀ s ≤ n, intCoord (b s) 1 ≤ -min (s:ℤ) ((n:ℤ)-s))
    (hyc : ∀ s ≤ n, min (s:ℤ) ((n:ℤ)-s) ≤ intCoord (c s) 1)
    (he0 : b 0 = c n) (hen : b n = c 0) :
    ((segment n b).dropLast ++ (segment n c).dropLast).Nodup := by
  rw [List.nodup_append']
  refine ⟨(segment_up_nodup n b hb).sublist (List.dropLast_sublist _),
    (segment_down_nodup n c hc).sublist (List.dropLast_sublist _), ?_⟩
  rw [List.disjoint_left]
  intro z hzb hzc
  obtain ⟨s, hs, hzs⟩ := mem_segment_dropLast.mp hzb
  obtain ⟨t, ht, hzt⟩ := mem_segment_dropLast.mp hzc
  have hs0 := hb s (by omega)
  have hs1 := hb (s+1) (by omega)
  have ht0 := hc t (by omega)
  have ht1 := hc (t+1) (by omega)
  have hys0 := hyb s (by omega)
  have hys1 := hyb (s+1) (by omega)
  have hyt0 := hyc t (by omega)
  have hyt1 := hyc (t+1) (by omega)
  have hxs := refine_bounds _ _ (List.mem_of_mem_dropLast hzs) 0
  have hxt := refine_bounds _ _ (List.mem_of_mem_dropLast hzt) 0
  have hys := refine_bounds _ _ (List.mem_of_mem_dropLast hzs) 1
  have hyt := refine_bounds _ _ (List.mem_of_mem_dropLast hzt) 1
  have hy : intCoord z 1 = 0 := by omega
  have hse : s = 0 ∨ s+1 = n := by omega
  have hte : t = 0 ∨ t+1 = n := by omega
  have hls : z = b s ∨ intCoord z 0 = intCoord (b (s+1)) 0 := by
    apply refine_levels _ _ _ (List.mem_of_mem_dropLast hzs)
    rw [hs0, hs1]
    simp
  have hlt : z = c t ∨ intCoord z 0 = intCoord (c (t+1)) 0 := by
    apply refine_levels _ _ _ (List.mem_of_mem_dropLast hzt)
    rw [ht0, ht1]
    simp
  rcases hse with rfl | hse <;> rcases hte with rfl | hte
  · omega
  · have hx : intCoord z 0 = 0 := by
      rcases hlt with hlt | hlt
      · have hzy := congrArg (fun v => intCoord v 1) hlt
        omega
      · omega
    have hz : z = b 0 := by rcases hls with hls | hls; exact hls; omega
    have hz' : z = c (t+1) := by simpa [hte] using hz.trans he0
    exact refine_endpoint_not_mem _ _ (hz' ▸ hzt)
  · have hx : intCoord z 0 = (n:ℤ) := by
      rcases hls with hls | hls
      · have hzy := congrArg (fun v => intCoord v 1) hls
        omega
      · omega
    have hz : z = c 0 := by rcases hlt with hlt | hlt; exact hlt; omega
    have hz' : z = b (s+1) := by simpa [hse] using hz.trans hen.symm
    exact refine_endpoint_not_mem _ _ (hz' ▸ hzs)
  · omega

end SFLean.Full.W.RTW046
