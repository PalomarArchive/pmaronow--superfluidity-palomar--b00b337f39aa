module

public import SFLean.W.LTX044.Tables

@[expose] public section

noncomputable section
open Set
open scoped Classical
namespace SFLean.Full.W.LTX044
open SFLean.Full.Torus SFLean.Full.Defs.Paths

theorem distance_symm (p : SlabParams) (x y : Torus (side p)) :
    torusDistance (side p) x y = torusDistance (side p) y x := by
  simp only [torusDistance, dist_comm]

theorem exposed_frozen (p : SlabParams) (z : Marked p) (i : Row p)
    (hi : i ∉ rows p (expose p z)) :
    (expose p z).2.2.2 i = Sum.inr (z.1.2.1.val i, pathOf p z.1 i) := by
  change i ∉ retained p z.2 at hi
  simp [expose, hi]

theorem frozenPath_exposed (p : SlabParams) (z : Marked p) (i : Row p)
    (hi : i ∉ rows p (expose p z)) :
    frozenPath p (expose p z) i = pathOf p z.1 i := by
  unfold frozenPath
  rw [exposed_frozen p z i hi]

theorem exposed_tag_not_retained (p : SlabParams) (z : Marked p)
    (i j : Row p) (η : RowPath p)
    (h : (expose p z).2.2.2 i = Sum.inr (j, η)) : i ∉ rows p (expose p z) := by
  intro hi
  change i ∈ retained p z.2 at hi
  simp [expose, hi] at h

theorem matching_slot (p : SlabParams) (E : Exposed p) (hE : attained p E)
    (π : Equiv.Perm (Row p)) (hπ : matchesFrozen p E π)
    (i : Row p) (hi : i ∈ rows p E) : π i ∈ slots p E := by
  obtain ⟨z, hz, rfl⟩ := hE
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro k η htag
  have hk := exposed_tag_not_retained p z k (π i) η htag
  have he : k = i := π.injective (hπ k (π i) η htag)
  exact hk (he.symm ▸ hi)

theorem retained_pair_avoidance (hr : RangeStatement) (hd : DistantAvoidanceStatement)
    (hh : HalfRangeStatement) (hc : LocalChartStatement)
    (p : SlabParams) (hp : standing p) (E : Exposed p) (hE : attained p E)
    (π : Equiv.Perm (Row p)) (hπ : matchesFrozen p E π)
    (ω : Row p → RowPath p)
    (hω : ∀ i ∈ rows p E, ω i ∈ permitted p E i (π i))
    (hcheck : pairCheck p E ω) (i k : Row p)
    (hi : i ∈ rows p E) (hk : k ∈ rows p E) (hne : i ≠ k) :
    ∀ s : Time, r p < torusDistance (side p) (ω i s) (ω k s) := by
  have ordered (a b : Row p) (ha : a ∈ rows p E) (hb : b ∈ rows p E)
      (hab : a < b) :
      ∀ s : Time, r p < torusDistance (side p) (ω a s) (ω b s) := by
    by_cases hdist : cellDist p (anchor p E a) (anchor p E b) ≤ 123
    · exact hcheck a ha b hb hab hdist
    · exact hd hr hh hc p hp E (attained_validTables p E hE) a ha b hb
        (by omega) (π a) (matching_slot p E hE π hπ a ha)
        (π b) (matching_slot p E hE π hπ b hb) (ω a) (hω a ha) (ω b) (hω b hb)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ordered i k hi hk hlt
  · intro s
    rw [distance_symm]
    exact ordered k i hk hi hlt s

theorem SurvivalFactorizationBridgeStatement_holds :
    SFLean.Full.Torus.SurvivalFactorizationBridgeStatement := by
  intro hr hd hh hc p hp E hE π hπ ω hω hfrozen
  constructor
  · intro hvalid i hi k hk hik hdist s
    exact hvalid.1 s i k (ne_of_lt hik)
  · intro hcheck
    obtain ⟨z, hz, he⟩ := hE
    subst E
    have hf (i : Row p) (hi : i ∉ rows p (expose p z)) :
        ω i = pathOf p z.1 i :=
      (hfrozen i hi).trans (frozenPath_exposed p z i hi)
    have hperm (i : Row p) (hi : i ∉ rows p (expose p z)) :
        π i = z.1.2.1.val i :=
      hπ i _ _ (exposed_frozen p z i hi)
    refine ⟨?_, ?_⟩
    · intro s i k hne
      change r p < torusDistance (side p) (ω i s) (ω k s)
      by_cases hi : i ∈ rows p (expose p z)
      · by_cases hk : k ∈ rows p (expose p z)
        · exact retained_pair_avoidance hr hd hh hc p hp (expose p z)
            ⟨z, hz, rfl⟩ π hπ ω hω hcheck i k hi hk hne s
        · rw [hf k hk]
          exact (hω i hi).2.2 k _ _ (exposed_frozen p z k hk) s
      · by_cases hk : k ∈ rows p (expose p z)
        · rw [distance_symm, hf i hi]
          exact (hω k hk).2.2 i _ _ (exposed_frozen p z i hi) s
        · rw [hf i hi, hf k hk]
          exact hz.1.1 s i k hne
    · intro i
      change ω i zeroTime = z.1.1.1 i ∧ ω i oneTime = z.1.1.2 (π i)
      by_cases hi : i ∈ rows p (expose p z)
      · exact ⟨(hω i hi).1.1, (hω i hi).2.1.1⟩
      · rw [hf i hi, hperm i hi]
        exact hz.1.2 i

end SFLean.Full.W.LTX044
