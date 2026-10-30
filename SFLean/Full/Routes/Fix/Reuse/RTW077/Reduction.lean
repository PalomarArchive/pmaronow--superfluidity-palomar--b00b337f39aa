module

-- Reused proof work from RTW077.
public import SFLean.Full.Routes.Fix.Reuse.RTW077.ArcCounting
public import SFLean.Full.Routes.Fix.Reuse.RTW077.ComponentSpan
public import SFLean.Full.Routes.Fix.Reuse.RTW077.SegmentSupport

@[expose] public section

noncomputable section

open scoped Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW077

open SFLean.Full.Routes

/-- The remaining geometric inputs for the frozen removed-arc node. -/
theorem areaRemovedArc_of_suffix_and_segment_geometry
    (hsuffix : AreaSuffixInvariantStatement) (hspan : ComponentSpanStatement)
    (hcap : ∀ H, 2 ^ 14 ≤ H → ∀ x (ω : AreaSeed H) (b : Fin 4) (u : ℤ),
      ((areaSegment H x ω b).filter fun z => intCoord z 0 = u).length ≤ 5)
    (hbetween : ∀ H, 2 ^ 14 ≤ H → ∀ x (ω : AreaSeed H) (b : Fin 4),
      ∀ a c, a ≤ c → c < (areaSegment H x ω b).length → ∀ r, a ≤ r → r ≤ c →
        min (intCoord (atCell (areaSegment H x ω b) a) 0)
            (intCoord (atCell (areaSegment H x ω b) c) 0) ≤
          intCoord (atCell (areaSegment H x ω b) r) 0 ∧
        intCoord (atCell (areaSegment H x ω b) r) 0 ≤
          max (intCoord (atCell (areaSegment H x ω b) a) 0)
            (intCoord (atCell (areaSegment H x ω b) c) 0)) :
    AreaRemovedArcStatement := by
  intro H hH x B ω hpass b t ht
  let P := areaSegment H x ω b
  obtain ⟨i, hi, G, hgood, hW⟩ := hsuffix H hH x B ω hpass b t ht
  dsimp only
  intro k ks hbad
  rw [hW] at hbad ⊢
  apply removed_arc_of_good_prefix B G P i k ks (fun z => intCoord z 0)
    hgood (hcap H hH x ω b) (hbetween H hH x ω b) hbad
  have hvisit := last_component_visit B (G ++ P.drop i) k ks hbad
  have hklen : k < (G ++ P.drop i).length := hvisit.1
  have hkB : atCell (G ++ P.drop i) k ∈ B := hvisit.2.1.1
  have hkG := badIndex_in_suffix B G P i k hgood hkB
  let a := i + (k - G.length)
  have ha : a < P.length := by
    simp only [List.length_append, List.length_drop] at hklen
    dsimp [a]
    omega
  have he : atCell (G ++ P.drop i) k = atCell P a := atCell_append_drop G P i k hkG
  have hn : 0 < H / 64 := by
    have hH' : 16384 ≤ H := by simpa using hH
    omega
  have hf : (component 1 B (atCell (G ++ P.drop i) k)).Finite := by
    rw [he]
    apply areaSegment_component_finite H hn x B ω hpass b (atCell P a)
    · rw [atCell_eq_getElem P a ha]
      exact List.getElem_mem ha
    · exact he ▸ hkB
  intro y hy z hz
  exact finite_component_coordinate_span hspan B _ hkB hf y hy z hz 0

end SFLean.Full.Routes.Fix.Reuse.RTW077
