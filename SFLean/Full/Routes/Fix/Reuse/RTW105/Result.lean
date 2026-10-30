module

-- Reused proof work from RTW105.
public import SFLean.Full.Routes.Fix.Reuse.RTW105.SpliceWalks

@[expose] public section

noncomputable section
open scoped Classical
open SFLean.Full.Routes

namespace SFLean.Full.Routes.Fix.Reuse.RTW105

theorem finite_shell_path (hs : ShellPathStatement) {C : Set Vertex}
    (hfin : C.Finite) (hc : connected 1 C) {a b : Vertex}
    (ha : a ∈ shell C) (hb : b ∈ shell C) :
    pathIn (shell C) a b (shellPath C a b) ∧
      (shellPath C a b).length ≤ 26*C.ncard := by
  have h := hs hfin.toFinset (by simpa using hc) a (by simpa using ha) b (by simpa using hb)
  simpa [← Set.ncard_eq_toFinset_card C hfin] using h

theorem splice_preserves (hs : ShellPathStatement) {B : Set Vertex} {W : List Vertex}
    {a b : Vertex} {k : ℕ} {ks : List ℕ} (hw : W.IsChain face)
    (ha : W.head? = some a) (hb : W.getLast? = some b)
    (hk : badIndices B W = k :: ks)
    (hfin : (component 1 B (atCell W k)).Finite)
    (haext : a ∈ exterior (component 1 B (atCell W k)))
    (hbext : b ∈ exterior (component 1 B (atCell W k))) :
    (spliceStep B W).IsChain face ∧ (spliceStep B W).head? = some a ∧
      (spliceStep B W).getLast? = some b := by
  let C := component 1 B (atCell W k)
  let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
  have hend := splice_shell_endpoints ((openWalk_iff_chain W).mpr hw) ha hb hk haext hbext
  change 1 ≤ k ∧ k ≤ j ∧ j+1 < W.length ∧
    atCell W (k-1) ∈ shell C ∧ atCell W (j+1) ∈ shell C at hend
  have hQ := finite_shell_path hs hfin (component_connected (bad_first hk).2.1)
    hend.2.2.2.1 hend.2.2.2.2
  have hslice := slice_spec W (k-1) (j+2) (by omega) (by omega)
  let A := (W.drop (k-1)).take (j+2-(k-1))
  let Q := shellPath C (atCell W (k-1)) (atCell W (j+1))
  have hsp : spliceStep B W = W.take (k-1) ++ Q ++ W.drop (j+2) := by
    simp only [spliceStep, hk]
    rfl
  have hAlast : A.getLast? = some (atCell W (j+1)) := by simpa [A] using hslice.2.2.2
  have h := replace_walk (L := W.take (k-1)) (A := A) (Q := Q) (R := W.drop (j+2))
    (hslice.1 ▸ hw) ((openWalk_iff_chain Q).mp hQ.1.1)
    hslice.2.2.1 hAlast hQ.1.2.1 hQ.1.2.2.1
  rw [← hsp, ← hslice.1] at h
  exact ⟨h.1, h.2.1.trans ha, h.2.2.trans hb⟩

theorem splice_area_estimate (hs : ShellPathStatement) (hiso : AreaIsoperimetricStatement)
    {B : Set Vertex} {W : List Vertex} {a b : Vertex} {k : ℕ} {ks : List ℕ}
    (hw : W.IsChain face) (ha : W.head? = some a) (hb : W.getLast? = some b)
    (hk : badIndices B W = k :: ks)
    (hfin : (component 1 B (atCell W k)).Finite)
    (haext : a ∈ exterior (component 1 B (atCell W k)))
    (hbext : b ∈ exterior (component 1 B (atCell W k)))
    (hremoved :
      (((List.range W.length).filter fun l => atCell W l ∈ component 1 B (atCell W k)).getLast?.getD k)
        + 2 - k ≤ 6*(component 1 B (atCell W k)).ncard) :
    |arcArea (spliceStep B W)-arcArea W| ≤ 64*((component 1 B (atCell W k)).ncard:ℝ)^2 := by
  let C := component 1 B (atCell W k)
  let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
  have hend := splice_shell_endpoints ((openWalk_iff_chain W).mpr hw) ha hb hk haext hbext
  change 1 ≤ k ∧ k ≤ j ∧ j+1 < W.length ∧
    atCell W (k-1) ∈ shell C ∧ atCell W (j+1) ∈ shell C at hend
  have hQ := finite_shell_path hs hfin (component_connected (bad_first hk).2.1)
    hend.2.2.2.1 hend.2.2.2.2
  have hslice := slice_spec W (k-1) (j+2) (by omega) (by omega)
  let A := (W.drop (k-1)).take (j+2-(k-1))
  let Q := shellPath C (atCell W (k-1)) (atCell W (j+1))
  have hsp : spliceStep B W = W.take (k-1) ++ Q ++ W.drop (j+2) := by
    simp only [spliceStep, hk]
    rfl
  have hAlast : A.getLast? = some (atCell W (j+1)) := by simpa [A] using hslice.2.2.2
  have hAlen : A.length ≤ 6*C.ncard+1 := by
    change j+2-k ≤ 6*C.ncard at hremoved
    have hlen : A.length = j+2-(k-1) := hslice.2.1
    omega
  have hcost := closed_difference hiso ((hw.drop (k-1)).take _) ((openWalk_iff_chain Q).mp hQ.1.1)
    hslice.2.2.1 hAlast hQ.1.2.1 hQ.1.2.2.1 C.ncard hAlen hQ.2
  have hctx := arcArea_context hslice.2.2.1 hAlast hQ.1.2.1 hQ.1.2.2.1
    (W.take (k-1)) (W.drop (j+2))
  rw [← hslice.1, ← hsp] at hctx
  rw [hctx]
  exact hcost

theorem iteration_component (hsuffix : AreaSuffixInvariantStatement)
    (H : ℕ) (hH : 2^14 ≤ H) (x : Vertex) (B : Set Vertex) (ω : AreaSeed H)
    (hp : areaPass H x B ω) (b : Fin 4) (t : ℕ) (ht : t ≤ (areaSegment H x ω b).length)
    (k : ℕ) (ks : List ℕ)
    (hk : badIndices B ((spliceStep B)^[t] (areaSegment H x ω b)) = k :: ks) :
    let W := (spliceStep B)^[t] (areaSegment H x ω b)
    let C := component 1 B (atCell W k)
    C.Finite ∧ anchor H x ω b ∈ exterior C ∧ anchor H x ω (b+1) ∈ exterior C := by
  let W := (spliceStep B)^[t] (areaSegment H x ω b)
  let C := component 1 B (atCell W k)
  have hf := bad_first hk
  have hmem : atCell W k ∈ cells W := by
    rw [atCell_getElem hf.1]
    exact List.getElem_mem hf.1
  have horig := suffix_bad_original (hsuffix H hH x B ω hp b t ht) _ hmem hf.2.1
  have hpoly := segment_cells_subset H hH x ω b horig
  have hmet : C ∈ metComponents B (polygon H x ω) := met_component hpoly hf.2.1
  refine ⟨hp.1.1 C hmet, ?_, ?_⟩
  · have h := hp.2 C hmet b
    simpa only [fill, Set.mem_compl_iff, not_not] using h
  · have h := hp.2 C hmet (b+1)
    simpa only [fill, Set.mem_compl_iff, not_not] using h

theorem iterate_walk (hs : ShellPathStatement) (hsuffix : AreaSuffixInvariantStatement)
    (H : ℕ) (hH : 2^14 ≤ H) (x : Vertex) (B : Set Vertex) (ω : AreaSeed H)
    (hp : areaPass H x B ω) (b : Fin 4) (t : ℕ) (ht : t ≤ (areaSegment H x ω b).length) :
    let W := (spliceStep B)^[t] (areaSegment H x ω b)
    W.IsChain face ∧ W.head? = some (anchor H x ω b) ∧
      W.getLast? = some (anchor H x ω (b+1)) := by
  induction t with
  | zero => simpa using areaSegment_spec H x ω b
  | succ t ih =>
    have iht := ih (by omega)
    rw [Function.iterate_succ_apply']
    cases hk : badIndices B ((spliceStep B)^[t] (areaSegment H x ω b)) with
    | nil => simpa only [spliceStep, hk] using iht
    | cons k ks =>
      have hc := iteration_component hsuffix H hH x B ω hp b t (by omega) k ks hk
      exact splice_preserves hs iht.1 iht.2.1 iht.2.2 hk hc.1 hc.2.1 hc.2.2

theorem SingleSpliceDerivationStatement_holds : SFLean.Full.Routes.SingleSpliceDerivationStatement := by
  intro hremoved hs hiso hsuffix H hH x B ω hp b t ht
  dsimp only
  intro k ks hk
  have hw := iterate_walk hs hsuffix H hH x B ω hp b t ht
  have hc := iteration_component hsuffix H hH x B ω hp b t ht k ks hk
  exact splice_area_estimate hs hiso hw.1 hw.2.1 hw.2.2 hk hc.1 hc.2.1 hc.2.2
    (hremoved H hH x B ω hp b t ht k ks hk)

end SFLean.Full.Routes.Fix.Reuse.RTW105
