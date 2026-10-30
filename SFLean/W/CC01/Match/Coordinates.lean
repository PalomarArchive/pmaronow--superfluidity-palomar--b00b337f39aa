module

public import SFLean.W.CC01.Match.Readout
public import SFLean.W.F2LTO026.Codes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.CC01.Match
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem encoding_family {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) : A.seed.MeasurableFamilyLaws :=
  h.2.2.2.2.2.2.2.2.1

theorem encoding_structure {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) : StructuralMatchingV2 A.seed :=
  h.2.2.2.2.2.2.2.2.2.1

theorem encoding_labels {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E) :
    A.seed.rowLabels (A.expEquiv E) = (rows p E).image Fin.val ∧
    A.seed.slotLabels (A.expEquiv E) = (slots p E).image Fin.val := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hlabels, _⟩
  exact ⟨(hlabels E hE).1, (hlabels E hE).2.1⟩

/-- A fixed readout expressed entirely in physical retained coordinates. -/
def physicalReadout (p : SlabParams) (A : SurgeryAdapter p) (E : Exposed p)
    (z : Marked p) : ReadoutSpace A.seed :=
  (A.expEquiv E,
    (fun n => if hn : n < p.N then
       if (⟨n, hn⟩ : Row p) ∈ rows p E then (z.1.2.1.val ⟨n, hn⟩).val else 0
       else 0,
     fun n => if hn : n < p.N then
       if (⟨n, hn⟩ : Row p) ∈ rows p E then A.pathEquiv (pathOf p z.1 ⟨n, hn⟩)
       else A.pathEquiv (ContinuousMap.const Time 0)
       else A.pathEquiv (ContinuousMap.const Time 0)))

theorem fixedReadout_eq_physical {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E)
    (z : Marked p) (hz : selected p z) :
    fixedReadout A.seed (A.pathEquiv (ContinuousMap.const Time 0)) (A.expEquiv E)
      (A.stateEquiv z) = physicalReadout p A E z := by
  have hlabels := (encoding_labels h E hE).1
  have hcodes : ∀ i : Row p,
      A.seed.matchingCode (A.stateEquiv z) i.val = (z.1.2.1.val i).val ∧
      A.seed.pathsCode (A.stateEquiv z) i.val = A.pathEquiv (pathOf p z.1 i) := by
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc⟩
    exact hc z hz
  have hmem (n : ℕ) : n ∈ A.seed.rowLabels (A.expEquiv E) ↔
      ∃ hn : n < p.N, (⟨n, hn⟩ : Row p) ∈ rows p E := by
    rw [hlabels, Finset.mem_image]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r.isLt, hr⟩
    · rintro ⟨hn, hr⟩
      exact ⟨⟨n, hn⟩, hr, rfl⟩
  unfold fixedReadout physicalReadout
  refine Prod.ext ?_ ?_
  · rfl
  apply Prod.ext <;> funext n
  · by_cases hn : n < p.N
    · by_cases hr : (⟨n, hn⟩ : Row p) ∈ rows p E
      · simp only [ite_eq_left ((hmem n).2 ⟨hn, hr⟩), dite_eq_left hn, ite_eq_left hr]
        exact (hcodes ⟨n, hn⟩).1
      · have hnot : n ∉ A.seed.rowLabels (A.expEquiv E) := by
          intro hm
          obtain ⟨_, hm⟩ := (hmem n).1 hm
          exact hr hm
        simp only [ite_eq_right hnot, dite_eq_left hn, ite_eq_right hr]
    · have hnot : n ∉ A.seed.rowLabels (A.expEquiv E) := by
        intro hm
        exact hn ((hmem n).1 hm).choose
      simp only [ite_eq_right hnot, dite_eq_right hn]
  · by_cases hn : n < p.N
    · by_cases hr : (⟨n, hn⟩ : Row p) ∈ rows p E
      · simp only [ite_eq_left ((hmem n).2 ⟨hn, hr⟩), dite_eq_left hn, ite_eq_left hr]
        exact (hcodes ⟨n, hn⟩).2
      · have hnot : n ∉ A.seed.rowLabels (A.expEquiv E) := by
          intro hm
          obtain ⟨_, hm⟩ := (hmem n).1 hm
          exact hr hm
        simp only [ite_eq_right hnot, dite_eq_left hn, ite_eq_right hr]
    · have hnot : n ∉ A.seed.rowLabels (A.expEquiv E) := by
        intro hm
        exact hn ((hmem n).1 hm).choose
      simp only [ite_eq_right hnot, dite_eq_right hn]

end SFLean.Full.W.CC01.Match
