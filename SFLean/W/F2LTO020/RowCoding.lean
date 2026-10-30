module

public import SFLean.W.F2LTO020.Acceptance

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO020
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem physical_row_coding (c : Choices) (p : SlabParams) (A : SurgeryAdapter p)
    (h : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E) :
    ∃ f : (model A).I (A.expEquiv E) → Row p,
      Function.Injective f ∧ (∀ i, f i ∈ rows p E) ∧
      (∀ i ∈ rows p E, ∃ j, f j = i) ∧
      (∀ i, ((model A).rows (A.expEquiv E)).anch i = A.cellEquiv (anchor p E (f i))) ∧
      (∀ (y : SFLean.Surgery.State ((model A).I (A.expEquiv E))
          ((model A).J (A.expEquiv E)) (model A).Path) (z : Marked p),
        selected p z → (model A).embed (A.expEquiv E) y = A.stateEquiv z →
        ∀ i, (z.1.2.1.val (f i)).val = (model A).slotCode (A.expEquiv E) (y.matching i) ∧
          A.pathEquiv (pathOf p z.1 (f i)) = y.paths i) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, hf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hcodes, _, hstate⟩
  have hF := hf.2.2.2.2.2.2.2.2.2 (A.expEquiv E)
  have hC := hcodes E hE
  have hrow (i : (model A).I (A.expEquiv E)) :
      ∃ j ∈ rows p E, j.val = (model A).rowCode (A.expEquiv E) i := by
    have hm : (model A).rowCode (A.expEquiv E) i ∈ (model A).rowLabels (A.expEquiv E) := by
      rw [← hF.2.2.1]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [hC.1] at hm
    exact Finset.mem_image.mp hm
  have hlt (i : (model A).I (A.expEquiv E)) : (model A).rowCode (A.expEquiv E) i < p.N := by
    obtain ⟨j, _, hj⟩ := hrow i
    rw [← hj]
    exact j.isLt
  let f : (model A).I (A.expEquiv E) → Row p :=
    fun i => ⟨(model A).rowCode (A.expEquiv E) i, hlt i⟩
  have hmem (i : (model A).I (A.expEquiv E)) : f i ∈ rows p E := by
    obtain ⟨j, hj, he⟩ := hrow i
    have hh : f i = j := Fin.ext he.symm
    rwa [hh]
  refine ⟨f, ?_, hmem, ?_, ?_, ?_⟩
  · intro i j hij
    exact hF.1 (congrArg Fin.val hij)
  · intro i hi
    have hm : i.val ∈ (model A).rowLabels (A.expEquiv E) := by
      rw [hC.1]
      exact Finset.mem_image_of_mem _ hi
    rw [← hF.2.2.1] at hm
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    exact ⟨j, Fin.ext hj⟩
  · intro i
    exact (hF.2.2.2.2.1 i).1.trans (hC.2.2 (f i) (hmem i)).1
  · intro y z hz hy i
    have hs := hstate z hz (f i)
    have he := hF.2.2.2.2.2.2.2 y i
    rw [hy] at he
    exact ⟨hs.1.symm.trans he.1, hs.2.symm.trans he.2⟩

end SFLean.Full.W.F2LTO020
