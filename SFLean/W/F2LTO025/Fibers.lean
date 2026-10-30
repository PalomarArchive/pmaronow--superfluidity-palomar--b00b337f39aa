module

public import SFLean.Full.Fix2.LTOR.SurgeryBridge

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.F2LTO025

open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

/-- Every abstract row at an attained exposure has an original particle label. -/
theorem row_code_at_attained (c : Choices) (p : SlabParams) (A : SurgeryAdapter p)
    (ha : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E)
    (i : A.seed.I (A.expEquiv E)) :
    ∃ r ∈ rows p E, A.seed.rowCode (A.expEquiv E) i = r.val := by
  dsimp only [EncodingAgreementV2, model, canonicalModel, installConstruction] at ha
  rcases ha with ⟨_, _, _, _, _, _, _, _, hMF, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hlabels, _⟩
  change A.seed.MeasurableFamilyLaws at hMF
  have hcodes := hMF.2.2.2.2.2.2.2.2.2 (A.expEquiv E)
  have hi : A.seed.rowCode (A.expEquiv E) i ∈ A.seed.rowLabels (A.expEquiv E) := by
    rw [← hcodes.2.2.1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [(hlabels E hE).1] at hi
  obtain ⟨r, hr, hri⟩ := Finset.mem_image.mp hi
  exact ⟨r, hr, hri.symm⟩

/-- Every abstract slot at an attained exposure has an original particle label. -/
theorem slot_code_at_attained (c : Choices) (p : SlabParams) (A : SurgeryAdapter p)
    (ha : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E)
    (j : A.seed.J (A.expEquiv E)) :
    ∃ r ∈ slots p E, A.seed.slotCode (A.expEquiv E) j = r.val := by
  dsimp only [EncodingAgreementV2, model, canonicalModel, installConstruction] at ha
  rcases ha with ⟨_, _, _, _, _, _, _, _, hMF, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hlabels, _⟩
  change A.seed.MeasurableFamilyLaws at hMF
  have hcodes := hMF.2.2.2.2.2.2.2.2.2 (A.expEquiv E)
  have hj : A.seed.slotCode (A.expEquiv E) j ∈ A.seed.slotLabels (A.expEquiv E) := by
    rw [← hcodes.2.2.2.1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  rw [(hlabels E hE).2.1] at hj
  obtain ⟨r, hr, hrj⟩ := Finset.mem_image.mp hj
  exact ⟨r, hr, hrj.symm⟩

/-- The nearby-pair test is symmetric, also when the two row labels coincide. -/
theorem pass_symmetric (p : SlabParams) (E : Exposed p) (i k : Row p)
    (ω η : RowPath p) : pass p E i k ω η ↔ pass p E k i η ω := by
  have hd (v w : Cell p) : cellDist p v w = cellDist p w v := by
    simp only [cellDist, Nat.dist_comm]
  have ht (x y : Torus (side p)) :
      torusDistance (side p) x y = torusDistance (side p) y x := by
    simp only [torusDistance, dist_comm]
  simp only [pass, hd (anchor p E i) (anchor p E k), ht]

/-- The dictionary identifies every abstract pair check with its physical check. -/
theorem check_at_attained (c : Choices) (p : SlabParams) (A : SurgeryAdapter p)
    (ha : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E)
    (i k : A.seed.I (A.expEquiv E)) :
    ∃ r ∈ rows p E, ∃ s ∈ rows p E,
      A.seed.rowCode (A.expEquiv E) i = r.val ∧
      A.seed.rowCode (A.expEquiv E) k = s.val ∧
      ∀ ω η, (ω, η) ∈ (A.seed.fiber (A.expEquiv E)).ok i k ↔
        pass p E r s (A.pathEquiv.symm ω) (A.pathEquiv.symm η) := by
  obtain ⟨r, hr, hir⟩ := row_code_at_attained c p A ha E hE i
  obtain ⟨s, hs, hks⟩ := row_code_at_attained c p A ha E hE k
  dsimp only [EncodingAgreementV2, model, canonicalModel, installConstruction] at ha
  rcases ha with ⟨_, _, _, _, _, _, _, _, hMF, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcheck, _⟩
  change A.seed.MeasurableFamilyLaws at hMF
  have hcodes := hMF.2.2.2.2.2.2.2.2.2 (A.expEquiv E)
  refine ⟨r, hr, s, hs, hir, hks, ?_⟩
  intro ω η
  rw [hcodes.2.2.2.2.2.2.1 i k, hir, hks]
  have h := hcheck E hE r s (A.pathEquiv.symm ω) (A.pathEquiv.symm η)
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact h

/-- Joint coded measurability supplies measurable checks even on the diagonal. -/
theorem checks_measurable (S : SFLean.SkeletonB.SurgeryModel)
    (hMF : S.MeasurableFamilyLaws) (E : S.Exp) (i k : S.I E) :
    MeasurableSet ((S.fiber E).ok i k) := by
  have hcodes := hMF.2.2.2.2.2.2.2.2.2 E
  rw [hcodes.2.2.2.2.2.2.1 i k]
  exact (hMF.2.2.2.2.2.2.1 (S.rowCode E i) (S.rowCode E k)).preimage
    (measurable_const.prodMk measurable_id)

/-- On every attained exposure the diagonal symmetry is also inherited. -/
theorem fiber_laws_at_attained (c : Choices) (p : SlabParams) (A : SurgeryAdapter p)
    (ha : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E) :
    SFLean.Surgery.FiberLaws (A.seed.fiber (A.expEquiv E)) := by
  have hMF := ha.2.2.2.2.2.2.2.2.1
  change A.seed.MeasurableFamilyLaws at hMF
  have hstruct := ha.2.2.2.2.2.2.2.2.2.1
  change StructuralMatchingV2 A.seed at hstruct
  have hf := hstruct.2.2.2.2.2.2.2.2.1 (A.expEquiv E)
  refine ⟨hf.2.1, hf.2.2.1, hf.2.2.2.1,
    checks_measurable A.seed hMF (A.expEquiv E), ?_⟩
  intro i k ω η
  by_cases hik : i = k
  · subst k
    obtain ⟨r, hr, s, hs, hir, his, hcheck⟩ := check_at_attained c p A ha E hE i i
    have hrs : r = s := Fin.ext (hir.symm.trans his)
    subst s
    exact (hcheck ω η).trans ((pass_symmetric p E r r _ _).trans (hcheck η ω).symm)
  · exact hf.2.2.2.2.2 i k hik ω η

end SFLean.Full.W.F2LTO025
